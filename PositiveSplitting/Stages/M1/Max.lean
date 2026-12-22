/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.M1.Arcs
public import PositiveSplitting.Stages.M1.Reduce
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Fin.Basic

@[expose] public section

/-!
# Lemma 6.6, part (b) of the proof: every feasible bang-bang profile has `Jf ≤ M1val`

`bb_bound`, by strong induction on the number `n` of switches. With at most two switches no
profile is feasible (`infeasible_small`). Otherwise the feasible monotone switches in `[0, 1]`
form a compact set on which `Jf` is continuous; take a maximiser `s'`. If two neighbours of `s'`
coincide, or its first switch is `0`, or its last switch is `1`, its profile on `[0, 1]` is
(up to sign) that of fewer switches (`prof_remove2`, `prof_tail`, `prof_init`), and the induction
hypothesis applies. Otherwise `s'` is strictly increasing in `(0, 1)`, hence a local maximum of
`Jf` on the level set of the constraints in an open set of feasible switches: `b3` gives the
quadratic, and `stationary_bound` the bound.
-/

namespace PositiveSplitting.M1

open MeasureTheory Set Filter Topology

theorem continuous_Jf {m : ℕ} : Continuous (Jf (m := m)) :=
  continuous_iff_continuousAt.2 fun s => (hasFDerivAt_Jf s).continuousAt

theorem continuous_Fc {m : ℕ} (p : Fin 3) : Continuous (Fc (m := m) p) :=
  continuous_iff_continuousAt.2 fun s => (hasStrictFDerivAt_Fc p s).continuousAt

/-- The feasible monotone switches in `[0, 1]`, monotonicity written on neighbours. -/
def feasSet (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {s | (∀ i : Fin m, s (Fin.castSucc i) ≤ s i.succ) ∧ (∀ i, s i ∈ Icc (0 : ℝ) 1) ∧
    ∀ p, Fc p s = 0}

theorem isCompact_feasSet (m : ℕ) : IsCompact (feasSet m) := by
  have hbox : IsCompact (Set.pi univ fun _ : Fin (m + 1) => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ fun s hs => fun i _ => hs.2.1 i
  simp only [feasSet, Set.setOf_and, Set.setOf_forall]
  exact IsClosed.inter (isClosed_iInter fun i => isClosed_le (continuous_apply (Fin.castSucc i))
    (continuous_apply i.succ)) (IsClosed.inter (isClosed_iInter fun i =>
      isClosed_Icc.preimage (continuous_apply i)) (isClosed_iInter fun p =>
        isClosed_eq (continuous_Fc p) continuous_const))

theorem Jf_congr {m k : ℕ} (s : Fin m → ℝ) (s' : Fin k → ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, prof s t * prof s t = prof s' t * prof s' t) : Jf s = Jf s' := by
  unfold Jf
  exact intervalIntegral.integral_congr fun t ht => h t (by rwa [uIcc_of_le zero_le_one] at ht)

theorem bb_bound : ∀ (n : ℕ) (s : Fin n → ℝ), Monotone s → (∀ i, s i ∈ Icc (0 : ℝ) 1) →
    (∀ p, Fc p s = 0) → Jf s ≤ M1val := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hmono hs hF
  by_cases hn : n ≤ 2
  · exact absurd ⟨hF 0, hF 1, hF 2⟩ (infeasible_small hn s)
  push Not at hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  -- a maximiser on the compact feasible set
  have hsK : s ∈ feasSet (m + 1) :=
    ⟨fun i => hmono (Fin.castSucc_le_succ i), hs, hF⟩
  obtain ⟨s', hs'K, hmax⟩ := (isCompact_feasSet (m + 1)).exists_isMaxOn ⟨s, hsK⟩
    continuous_Jf.continuousOn
  refine (isMaxOn_iff.1 hmax s hsK).trans ?_
  obtain ⟨hm', hs', hF'⟩ := hs'K
  have hmono' : Monotone s' := Fin.monotone_iff_le_succ.2 hm'
  by_cases hA : ∃ i : ℕ, ∃ hi : i + 1 < m + 2, s' ⟨i, by omega⟩ = s' ⟨i + 1, hi⟩
  · -- two coinciding neighbours
    obtain ⟨i, hi, heq⟩ := hA
    have h := ih m (by omega) (remove2 s' i) (monotone_remove2 s' hmono' i)
      (fun j => mem_remove2 s' i _ hs' j) (fun p => by rw [← Fc_remove2 s' i hi heq p, hF' p])
    rw [Jf_congr s' (remove2 s' i) fun t _ => by rw [prof_remove2 s' i hi heq t]]
    exact h
  push Not at hA
  by_cases hB : s' 0 = 0
  · -- a switch at `0`
    have h := ih (m + 1) (by omega) (Fin.tail s')
      (fun a b hab => hmono' (Fin.succ_le_succ_iff.2 hab)) (fun j => hs' _)
      (fun p => by rw [← neg_eq_zero, ← Fc_tail s' hB p, hF' p])
    rw [Jf_congr s' (Fin.tail s') fun t ht => by rw [prof_tail s' hB t ht.1]; ring]
    exact h
  by_cases hC : s' (Fin.last (m + 1)) = 1
  · -- a switch at `1`
    have h := ih (m + 1) (by omega) (Fin.init s')
      (fun a b hab => hmono' (Fin.castSucc_le_castSucc_iff.2 hab)) (fun j => hs' _)
      (fun p => by rw [← Fc_init s' hC p, hF' p])
    rw [Jf_congr s' (Fin.init s') fun t ht => by rw [prof_init s' hC t ht.2]]
    exact h
  -- strictly increasing switches in `(0, 1)`
  have hstrict : StrictMono s' := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => lt_of_le_of_ne (hm' i) ?_
    have := hA i (by omega)
    rwa [show (Fin.castSucc i : Fin (m + 2)) = ⟨i, by omega⟩ from Fin.ext rfl,
      show (i.succ : Fin (m + 2)) = ⟨i + 1, by omega⟩ from Fin.ext rfl]
  have hIoo : ∀ i, s' i ∈ Ioo (0 : ℝ) 1 := by
    intro i
    have h0 : 0 < s' 0 := lt_of_le_of_ne (hs' 0).1 (Ne.symm hB)
    have h1 : s' (Fin.last (m + 1)) < 1 := lt_of_le_of_ne (hs' _).2 hC
    exact ⟨h0.trans_le (hmono' (Fin.zero_le i)), (hmono' (Fin.le_last i)).trans_lt h1⟩
  -- a local maximum on the level set
  set U : Set (Fin (m + 2) → ℝ) :=
    (⋂ i : Fin (m + 1), {x | x (Fin.castSucc i) < x i.succ}) ∩
      ⋂ i : Fin (m + 2), {x | 0 < x i ∧ x i < 1} with hU
  have hUo : IsOpen U := by
    rw [hU]
    exact (isOpen_iInter_of_finite fun i : Fin (m + 1) =>
      isOpen_lt (continuous_apply (Fin.castSucc i)) (continuous_apply i.succ)).inter
        (isOpen_iInter_of_finite fun i : Fin (m + 2) =>
          (isOpen_lt continuous_const (continuous_apply i)).inter
            (isOpen_lt (continuous_apply i) continuous_const))
  have hs'U : s' ∈ U := by
    refine ⟨mem_iInter.2 fun i => hstrict (Fin.castSucc_lt_succ (i := i)), mem_iInter.2 fun i => ?_⟩
    exact ⟨(hIoo i).1, (hIoo i).2⟩
  have hloc : IsLocalMaxOn Jf {x | ∀ p, Fc p x = Fc p s'} s' := by
    filter_upwards [inter_mem_nhdsWithin _ (hUo.mem_nhds hs'U)] with x hx
    obtain ⟨hxS, hxU⟩ := hx
    obtain ⟨hx1, hx2⟩ := hxU
    have hx1' := mem_iInter.1 hx1
    have hx2' := mem_iInter.1 hx2
    refine isMaxOn_iff.1 hmax x ⟨fun i => (hx1' i).le, fun i => ⟨(hx2' i).1.le, (hx2' i).2.le⟩,
      fun p => ?_⟩
    rw [hxS p, hF' p]
  have hq := b3 s' (by omega) hstrict hIoo hloc
  exact stationary_bound (by omega) s' hstrict hIoo hF' hq

end PositiveSplitting.M1
