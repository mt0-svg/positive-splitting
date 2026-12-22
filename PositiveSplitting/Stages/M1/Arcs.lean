/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.M1.Seq
public import PositiveSplitting.Stages.M1.ClosedForm
public import PositiveSplitting.Stages.M1.Small

@[expose] public section

/-!
# Lemma 6.6: from a profile to its arc sequences, and the stationary profiles

For switches `s 0 < ... < s (n-1)` in `(0, 1)`, the arc ends are `sig s 0 = 0`,
`sig s (i+1) = s i` (`i < n`), `sig s (n+1) = 1`, the arc lengths `larc s j > 0`. On arc `j`
the profile is affine with slope `uu j = (-1)^j` (`prof_arc`), so the sequences of `M1.Seq`
for `ℓ = larc s` are the values and integrals of the profile at the arc ends (`gg_larc`,
`GG_larc`, `MM_larc`, `JJ_larc`).

`stationary_bound`: a feasible profile with `n ≥ 3` switches strictly increasing in `(0, 1)`, at
which `∫_{s_k}^1 prof` is a quadratic function of `s_k` (the conclusion of `b3`), has
`Jf s ≤ M1val`: `n = 3` by `m3_value`, `n = 4` by `arcs_eq_four` and `m4_value`, `n ≥ 5` by
`b4_five`.
-/

namespace PositiveSplitting.M1

open MeasureTheory Set Finset

variable {n : ℕ}

/-- The switches, extended by `1`. -/
noncomputable def sext (s : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then s ⟨i, h⟩ else 1

/-- The arc ends: `0`, the switches, `1`. -/
noncomputable def sig (s : Fin n → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => sext s i

noncomputable def larc (s : Fin n → ℝ) (j : ℕ) : ℝ := sig s (j + 1) - sig s j

section

variable (s : Fin n → ℝ) (hmono : StrictMono s) (hs : ∀ i, s i ∈ Ioo (0 : ℝ) 1)
include hmono hs

theorem sig_lt (j : ℕ) (hj : j ≤ n) : sig s j < sig s (j + 1) := by
  rcases j with _ | j
  · simp only [sig, sext]
    split_ifs with h
    · exact (hs _).1
    · exact one_pos
  · simp only [sig, sext]
    have hj' : j < n := by omega
    rw [dif_pos hj']
    split_ifs with h
    · exact hmono (Fin.mk_lt_mk.2 (Nat.lt_succ_self j))
    · exact (hs _).2

theorem sig_mono (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ n + 1) : sig s j ≤ sig s k := by
  induction k with
  | zero => rw [Nat.le_zero.1 hjk]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with h | h
    · rw [h]
    · exact (ih (by omega) (by omega)).trans (sig_lt s hmono hs k (by omega)).le

theorem larc_pos (j : ℕ) (hj : j ≤ n) : 0 < larc s j := by
  unfold larc; linarith [sig_lt s hmono hs j hj]

theorem sig_nonneg (j : ℕ) (hj : j ≤ n + 1) : 0 ≤ sig s j :=
  sig_mono s hmono hs 0 j (Nat.zero_le j) hj

theorem sig_le_one (j : ℕ) (hj : j ≤ n + 1) : sig s j ≤ 1 := by
  have h := sig_mono s hmono hs j (n + 1) hj le_rfl
  simp only [sig, sext, lt_irrefl, dif_neg, not_false_eq_true] at h
  exact h

end

theorem sig_last (s : Fin n → ℝ) : sig s (n + 1) = 1 := by simp [sig, sext]

theorem sgm_larc (s : Fin n → ℝ) (j : ℕ) : sgm (larc s) j = sig s j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [sgm, ih, larc]; ring

/-- The profile as a sum over `range n`. -/
theorem prof_eq_range (s : Fin n → ℝ) (t : ℝ) :
    prof s t = t - 2 * ∑ i ∈ range n, (-1 : ℝ) ^ i * max (t - sext s i) 0 := by
  unfold prof
  congr 2
  rw [← Fin.sum_univ_eq_sum_range (fun i => (-1 : ℝ) ^ i * max (t - sext s i) 0) n]
  exact Finset.sum_congr rfl fun i _ => by simp [sext, i.isLt]

theorem sum_neg_one_pow_range (j : ℕ) : ∑ i ∈ range j, (-1 : ℝ) ^ i = (1 - (-1) ^ j) / 2 := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ, ih, pow_succ]; ring

theorem sum_range_ite_lt (f : ℕ → ℝ) (j m : ℕ) (hj : j ≤ m) :
    ∑ i ∈ range m, (if i < j then f i else 0) = ∑ i ∈ range j, f i := by
  rw [← sum_filter]
  congr 1
  ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- On arc `j` the profile is affine with slope `(-1)^j`. -/
theorem prof_arc (s : Fin n → ℝ) (hmono : StrictMono s) (hs : ∀ i, s i ∈ Ioo (0 : ℝ) 1)
    (j : ℕ) (hj : j ≤ n) (t : ℝ) (ht : t ∈ Icc (sig s j) (sig s (j + 1))) :
    prof s t = prof s (sig s j) + uu j * (t - sig s j) := by
  have hterm : ∀ i ∈ range n, (-1 : ℝ) ^ i * max (t - sext s i) 0 -
      (-1 : ℝ) ^ i * max (sig s j - sext s i) 0 =
      if i < j then (-1 : ℝ) ^ i * (t - sig s j) else 0 := by
    intro i hi
    have hin := Finset.mem_range.1 hi
    split_ifs with hij
    · -- `sext s i = sig s (i + 1) ≤ sig s j ≤ t`
      have h1 : sext s i ≤ sig s j := sig_mono s hmono hs (i + 1) j hij (by omega)
      rw [max_eq_left (by linarith [ht.1]), max_eq_left (by linarith)]
      ring
    · -- `t ≤ sig s (j + 1) ≤ sig s (i + 1) = sext s i`
      have h1 : sig s (j + 1) ≤ sext s i := sig_mono s hmono hs (j + 1) (i + 1) (by omega)
        (by omega)
      rw [max_eq_right (by linarith [ht.2]), max_eq_right (by linarith [ht.1, ht.2])]
      ring
  have hsum := sum_congr rfl hterm
  rw [sum_sub_distrib, sum_range_ite_lt _ j n hj, ← sum_mul, sum_neg_one_pow_range] at hsum
  rw [prof_eq_range, prof_eq_range]
  simp only [uu]
  linear_combination (-2) * hsum

/-- `∫` of a quadratic in `t - a` over `[a, a + ℓ]`. -/
theorem integral_arc_quad (a ℓ p0 p1 p2 : ℝ) :
    ∫ t in a..(a + ℓ), (p0 + p1 * (t - a) + p2 * (t - a) ^ 2) =
      p0 * ℓ + p1 * ℓ ^ 2 / 2 + p2 * ℓ ^ 3 / 3 := by
  have h := intervalIntegral.integral_comp_sub_right
    (fun τ : ℝ => p0 + p1 * τ + p2 * τ ^ 2) (a := a) (b := a + ℓ) a
  rw [h, sub_self, add_sub_cancel_left]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow]
  · simp only [smul_eq_mul, sub_zero]; ring
  all_goals first
    | exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    | exact continuous_const.intervalIntegrable _ _
    | exact ((continuous_const.mul (continuous_id.pow 2))).intervalIntegrable _ _
    | exact ((continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable _ _

section

variable (s : Fin n → ℝ) (hmono : StrictMono s) (hs : ∀ i, s i ∈ Ioo (0 : ℝ) 1)
include hmono hs

theorem sig_succ (j : ℕ) : sig s (j + 1) = sig s j + larc s j := by unfold larc; ring

/-- The integral over arc `j` of `F (prof s t) t`, for an `F` that is a quadratic in `t - σ_j`
on the arc. -/
theorem integral_on_arc (j : ℕ) (hj : j ≤ n) (F : ℝ → ℝ) (p0 p1 p2 : ℝ)
    (hF : ∀ t ∈ Icc (sig s j) (sig s (j + 1)),
      F t = p0 + p1 * (t - sig s j) + p2 * (t - sig s j) ^ 2) :
    ∫ t in sig s j..sig s (j + 1), F t =
      p0 * larc s j + p1 * larc s j ^ 2 / 2 + p2 * larc s j ^ 3 / 3 := by
  have hle := (sig_lt s hmono hs j hj).le
  rw [intervalIntegral.integral_congr (g := fun t => p0 + p1 * (t - sig s j) +
    p2 * (t - sig s j) ^ 2) (fun t ht => hF t (by rwa [uIcc_of_le hle] at ht)),
    sig_succ s hmono hs j, integral_arc_quad]

theorem gg_larc (j : ℕ) (hj : j ≤ n + 1) : gg (larc s) j = prof s (sig s j) := by
  induction j with
  | zero =>
    simp only [gg, sig]
    exact (prof_zero s fun i => (hs i).1.le).symm
  | succ j ih =>
    rw [gg, ih (by omega), prof_arc s hmono hs j (by omega) (sig s (j + 1))
      ⟨(sig_lt s hmono hs j (by omega)).le, le_rfl⟩, larc]

theorem GG_larc (j : ℕ) (hj : j ≤ n + 1) :
    GG (larc s) j = ∫ t in (0 : ℝ)..sig s j, prof s t := by
  induction j with
  | zero => simp [GG, sig]
  | succ j ih =>
    have hc := continuous_prof s
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := sig s j)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), ← ih (by omega),
      integral_on_arc s hmono hs j (by omega) (prof s) (prof s (sig s j)) (uu j) 0
        (fun t ht => by rw [prof_arc s hmono hs j (by omega) t ht]; ring),
      GG, gg_larc s hmono hs j (by omega)]
    ring

theorem MM_larc (j : ℕ) (hj : j ≤ n + 1) :
    MM (larc s) j = ∫ t in (0 : ℝ)..sig s j, t * prof s t := by
  induction j with
  | zero => simp [MM, sig]
  | succ j ih =>
    have hc : Continuous fun t => t * prof s t := continuous_id.mul (continuous_prof s)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := sig s j)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), ← ih (by omega),
      integral_on_arc s hmono hs j (by omega) (fun t => t * prof s t)
        (sig s j * prof s (sig s j)) (sig s j * uu j + prof s (sig s j)) (uu j)
        (fun t ht => by rw [prof_arc s hmono hs j (by omega) t ht]; ring),
      MM, gg_larc s hmono hs j (by omega), sgm_larc]
    ring

theorem JJ_partial_larc (j : ℕ) (hj : j ≤ n + 1) :
    ∑ i ∈ range j, Jarc (larc s) i = ∫ t in (0 : ℝ)..sig s j, prof s t * prof s t := by
  induction j with
  | zero => simp [sig]
  | succ j ih =>
    have hc : Continuous fun t => prof s t * prof s t := (continuous_prof s).mul (continuous_prof s)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := sig s j)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), ← ih (by omega),
      integral_on_arc s hmono hs j (by omega) (fun t => prof s t * prof s t)
        (prof s (sig s j) ^ 2) (2 * prof s (sig s j) * uu j) 1
        (fun t ht => by
          rw [prof_arc s hmono hs j (by omega) t ht]
          linear_combination (t - sig s j) ^ 2 * uu_sq j),
      sum_range_succ, Jarc, gg_larc s hmono hs j (by omega)]
    ring

theorem JJ_larc : JJ (larc s) n = Jf s := by
  unfold JJ Jf
  rw [JJ_partial_larc s hmono hs (n + 1) le_rfl, sig_last]

end

theorem M1val_ge : (3 : ℝ) / 512 ≤ M1val := by
  unfold M1val
  have h : (265 : ℝ) / 192 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  linarith

/-- The stationary profiles: `Jf s ≤ M1val`. -/
theorem stationary_bound (hn : 3 ≤ n) (s : Fin n → ℝ) (hmono : StrictMono s)
    (hs : ∀ i, s i ∈ Ioo (0 : ℝ) 1) (hF : ∀ p, Fc p s = 0)
    (hq : ∃ a b c : ℝ, ∀ k, ∫ t in s k..1, prof s t = a + b * s k + c * s k ^ 2) :
    Jf s ≤ M1val := by
  obtain ⟨a, b, c, hq⟩ := hq
  have hsI : ∀ i, s i ∈ Icc (0 : ℝ) 1 := fun i => Ioo_subset_Icc_self (hs i)
  have hF0 : F0 s = 0 := hF 0
  have hF1 : F1 s = 0 := hF 1
  have hF2 : F2 s = 0 := hF 2
  set ℓ := larc s with hℓdef
  have hℓ : ∀ j ≤ n, 0 < ℓ j := fun j hj => larc_pos s hmono hs j hj
  have hσ : sgm ℓ (n + 1) = 1 := by rw [sgm_larc, sig_last]
  have hg : gg ℓ (n + 1) = 0 := by
    rw [gg_larc s hmono hs (n + 1) le_rfl, sig_last, prof_one s fun i => (hsI i).2, hF0]
  have hG : GG ℓ (n + 1) = 0 := by
    rw [GG_larc s hmono hs (n + 1) le_rfl, sig_last, integral_prof s hsI, hF1]
  have hM : MM ℓ (n + 1) = 0 := by
    rw [MM_larc s hmono hs (n + 1) le_rfl, sig_last, integral_mul_prof s hsI, hF2]
  have hint : ∀ j, 1 ≤ j → j ≤ n → psi ℓ (-a) (-b) (-c) j = 0 := by
    intro j hj hjn
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < n := by omega
    have hsig : sig s (k + 1) = s ⟨k, hk⟩ := by simp [sig, sext, hk]
    have hc := continuous_prof s
    have hsplit := intervalIntegral.integral_interval_sub_left (μ := volume) (a := (0 : ℝ)) (b := 1)
      (c := s ⟨k, hk⟩) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    rw [integral_prof s hsI, hF1, hq ⟨k, hk⟩] at hsplit
    simp only [psi]
    rw [sgm_larc, GG_larc s hmono hs (k + 1) (by omega), hsig]
    linarith
  rw [← JJ_larc s hmono hs, ← hℓdef]
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · obtain rfl | rfl : n = 3 ∨ n = 4 := by omega
    · -- three switches
      have hσ' := hσ; have hg' := hg; have hG' := hG; have hM' := hM
      simp only [sgm, gg, GG, MM, uu] at hσ' hg' hG' hM'
      norm_num at hσ' hg' hG' hM'
      have e2 : ℓ 2 = 1 / 2 - ℓ 0 := by linarith
      have e3 : ℓ 3 = 1 / 2 - ℓ 1 := by linarith
      have h0 := hℓ 0 (by omega); have h1 := hℓ 1 (by omega)
      have h2 := hℓ 2 (by omega); have h3 := hℓ 3 (by omega)
      have hJ := m3_value (ℓ 0) (ℓ 1) h0 (by linarith) h1 (by linarith)
        (by rw [e2, e3] at hG'; linear_combination hG')
        (by rw [e2, e3] at hM'; linear_combination hM')
      unfold JJ M1val
      simp only [sum_range_succ, sum_range_zero, Jarc, gg, uu]
      norm_num
      rw [e2, e3]
      linear_combination hJ
    · -- four switches
      have h31 := arcs_eq_four ℓ (-a) (-b) (-c) hℓ hint
      have hσ' := hσ; have hg' := hg; have hG' := hG; have hM' := hM
      simp only [sgm, gg, GG, MM, uu] at hσ' hg' hG' hM'
      norm_num at hσ' hg' hG' hM'
      have e1 : ℓ 1 = 1 / 4 := by linarith
      have e3 : ℓ 3 = 1 / 4 := by linarith
      have e4 : ℓ 4 = 1 / 2 - ℓ 0 - ℓ 2 := by linarith
      have h0 := hℓ 0 (by omega); have h2 := hℓ 2 (by omega); have h4 := hℓ 4 (by omega)
      have hJ := m4_value (ℓ 0) (ℓ 2) h0 h2 (by linarith)
        (by rw [e1, e3, e4] at hG'; linear_combination hG')
        (by rw [e1, e3, e4] at hM'; linear_combination hM')
      unfold JJ M1val at *
      simp only [sum_range_succ, sum_range_zero, Jarc, gg, uu]
      norm_num
      rw [e1, e3, e4]
      linarith
  · exact (b4_five ℓ (-a) (-b) (-c) n h5 hℓ hσ hg hG hM hint).trans M1val_ge

end PositiveSplitting.M1
