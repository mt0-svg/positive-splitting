/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.Relax
public import PositiveSplitting.Stages.UN.Vander
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Lemma 8.5 and Proposition 8.6 (Section 8 of the paper)

For a list `Q` of pieces with fixed times, `vspan Q` is the span of the right-trivialised
derivatives of `w ↦ rprod Q(w)` in the values (Section 8 of the paper, Regularity):
`vspan (q :: Q) = range (dpiece q) ⊔ e^{ad(μ_q X(w_q))} (vspan Q)`, with
`dpiece q δ = Φ(ad(μ X(w)))(μ ∑ δ_j Z_j)`.

* `exists_regular` (Lemma 8.5, the maximal-rank argument of Krener and of Sussmann and Jurdjevic):
  some list with positive integer times has `I_Z ≤ vspan Q` (integer times only,
  the polynomial steps read values at the positive integers, `coeff_mem_of_values_mem`).
* `exists_regular_order` (Proposition 8.6): such a list whose product is `exp(c Y)` in `TA k N`.
-/

namespace PositiveSplitting.UN

open Finset

variable {k N : ℕ}

theorem xz_single (j : Fin k) : xz k N (Pi.single j 1) = zl k N j := by
  rw [xz, sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · simp

/-! ### Linear maps -/

/-- `Φ(ad u) = ∑_{n<M} (ad u)^n / (n+1)!` as an endomorphism. -/
noncomputable def dexpEnd {A : Type*} [Ring A] [Algebra ℂ A] (M : ℕ) (u : A) : Module.End ℂ A :=
  ∑ n ∈ range M, (((n + 1).factorial : ℂ)⁻¹) • ad u ^ n

theorem dexpEnd_apply {A : Type*} [Ring A] [Algebra ℂ A] (M : ℕ) (u v : A) :
    dexpEnd M u v = dexpOp M u v := by
  simp [dexpEnd, dexpOp, LinearMap.sum_apply]

theorem ad_smul {A : Type*} [Ring A] [Algebra ℂ A] (c : ℂ) (u : A) : ad (c • u) = c • ad u := by
  ext v; simp [ad_smul_apply]

/-- `δ ↦ ∑_j δ_j Z_j`. -/
noncomputable def xzL (k N : ℕ) : (Fin k → ℂ) →ₗ[ℂ] TA k N where
  toFun := xz k N
  map_add' := xz_add
  map_smul' c δ := xz_smul c δ

/-- `e^{ad(μ X(w))}`, the conjugation by a piece. -/
noncomputable def adP (k N : ℕ) (q : Piece k) : Module.End ℂ (TA k N) :=
  nexp (N + 1) (ad ((q.1 : ℂ) • xw k N q.2))

/-- The right-trivialised derivative of a piece in its values. -/
noncomputable def dpiece (k N : ℕ) (q : Piece k) : (Fin k → ℂ) →ₗ[ℂ] TA k N :=
  dexpEnd (N + 1) ((q.1 : ℂ) • xw k N q.2) ∘ₗ ((q.1 : ℂ) • xzL k N)

theorem dpiece_apply (q : Piece k) (δ : Fin k → ℂ) :
    dpiece k N q δ = dexpOp (N + 1) ((q.1 : ℂ) • xw k N q.2) ((q.1 : ℂ) • xz k N δ) :=
  dexpEnd_apply _ _ _

/-- `V(Q)`. -/
noncomputable def vspan (k N : ℕ) : List (Piece k) → Submodule ℂ (TA k N)
  | [] => ⊥
  | q :: Q => LinearMap.range (dpiece k N q) ⊔ (vspan k N Q).map (adP k N q)

/-- The conjugation by a relaxed product. -/
noncomputable def adL (k N : ℕ) : List (Piece k) → Module.End ℂ (TA k N)
  | [] => 1
  | q :: Q => adP k N q * adL k N Q

theorem vspan_append (Q Q' : List (Piece k)) :
    vspan k N (Q ++ Q') = vspan k N Q ⊔ (vspan k N Q').map (adL k N Q) := by
  induction Q with
  | nil => simp [vspan, adL, Module.End.one_eq_id, Submodule.map_id]
  | cons q Q ih =>
    rw [List.cons_append, vspan, ih, Submodule.map_sup, vspan, adL, Module.End.mul_eq_comp,
      Submodule.map_comp, sup_assoc]

theorem le_vspan_append (Q Q' : List (Piece k)) : vspan k N Q ≤ vspan k N (Q ++ Q') := by
  rw [vspan_append]; exact le_sup_left

theorem map_adL_le_vspan (Q Q' : List (Piece k)) :
    (vspan k N Q').map (adL k N Q) ≤ vspan k N (Q ++ Q') := by
  rw [vspan_append]; exact le_sup_right

/-! ### Conjugation preserves `I_Z` -/

theorem nexp_ad_mem_lieI {x z : TA k N} (hx : x ∈ lieL k N) (hz : z ∈ lieI k N) (M : ℕ) :
    nexp M (ad x) z ∈ lieI k N := by
  have hpow : ∀ n : ℕ, (ad x ^ n) z ∈ lieI k N := by
    intro n
    induction n with
    | zero => simpa using hz
    | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact ad_mem_lieI hx ih
  rw [NilFil.nexp_ad_apply]
  exact sum_mem fun n _ => Submodule.smul_mem _ _ (hpow n)

theorem ad_neg {A : Type*} [Ring A] [Algebra ℂ A] (u : A) : ad (-u) = -ad u := by
  ext v; simp [ad_apply]; abel

theorem lieI_le_map_nexp_ad {x : TA k N} (hx : x ∈ lieL k N) :
    lieI k N ≤ (lieI k N).map (nexp (N + 1) (ad x)) := by
  intro z hz
  have hx1 := lieL_le_tfil hx
  have hpow : ad x ^ (N + 1) = 0 := (taFil k N).ad_pow_eq_zero hx1
  refine ⟨nexp (N + 1) (ad (-x)) z, nexp_ad_mem_lieI (neg_mem hx) hz _, ?_⟩
  rw [ad_neg, ← Module.End.mul_apply, nexp_mul_nexp_neg hpow, Module.End.one_apply]

theorem lieI_le_map_adL (Q : List (Piece k)) : lieI k N ≤ (lieI k N).map (adL k N Q) := by
  induction Q with
  | nil => simp [adL, Module.End.one_eq_id, Submodule.map_id]
  | cons q Q ih =>
    rw [adL, Module.End.mul_eq_comp, Submodule.map_comp]
    exact (lieI_le_map_nexp_ad (Submodule.smul_mem _ _ (xw_mem_lieL q.2))).trans
      (Submodule.map_mono ih)

/-! ### Polynomial dependence on the time -/

theorem adP_apply_eq (μ : ℕ) (w : Fin k → ℂ) (v : TA k N) :
    adP k N (μ, w) v = ∑ e ∈ range (N + 1),
      ((μ : ℂ) ^ e) • (((e.factorial : ℂ)⁻¹) • (ad (xw k N w) ^ e) v) := by
  dsimp only [adP]
  rw [NilFil.nexp_ad_apply]
  refine sum_congr rfl fun e _ => ?_
  rw [ad_smul, smul_pow, LinearMap.smul_apply, smul_comm]

theorem dpiece_single_eq (μ : ℕ) (w : Fin k → ℂ) (δ : Fin k → ℂ) :
    dpiece k N (μ, w) δ = ∑ e ∈ range (N + 1 + 1), ((μ : ℂ) ^ e) •
      (if e = 0 then 0 else ((e.factorial : ℂ)⁻¹) • (ad (xw k N w) ^ (e - 1)) (xz k N δ)) := by
  rw [dpiece_apply, dexpOp, sum_range_succ' _ (N + 1)]
  simp only [↓reduceIte, smul_zero, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
  refine sum_congr rfl fun n _ => ?_
  rw [ad_smul, smul_pow, LinearMap.smul_apply, map_smul]
  simp only [smul_smul]
  congr 1
  ring

/-! ### Lemma 8.5 -/

/-- **Lemma 8.5**: a list of pieces with positive integer times with `I_Z ≤ V(Q)`. -/
theorem exists_regular (hN : 1 ≤ N) :
    ∃ Q : List (Piece k), (∀ q ∈ Q, 0 < q.1) ∧ lieI k N ≤ vspan k N Q := by
  classical
  set S : Set ℕ := {d | ∃ Q : List (Piece k), (∀ q ∈ Q, 0 < q.1) ∧
    Module.finrank ℂ (vspan k N Q) = d} with hS
  have hne : S.Nonempty := ⟨_, [], by simp, rfl⟩
  have hfin : S.Finite := (Set.finite_Iic (Module.finrank ℂ (TA k N))).subset fun d hd => by
    obtain ⟨Q, -, rfl⟩ := hd
    exact Submodule.finrank_le _
  obtain ⟨Q₀, hQ₀pos, hQ₀⟩ := hne.csSup_mem hfin
  have hmax : ∀ Q', (∀ q ∈ Q', 0 < q.1) → (vspan k N Q').map (adL k N Q₀) ≤ vspan k N Q₀ := by
    intro Q' hQ'
    have hpos : ∀ q ∈ Q₀ ++ Q', 0 < q.1 := fun q hq => by
      rcases List.mem_append.1 hq with h | h
      · exact hQ₀pos q h
      · exact hQ' q h
    have hdim : Module.finrank ℂ (vspan k N (Q₀ ++ Q')) ≤ Module.finrank ℂ (vspan k N Q₀) := by
      rw [hQ₀]; exact le_csSup hfin.bddAbove ⟨Q₀ ++ Q', hpos, rfl⟩
    rw [Submodule.eq_of_le_of_finrank_le (le_vspan_append Q₀ Q') hdim]
    exact map_adL_le_vspan Q₀ Q'
  set Vall : Submodule ℂ (TA k N) :=
    ⨆ Q : {Q : List (Piece k) // ∀ q ∈ Q, 0 < q.1}, vspan k N Q.1 with hVall
  have hsub : ∀ Q : List (Piece k), (∀ q ∈ Q, 0 < q.1) → vspan k N Q ≤ Vall := fun Q hQ =>
    le_iSup (fun Q : {Q : List (Piece k) // ∀ q ∈ Q, 0 < q.1} => vspan k N Q.1) ⟨Q, hQ⟩
  have hVmap : Vall.map (adL k N Q₀) ≤ vspan k N Q₀ := by
    rw [hVall, Submodule.map_iSup]; exact iSup_le fun Q => hmax Q.1 Q.2
  -- `Vall` is stable under the conjugation by every piece of positive time
  have hAd : ∀ μ : ℕ, 0 < μ → ∀ w : Fin k → ℂ, ∀ v ∈ Vall, adP k N (μ, w) v ∈ Vall := by
    intro μ hμ w v hv
    have h : Vall.map (adP k N (μ, w)) ≤ Vall := by
      rw [hVall, Submodule.map_iSup]
      refine iSup_le fun Q => ?_
      have hpos : ∀ q ∈ (μ, w) :: Q.1, 0 < q.1 := fun q hq => by
        rcases List.mem_cons.1 hq with rfl | h
        · exact hμ
        · exact Q.2 q h
      refine le_trans ?_ (hsub _ hpos)
      rw [vspan]; exact le_sup_right
    exact h ⟨v, hv, rfl⟩
  -- hence under every `ad X(w)` (the coefficient of `μ^1`)
  have hadX : ∀ w : Fin k → ℂ, ∀ v ∈ Vall, ad (xw k N w) v ∈ Vall := by
    intro w v hv
    have h := coeff_mem_of_values_mem Vall N
      (fun e => ((e.factorial : ℂ)⁻¹) • (ad (xw k N w) ^ e) v)
      (fun μ hμ _ => by rw [← adP_apply_eq]; exact hAd μ (by omega) w v hv) 1 hN
    simpa using h
  have hadXj : ∀ j, ∀ v ∈ Vall, ad (xl k N j) v ∈ Vall := by
    intro j v hv
    have hx : xl k N j = xw k N (Pi.single j 1) - (1 - (k : ℂ)⁻¹) • xw k N 0 := by
      rw [xw, xw_zero, xz_single, zl]; module
    rw [hx, sub_eq_add_neg, ad_add_apply, ← neg_smul, ad_smul_apply]
    exact add_mem (hadX _ v hv) (Submodule.smul_mem _ _ (hadX _ v hv))
  -- `Vall` contains every `Z_j` (the coefficient of `μ^1` of the derivative of one piece)
  have hZ : ∀ j, zl k N j ∈ Vall := by
    intro j
    have h := coeff_mem_of_values_mem Vall (N + 1)
      (fun e => if e = 0 then 0 else ((e.factorial : ℂ)⁻¹) •
        (ad (xw k N 0) ^ (e - 1)) (xz k N (Pi.single j 1)))
      (fun μ hμ _ => by
        rw [← dpiece_single_eq]
        refine hsub [((μ, 0) : Piece k)] (fun q hq => by
          rw [List.mem_singleton] at hq; subst hq; dsimp only; omega) ?_
        rw [vspan, vspan, Submodule.map_bot, sup_bot_eq]
        exact LinearMap.mem_range_self _ _) 1 (by omega)
    simpa [xz, Pi.single_apply] using h
  have hI : lieI k N ≤ Vall := lieI_le hZ hadXj
  exact ⟨Q₀, hQ₀pos, (lieI_le_map_adL Q₀).trans ((Submodule.map_mono hI).trans hVmap)⟩

/-! ### Proposition 8.6 -/

theorem pos_append {Q Q' : List (Piece k)} (hQ : ∀ q ∈ Q, 0 < q.1) (hQ' : ∀ q ∈ Q', 0 < q.1) :
    ∀ q ∈ Q ++ Q', 0 < q.1 := fun q hq => by
  rcases List.mem_append.1 hq with h | h
  · exact hQ q h
  · exact hQ' q h

theorem pos_rootL (m : ℕ) {Q : List (Piece k)} (hQ : ∀ q ∈ Q, 0 < q.1) :
    ∀ q ∈ rootL m Q, 0 < q.1 := by
  intro q hq
  rw [rootL, List.mem_flatMap] at hq
  obtain ⟨j, -, hq⟩ := hq
  rw [sigL, List.mem_map] at hq
  obtain ⟨q', hq', rfl⟩ := hq
  exact hQ q' hq'

theorem vspan_le_rootL (m : ℕ) (Q : List (Piece k)) : vspan k N Q ≤ vspan k N (rootL m Q) := by
  obtain ⟨R, hR⟩ := rootL_eq_append m Q
  rw [hR]; exact le_vspan_append Q R

/-- The exponents of a relaxed product. -/
theorem rprod_eq_map_texp (Q : List (Piece k)) :
    rprod k N Q = ((Q.map fun q => (q.1 : ℂ) • xw k N q.2).map (texp k N)).prod := by
  rw [rprod, List.map_map]; rfl

theorem sum_exponents (Q : List (Piece k)) :
    (Q.map fun q => (q.1 : ℂ) • xw k N q.2).sum =
      (rtime Q : ℂ) • ysum k N + xz k N (Q.map fun q => (q.1 : ℂ) • q.2).sum := by
  induction Q with
  | nil => simp [rtime, xz_zero]
  | cons q Q ih =>
    have ht : (rtime (q :: Q) : ℂ) = (q.1 : ℂ) + (rtime Q : ℂ) := by simp [rtime]
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, xz_add, xz_smul, xw, ht,
      add_smul, smul_add]
    abel

/-- **Proposition 8.6**: a regular relaxed product of order `N` with positive integer times. -/
theorem exists_regular_order (hk : k ≠ 0) (hN : 1 ≤ N) :
    ∃ Q : List (Piece k), (∀ q ∈ Q, 0 < q.1) ∧ lieI k N ≤ vspan k N Q ∧
      rprod k N Q = texp k N ((rtime Q : ℂ) • ysum k N) := by
  obtain ⟨Q₀, hQ₀pos, hQ₀⟩ := exists_regular (N := N) hN
  -- order one: append the piece `(1, -∑ μ w)`
  set w' : Fin k → ℂ := -(Q₀.map fun q => (q.1 : ℂ) • q.2).sum
  set Q₁ := Q₀ ++ [((1 : ℕ), w')]
  have hQ₁pos : ∀ q ∈ Q₁, 0 < q.1 := pos_append hQ₀pos (by simp)
  have hQ₁ : lieI k N ≤ vspan k N Q₁ := hQ₀.trans (le_vspan_append _ _)
  have hord1 : HasOrder 1 (rtime Q₁ : ℂ) (rprod k N Q₁) := by
    have hmem : ∀ x ∈ Q₁.map fun q => (q.1 : ℂ) • xw k N q.2, x ∈ tfil k N 1 := by
      intro x hx
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
      exact Submodule.smul_mem _ _ (xw_mem_tfil q.2)
    have h := prod_texp_sub_one_sub_sum_mem _ hmem
    rw [← rprod_eq_map_texp] at h
    rw [hasOrder_one_iff h, sum_exponents]
    have hz : (Q₁.map fun q => (q.1 : ℂ) • q.2).sum = 0 := by
      simp [Q₁, w']
    rw [hz, xz_zero, add_zero, sub_self]
    exact zero_mem _
  -- the rounds
  have hround : ∀ m, 1 ≤ m → ∃ Q : List (Piece k), (∀ q ∈ Q, 0 < q.1) ∧
      lieI k N ≤ vspan k N Q ∧ HasOrder m (rtime Q : ℂ) (rprod k N Q) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨Q₁, hQ₁pos, hQ₁, hord1⟩
    | succ m _ ih =>
      obtain ⟨Q, hQpos, hQV, hQord⟩ := ih
      exact ⟨rootL m Q, pos_rootL m hQpos, hQV.trans (vspan_le_rootL m Q),
        hasOrder_rootL hk hQord⟩
  obtain ⟨Q, hQpos, hQV, hQord⟩ := hround N hN
  refine ⟨Q, hQpos, hQV, ?_⟩
  have := eq_zero_of_mem_tfil (Nat.lt_succ_self N) hQord
  exact sub_eq_zero.1 this

end PositiveSplitting.UN
