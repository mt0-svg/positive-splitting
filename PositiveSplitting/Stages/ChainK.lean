/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Chain

@[expose] public section

/-!
# Order `N ≥ 3` with `k ≥ 2` letters gives `∫ U D dU = 0`

Theorem 6.1 of the paper, for any number of letters: the chain representations of
`Stages.Chain` extended to `k' + 2` letters by sending the letters `j ≥ 2` to `0` (`crk`). They kill
`ghighDeg (k' + 2) N` for `N ≥ 3` (strictly upper triangular 4 x 4), send a block to the image of
its two first factors and `exp(X_1 + ... + X_k)` to the straight path. Two choices of the
parameters read the coordinates `udu` and `duu` of the signature, whose sum is `∫ U D dU`
(`jc_zero_of_order`).
-/

namespace PositiveSplitting.Stages

open Finset Matrix

noncomputable section

variable {k' : ℕ}

/-- The image of the letter `j` among `k' + 2`: the chain generators for `j = 0, 1`, else `0`. -/
def chainGenK (α : ℕ → Fin 2 → ℂ) (j : Fin (k' + 2)) : M4 :=
  if (j : ℕ) = 0 then chainGen α 0 else if (j : ℕ) = 1 then chainGen α 1 else 0

/-- The chain representation of `k' + 2` letters. -/
def crk (k' : ℕ) (α : ℕ → Fin 2 → ℂ) : Alg (k' + 2) →ₐ[ℂ] M4 :=
  FreeAlgebra.lift ℂ (chainGenK (k' := k') α)

theorem crk_gen (α : ℕ → Fin 2 → ℂ) (j : Fin (k' + 2)) : crk k' α (gen j) = chainGenK α j := by
  rw [crk, gen, FreeAlgebra.lift_ι_apply]

theorem crk_gword (α : ℕ → Fin 2 → ℂ) (w : List (Fin (k' + 2))) :
    crk k' α (gword w) = (w.map (chainGenK α)).prod := by
  rw [gword, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun j _ => crk_gen α j

theorem lv_chainGen (α : ℕ → Fin 2 → ℂ) (j : Fin 2) : Lv 1 (chainGen α j) := by
  intro a b h
  simp only [chainGen, Matrix.of_apply]
  rw [if_neg (by omega)]

theorem lv_chainGenK (α : ℕ → Fin 2 → ℂ) (j : Fin (k' + 2)) : Lv 1 (chainGenK α j) := by
  unfold chainGenK
  split_ifs
  · exact lv_chainGen α 0
  · exact lv_chainGen α 1
  · intro a b _; rfl

theorem lv_prodK (α : ℕ → Fin 2 → ℂ) (w : List (Fin (k' + 2))) :
    Lv w.length (w.map (chainGenK α)).prod := by
  induction w with
  | nil => exact lv_one_mat
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact lv_mul (lv_chainGenK α j) ih

theorem crk_ghighDeg {N : ℕ} (hN : 3 ≤ N) (α : ℕ → Fin 2 → ℂ) {x : Alg (k' + 2)}
    (hx : x ∈ ghighDeg (k' + 2) N) : crk k' α x = 0 := by
  have hle : ghighDeg (k' + 2) N ≤ LinearMap.ker (crk k' α).toLinearMap := by
    rw [ghighDeg, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply, crk_gword]
    exact eq_zero_of_lv (lv_prodK α w) (by omega)
  exact hle hx

theorem lv_smul {d : ℕ} {A : M4} (c : ℂ) (hA : Lv d A) : Lv d (c • A) := by
  intro a b h
  rw [Matrix.smul_apply, hA a b h, smul_zero]

theorem lv_pow {d : ℕ} {A : M4} (hA : Lv d A) (n : ℕ) : Lv (n * d) (A ^ n) := by
  induction n with
  | zero => simpa using lv_one_mat
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]
    exact lv_mul ih hA

theorem pow_four_of_lv {A : M4} (hA : Lv 1 A) : A ^ 4 = 0 :=
  eq_zero_of_lv (lv_pow hA 4) (by norm_num)

theorem expSum_chainGen (α : ℕ → Fin 2 → ℂ) (j : Fin 2) (c : ℂ) {N : ℕ} (hN : 3 ≤ N) :
    ∑ n ∈ range (N + 1), ((n.factorial : ℂ)⁻¹) • (c • chainGen α j) ^ n = chainEx α j c := by
  rw [expSum_eq (pow_four_of_lv (lv_smul c (lv_chainGen α j))) hN, ← expSum_three, ← cr_exp α j c]
  simp only [gexpTrunc, map_sum, map_smul, map_pow, cr_gen]

theorem crk_gexpTrunc (α : ℕ → Fin 2 → ℂ) (N : ℕ) (x : Alg (k' + 2)) :
    crk k' α (gexpTrunc N x) = ∑ n ∈ range (N + 1), ((n.factorial : ℂ)⁻¹) • crk k' α x ^ n := by
  simp only [gexpTrunc, map_sum, map_smul, map_pow]

theorem crk_block {N : ℕ} (hN : 3 ≤ N) (α : ℕ → Fin 2 → ℂ) (v : Fin (k' + 2) → ℂ) :
    crk k' α (block N v) = chainEx α 0 (v 0) * chainEx α 1 (v 1) := by
  rw [block, map_list_prod, List.map_ofFn, List.ofFn_succ, List.ofFn_succ, List.prod_cons,
    List.prod_cons]
  have hrest : (List.ofFn fun i : Fin k' =>
      (⇑(crk k' α) ∘ fun j => gexpTrunc N (v j • gen j)) i.succ.succ).prod = 1 := by
    refine List.prod_eq_one fun y hy => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    simp only [Function.comp_apply, crk_gexpTrunc, map_smul, crk_gen, chainGenK]
    simp [expSum_eq (A := (0 : M4)) (by simp) hN]
  rw [hrest, mul_one]
  simp only [Function.comp_apply, crk_gexpTrunc, map_smul, crk_gen]
  have h0 : chainGenK α (0 : Fin (k' + 2)) = chainGen α 0 := by simp [chainGenK]
  have h1 : chainGenK α ((0 : Fin (k' + 1)).succ : Fin (k' + 2)) = chainGen α 1 := by
    simp [chainGenK]
  rw [h0, h1, expSum_chainGen α 0 _ hN, expSum_chainGen α 1 _ hN]
  rfl

theorem crk_target {N : ℕ} (hN : 3 ≤ N) (α : ℕ → Fin 2 → ℂ) :
    crk k' α (gexpTrunc N (∑ j, gen j)) = chainMat α Sig.target := by
  have hs : crk k' α (∑ j, gen j) = chainGen α 0 + chainGen α 1 := by
    rw [map_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hz : ∑ i : Fin k', crk k' α (gen i.succ.succ) = 0 :=
      sum_eq_zero fun i _ => by simp [crk_gen, chainGenK]
    rw [hz, add_zero, crk_gen, crk_gen]
    have h0 : chainGenK α (0 : Fin (k' + 2)) = chainGen α 0 := by simp [chainGenK]
    have h1 : chainGenK α ((0 : Fin (k' + 1)).succ : Fin (k' + 2)) = chainGen α 1 := by
      simp [chainGenK]
    rw [h0, h1]
  have hlv : Lv 1 (chainGen α 0 + chainGen α 1) := by
    intro a b h
    rw [Matrix.add_apply, lv_chainGen α 0 a b h, lv_chainGen α 1 a b h, add_zero]
  rw [crk_gexpTrunc, hs, expSum_eq (pow_four_of_lv hlv) hN, ← expSum_three, ← cr_target α]
  simp only [gexpTrunc, map_sum, map_smul, map_pow, Fin.sum_univ_two, map_add, cr_gen]

/-- Order `N ≥ 3` gives `∫ U D dU = 0` for the staircase of the two first letters. -/
theorem jc_zero_of_order {N : ℕ} (hN : 3 ≤ N) (s : ℕ) (a : Fin s → Fin (k' + 2) → ℂ)
    (f₀ f₁ : ℕ → ℂ) (hf : ∀ i : Fin s, f₀ i = a i 0 ∧ f₁ i = a i 1)
    (horder : (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈
      ghighDeg (k' + 2) N) :
    jc (cseq f₀ f₁) (2 * s) = 0 := by
  have key : ∀ α : ℕ → Fin 2 → ℂ,
      chainMat α (sigAt (cseq f₀ f₁) (2 * s)) = chainMat α Sig.target := by
    intro α
    have h := crk_ghighDeg hN α horder
    rw [map_sub, sub_eq_zero, map_list_prod, List.map_ofFn, crk_target hN α] at h
    have hfun : (⇑(crk k' α) ∘ fun i => block N (a i)) =
        fun i : Fin s => chainEx α 0 (f₀ i) * chainEx α 1 (f₁ i) := by
      funext i
      rw [Function.comp_apply, crk_block hN, (hf i).1, (hf i).2]
    rw [hfun, prod_chainEx] at h
    exact h
  -- `α 0 = (1, 1)`, `α 1 = (1, -1)`, `α 2 = (1, 1)` reads `udu`
  set α₁ : ℕ → Fin 2 → ℂ := fun p j => if p = 1 then (if (j : ℕ) = 0 then 1 else -1) else 1
  -- `α 0 = (1, -1)`, `α 1 = (1, 1)`, `α 2 = (1, 1)` reads `duu`
  set α₂ : ℕ → Fin 2 → ℂ := fun p j => if p = 0 then (if (j : ℕ) = 0 then 1 else -1) else 1
  have h1 := congrFun (congrFun (key α₁) 0) 3
  have h2 := congrFun (congrFun (key α₂) 0) 3
  simp [chainMat, μc, νc, α₁, α₂, Sig.target] at h1 h2
  obtain ⟨-, -, -, -, hj⟩ := sigAt_links (cseq f₀ f₁) (2 * s)
  rw [← hj]
  linear_combination h1 + h2

end

end PositiveSplitting.Stages
