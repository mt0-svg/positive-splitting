/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Part1.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Order 3 read off the free algebra through a 4 x 4 representation

`rep k : Alg k →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ` sends `gen 0 ↦ E01 + E12 + E23`,
`gen 1 ↦ -E01 - E12 + E23` and `gen j ↦ 0` for `j ≥ 2`. Every image of a letter is strictly upper
triangular, so `rep` kills the words of length at least 4, hence `ghighDeg k N` for `N ≥ 3`
(`rep_ghighDeg`). The image of a product of blocks is the iterated signature of the staircase
`(D, D, U)` (Lemma 6.2 of the paper): its entries `(0, 1)`, `(2, 3)`, `(0, 3)` are `D(end)`,
`U(end)` and `Q / 2 = ∫ D^2 / 2 dU`, as finite sums over the segments (`prod_ex`).

* `order_conditions`: an order `N ≥ 3` method on `k ≥ 2` letters has `D(end) = 0`, `U(end) = 2`,
  `Q = 0` for its two-letter staircase (the coefficients of `gen 0`, `gen 1`).
-/

namespace PositiveSplitting.Stages

open Finset Matrix

noncomputable section

/-- The 4 x 4 matrices. -/
abbrev M4 := Matrix (Fin 4) (Fin 4) ℂ

/-- The state of a staircase: `D`, `D^2 / 2`, `Q / 2 = ∫ D^2/2 dU`, `I = ∫ D dU`, `U`. -/
def st (d u q i : ℂ) : M4 :=
  !![1, d, d ^ 2 / 2, q / 2; 0, 1, d, i; 0, 0, 1, u; 0, 0, 0, 1]

/-- The image of `exp(c X)` for `X ↦ σ E01 + σ E12 + E23`, `σ ^ 2 = 1`. -/
def ex (c σ : ℂ) : M4 :=
  !![1, c * σ, c ^ 2 / 2, c ^ 3 / 6; 0, 1, c * σ, c ^ 2 * σ / 2; 0, 0, 1, c; 0, 0, 0, 1]

/-- The image of a letter of sign `σ`. -/
def mσ (σ : ℂ) : M4 := !![0, σ, 0, 0; 0, 0, σ, 0; 0, 0, 0, 1; 0, 0, 0, 0]

theorem st_mul_ex (d u q i c σ : ℂ) (hσ : σ ^ 2 = 1) :
    st d u q i * ex c σ = st (d + σ * c) (u + c) (q + c * (d ^ 2 + σ * c * d + c ^ 2 / 3))
      (i + c * (d + σ * c / 2)) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [st, ex, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first | ring1 | linear_combination (-c ^ 2 / 2) * hσ

theorem st_zero : st 0 0 0 0 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [st]

theorem mσ_sq (σ : ℂ) : mσ σ ^ 2 = !![0, 0, σ ^ 2, 0; 0, 0, 0, σ; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [mσ, sq, Matrix.mul_apply, Fin.sum_univ_four]

theorem mσ_cube (σ : ℂ) : mσ σ ^ 3 = !![0, 0, 0, σ ^ 2; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  rw [pow_succ, mσ_sq]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [mσ, Matrix.mul_apply, Fin.sum_univ_four]

theorem mσ_four (σ : ℂ) : mσ σ ^ 4 = 0 := by
  rw [pow_succ, mσ_cube]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [mσ, Matrix.mul_apply, Fin.sum_univ_four]

/-- The truncated exponential of a matrix with `A ^ 4 = 0`, cut after degree `N ≥ 3`. -/
theorem expSum_eq {A : M4} (hA : A ^ 4 = 0) {N : ℕ} (hN : 3 ≤ N) :
    ∑ n ∈ range (N + 1), ((n.factorial : ℂ)⁻¹) • A ^ n =
      1 + A + (1 / 2 : ℂ) • A ^ 2 + (1 / 6 : ℂ) • A ^ 3 := by
  obtain ⟨r, rfl⟩ : ∃ r, N = r + 3 := ⟨N - 3, by omega⟩
  rw [show r + 3 + 1 = 4 + r by ring, sum_range_add]
  have htail : ∑ x ∈ range r, ((Nat.factorial (4 + x) : ℂ)⁻¹) • A ^ (4 + x) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    rw [pow_add, hA, zero_mul, smul_zero]
  rw [htail, add_zero]
  simp [sum_range_succ, Nat.factorial]

theorem expSum_mσ (c σ : ℂ) (hσ : σ ^ 2 = 1) {N : ℕ} (hN : 3 ≤ N) :
    ∑ n ∈ range (N + 1), ((n.factorial : ℂ)⁻¹) • (c • mσ σ) ^ n = ex c σ := by
  rw [expSum_eq (by rw [smul_pow, mσ_four, smul_zero]) hN, smul_pow, smul_pow, mσ_sq, mσ_cube]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [mσ, ex] <;>
    first | ring1 | linear_combination (c ^ 2 / 2) * hσ | linear_combination (c ^ 3 / 6) * hσ

/-! ### The representation -/

variable {k : ℕ}

/-- The image of the letter `j`. -/
def gm (j : Fin k) : M4 := if (j : ℕ) = 0 then mσ 1 else if (j : ℕ) = 1 then mσ (-1) else 0

/-- The representation of the free algebra. -/
def rep (k : ℕ) : Alg k →ₐ[ℂ] M4 := FreeAlgebra.lift ℂ (gm (k := k))

theorem rep_gen (j : Fin k) : rep k (gen j) = gm j := by
  rw [rep, gen, FreeAlgebra.lift_ι_apply]

theorem rep_gword (w : List (Fin k)) : rep k (gword w) = (w.map gm).prod := by
  rw [gword, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun j _ => rep_gen j

/-- `A` vanishes below the `d`-th superdiagonal. -/
def Lv (d : ℕ) (A : M4) : Prop := ∀ a b : Fin 4, (b : ℕ) < a + d → A a b = 0

theorem lv_one_mat : Lv 0 (1 : M4) := by
  intro a b h
  exact Matrix.one_apply_ne (fun hab => by rw [hab] at h; omega)

theorem lv_mul {d e : ℕ} {A B : M4} (hA : Lv d A) (hB : Lv e B) : Lv (d + e) (A * B) := by
  intro a b h
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun l _ => ?_
  by_cases hl : (l : ℕ) < a + d
  · rw [hA a l hl, zero_mul]
  · rw [hB l b (by omega), mul_zero]

theorem lv_gm (j : Fin k) : Lv 1 (gm j) := by
  intro a b h
  unfold gm
  split_ifs
  · fin_cases a <;> fin_cases b <;> simp_all [mσ]
  · fin_cases a <;> fin_cases b <;> simp_all [mσ]
  · rfl

theorem lv_prod (w : List (Fin k)) : Lv w.length (w.map gm).prod := by
  induction w with
  | nil => exact lv_one_mat
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact lv_mul (lv_gm j) ih

theorem eq_zero_of_lv {d : ℕ} {A : M4} (hA : Lv d A) (hd : 4 ≤ d) : A = 0 := by
  ext a b
  exact hA a b (by omega)

theorem rep_ghighDeg {N : ℕ} (hN : 3 ≤ N) {x : Alg k} (hx : x ∈ ghighDeg k N) : rep k x = 0 := by
  have hle : ghighDeg k N ≤ LinearMap.ker (rep k).toLinearMap := by
    rw [ghighDeg, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply, rep_gword]
    exact eq_zero_of_lv (lv_prod w) (by omega)
  exact hle hx

theorem rep_gexpTrunc (N : ℕ) (x : Alg k) :
    rep k (gexpTrunc N x) = ∑ n ∈ range (N + 1), ((n.factorial : ℂ)⁻¹) • rep k x ^ n := by
  simp only [gexpTrunc, map_sum, map_smul, map_pow]

/-! ### Two letters among `k ≥ 2` -/

theorem rep_block {k' N : ℕ} (hN : 3 ≤ N) (v : Fin (k' + 2) → ℂ) :
    rep (k' + 2) (block N v) = ex (v 0) 1 * ex (v 1) (-1) := by
  rw [block, map_list_prod, List.map_ofFn, List.ofFn_succ, List.ofFn_succ, List.prod_cons,
    List.prod_cons]
  have hrest : (List.ofFn fun i : Fin k' =>
      (⇑(rep (k' + 2)) ∘ fun j => gexpTrunc N (v j • gen j)) i.succ.succ).prod = 1 := by
    refine List.prod_eq_one fun y hy => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    simp only [Function.comp_apply, rep_gexpTrunc, map_smul, rep_gen, gm]
    simp [expSum_eq (A := (0 : M4)) (by simp) hN]
  rw [hrest, mul_one]
  simp only [Function.comp_apply, rep_gexpTrunc, map_smul, rep_gen]
  have h0 : gm (0 : Fin (k' + 2)) = mσ 1 := by simp [gm]
  have h1 : gm ((0 : Fin (k' + 1)).succ : Fin (k' + 2)) = mσ (-1) := by simp [gm]
  rw [h0, h1, expSum_mσ _ _ (by norm_num) hN, expSum_mσ _ _ (by norm_num) hN]
  rfl

theorem rep_gexpTrunc_sum {k' N : ℕ} (hN : 3 ≤ N) :
    rep (k' + 2) (gexpTrunc N (∑ j, gen j)) = st 0 2 0 0 := by
  have hs : rep (k' + 2) (∑ j, gen j) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 2; 0, 0, 0, 0] := by
    rw [map_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hz : ∑ i : Fin k', rep (k' + 2) (gen i.succ.succ) = 0 :=
      sum_eq_zero fun i _ => by simp [rep_gen, gm]
    rw [hz, add_zero, rep_gen, rep_gen]
    have h0 : gm (0 : Fin (k' + 2)) = mσ 1 := by simp [gm]
    have h1 : gm ((0 : Fin (k' + 1)).succ : Fin (k' + 2)) = mσ (-1) := by simp [gm]
    rw [h0, h1]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [mσ] <;> norm_num
  set B : M4 := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 2; 0, 0, 0, 0] with hB
  have hsq : B ^ 2 = 0 := by
    rw [hB]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_four]
  have h3 : B ^ 3 = 0 := by rw [pow_succ, hsq, zero_mul]
  have h4 : B ^ 4 = 0 := by rw [pow_succ, h3, zero_mul]
  rw [rep_gexpTrunc, hs, expSum_eq h4 hN, hsq, h3, hB]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [st]

/-! ### The staircase of a two-letter product -/

/-- The coefficients in the order `c 0 = f₀ 0, c 1 = f₁ 0, c 2 = f₀ 1, ...`. -/
def cseq (f₀ f₁ : ℕ → ℂ) (m : ℕ) : ℂ := if m % 2 = 0 then f₀ (m / 2) else f₁ (m / 2)

/-- The sign of segment `m`. -/
def sgc (m : ℕ) : ℂ := (-1) ^ m

/-- `D` at node `k`. -/
def dc (c : ℕ → ℂ) (k : ℕ) : ℂ := ∑ m ∈ range k, sgc m * c m

/-- `U` at node `k`. -/
def uc (c : ℕ → ℂ) (k : ℕ) : ℂ := ∑ m ∈ range k, c m

/-- `Q = ∫ D^2 dU` at node `k`. -/
def qc (c : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ m ∈ range k, c m * (dc c m ^ 2 + sgc m * c m * dc c m + c m ^ 2 / 3)

/-- `I = ∫ D dU` at node `k`. -/
def ic (c : ℕ → ℂ) (k : ℕ) : ℂ := ∑ m ∈ range k, c m * (dc c m + sgc m * c m / 2)

theorem st_step (c : ℕ → ℂ) (m : ℕ) (hσ : sgc m ^ 2 = 1) :
    st (dc c m) (uc c m) (qc c m) (ic c m) * ex (c m) (sgc m) =
      st (dc c (m + 1)) (uc c (m + 1)) (qc c (m + 1)) (ic c (m + 1)) := by
  rw [st_mul_ex _ _ _ _ _ _ hσ]
  simp only [dc, uc, qc, ic, sum_range_succ]

theorem sgc_sq (m : ℕ) : sgc m ^ 2 = 1 := by
  rw [sgc, ← pow_mul, mul_comm, pow_mul]; norm_num

theorem prod_ex (f₀ f₁ : ℕ → ℂ) (n : ℕ) :
    (List.ofFn fun i : Fin n => ex (f₀ i) 1 * ex (f₁ i) (-1)).prod =
      st (dc (cseq f₀ f₁) (2 * n)) (uc (cseq f₀ f₁) (2 * n)) (qc (cseq f₀ f₁) (2 * n))
        (ic (cseq f₀ f₁) (2 * n)) := by
  induction n with
  | zero => simp [dc, uc, qc, ic, st_zero]
  | succ n ih =>
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, ← mul_assoc]
    have h0 : cseq f₀ f₁ (2 * n) = f₀ n := by
      have e1 : 2 * n % 2 = 0 := by omega
      have e2 : 2 * n / 2 = n := by omega
      simp only [cseq, e1, e2, ite_true]
    have h1 : cseq f₀ f₁ (2 * n + 1) = f₁ n := by
      have e1 : (2 * n + 1) % 2 = 1 := by omega
      have e2 : (2 * n + 1) / 2 = n := by omega
      simp only [cseq, e1, e2, one_ne_zero, ite_false]
    have s0 : sgc (2 * n) = 1 := by simp [sgc, pow_mul]
    have s1 : sgc (2 * n + 1) = -1 := by simp [sgc, pow_succ, pow_mul]
    have e0 := st_step (cseq f₀ f₁) (2 * n) (sgc_sq _)
    have e1 := st_step (cseq f₀ f₁) (2 * n + 1) (sgc_sq _)
    rw [h0, s0] at e0
    rw [h1, s1] at e1
    rw [e0, e1, show 2 * (n + 1) = 2 * n + 1 + 1 by ring]

end

end PositiveSplitting.Stages
