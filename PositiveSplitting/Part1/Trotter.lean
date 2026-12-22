/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Part1.Subst
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# The product formula in the truncated algebra

* `norm_pow_sub_pow_le`: in a normed ring, `‖a ^ (n + 1) - b ^ (n + 1)‖ ≤ (n + 1) M ^ n ‖a - b‖`
  when `‖a‖, ‖b‖ ≤ M`.
* `norm_dil_le`: for `z` without terms of degree below `d` and `‖t‖ ≤ 1`,
  `‖δ_t z‖ ≤ ‖t‖ ^ d ∑_e ‖proj e z‖`.
* `tendsto_trotter`: `(∏_j exp((b_j / n) X_j)) ^ n → exp(∑_j b_j X_j)` (Lie, Trotter), the base case
  A(1) of the induction.
-/

namespace PositiveSplitting

open Finset Filter Topology

variable {k N : ℕ}

theorem norm_pow_sub_pow_le {R : Type*} [NormedRing R] (a b : R) {M : ℝ} (ha : ‖a‖ ≤ M)
    (hb : ‖b‖ ≤ M) (n : ℕ) : ‖a ^ (n + 1) - b ^ (n + 1)‖ ≤ (n + 1) * M ^ n * ‖a - b‖ := by
  have hM : 0 ≤ M := (norm_nonneg a).trans ha
  induction n with
  | zero => simp
  | succ n ih =>
    have key : a ^ (n + 1 + 1) - b ^ (n + 1 + 1) =
        a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1) := by
      rw [pow_succ' a (n + 1), pow_succ' b (n + 1), mul_sub, sub_mul]; abel
    rw [key]
    have hbn : ‖b ^ (n + 1)‖ ≤ M ^ (n + 1) :=
      (norm_pow_le' b (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg b) hb _)
    calc ‖a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1)‖
        ≤ ‖a‖ * ‖a ^ (n + 1) - b ^ (n + 1)‖ + ‖a - b‖ * ‖b ^ (n + 1)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M * ((n + 1) * M ^ n * ‖a - b‖) + ‖a - b‖ * M ^ (n + 1) := by
          gcongr
      _ = ((n + 1 : ℕ) + 1 : ℝ) * M ^ (n + 1) * ‖a - b‖ := by push_cast; ring

theorem norm_dil_le {d : ℕ} {z : TA k N} (hz : z ∈ tfil k N d) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ‖dil k N t z‖ ≤ ‖t‖ ^ d * ∑ e ∈ range (N + 1), ‖proj k N e z‖ := by
  rw [dil_eq_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
  rw [norm_smul, norm_pow]
  by_cases hed : e < d
  · rw [proj_eq_zero_of_mem_tfil hz hed]; simp
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg t) ht (by omega))
      (norm_nonneg _)

/-- The block `∏_j exp(b_j X_j)`. -/
noncomputable def tblock (k N : ℕ) (b : Fin k → ℂ) : TA k N :=
  (List.ofFn fun j => texp k N (b j • xl k N j)).prod

theorem dil_tblock (t : ℂ) (b : Fin k → ℂ) :
    dil k N t (tblock k N b) = tblock k N (fun j => t * b j) := by
  rw [tblock, map_list_prod, List.map_ofFn, tblock]
  congr 1
  refine List.ofFn_inj.2 (funext fun j => ?_)
  simp only [Function.comp_apply, map_texp, map_smul, dil_xl, smul_smul, mul_comm]

theorem smul_xl_mem_tfil (c : ℂ) (j : Fin k) : c • xl k N j ∈ tfil k N 1 :=
  Submodule.smul_mem _ c (mem_tfil_one_of_mem_tgr_one (xl_mem_tgr j))

theorem lin_mem_tfil (b : Fin k → ℂ) : ∑ j, b j • xl k N j ∈ tfil k N 1 :=
  sum_mem fun j _ => smul_xl_mem_tfil (b j) j

theorem tblock_sub_one_sub_mem (b : Fin k → ℂ) :
    tblock k N b - 1 - ∑ j, b j • xl k N j ∈ tfil k N 2 := by
  have h := prod_texp_sub_one_sub_sum_mem (k := k) (N := N)
    (List.ofFn fun j => b j • xl k N j) (by
      intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      exact smul_xl_mem_tfil (b j) j)
  rw [List.sum_ofFn, List.map_ofFn] at h
  exact h

theorem norm_dil_one_add_le {z : TA k N} (hz : z ∈ tfil k N 1) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ‖dil k N t (1 + z)‖ ≤ 1 + ‖t‖ * ∑ e ∈ range (N + 1), ‖proj k N e z‖ := by
  rw [map_add, map_one]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  have := norm_dil_le hz ht
  rw [pow_one] at this
  linarith

theorem texp_lin_mem (b : Fin k → ℂ) : texp k N (∑ j, b j • xl k N j) - 1 ∈ tfil k N 1 :=
  texp_sub_one_mem (lin_mem_tfil b)

theorem dil_texp_lin (t : ℂ) (b : Fin k → ℂ) :
    dil k N t (texp k N (∑ j, b j • xl k N j)) = texp k N (∑ j, (t * b j) • xl k N j) := by
  rw [map_texp, map_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, dil_xl, smul_smul, mul_comm]

theorem texp_lin_pow {n : ℕ} (hn : n ≠ 0) (b : Fin k → ℂ) :
    texp k N (∑ j, ((n : ℂ)⁻¹ * b j) • xl k N j) ^ n = texp k N (∑ j, b j • xl k N j) := by
  rw [← texp_nsmul (lin_mem_tfil _), smul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn)]

theorem norm_pow_sub_pow_le_of_dil {R : Type*} [NormedRing R] (x y : R) (m : ℕ) {s C C3 : ℝ}
    (hs : s = ((m + 1 : ℕ) : ℝ)⁻¹) (hC : 0 ≤ C) (hx : ‖x‖ ≤ 1 + s * C) (hy : ‖y‖ ≤ 1 + s * C)
    (hxy : ‖x - y‖ ≤ s ^ 2 * C3) :
    ‖x ^ (m + 1) - y ^ (m + 1)‖ ≤ C3 * Real.exp C / ((m + 1 : ℕ) : ℝ) := by
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hpow : (1 + s * C) ^ m ≤ Real.exp C := by
    have h1 : 1 + s * C ≤ Real.exp (s * C) := by
      have := Real.add_one_le_exp (s * C); linarith
    have h2 : (1 + s * C) ^ m ≤ Real.exp (s * C) ^ m :=
      pow_le_pow_left₀ (by positivity) h1 m
    rw [← Real.exp_nat_mul] at h2
    refine h2.trans (Real.exp_le_exp.2 ?_)
    rw [hs, ← mul_assoc]
    have hm : (m : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hm1]; push_cast; linarith
    nlinarith
  have hC3 : 0 ≤ s ^ 2 * C3 := (norm_nonneg _).trans hxy
  calc ‖x ^ (m + 1) - y ^ (m + 1)‖
      ≤ (m + 1) * (1 + s * C) ^ m * ‖x - y‖ := norm_pow_sub_pow_le _ _ hx hy m
    _ ≤ (m + 1) * Real.exp C * (s ^ 2 * C3) := by gcongr
    _ = C3 * Real.exp C / ((m + 1 : ℕ) : ℝ) := by
        rw [hs]; field_simp; push_cast; ring

/-- The estimate behind the product formula, for `t = 1/(m+1)`. -/
theorem trotter_bound {B A : TA k N} (hB1 : B - 1 ∈ tfil k N 1) (hA1 : A - 1 ∈ tfil k N 1)
    (hBA : B - A ∈ tfil k N 2) (m : ℕ) {t : ℂ} (ht : ‖t‖ = ((m + 1 : ℕ) : ℝ)⁻¹) :
    ‖dil k N t B ^ (m + 1) - dil k N t A ^ (m + 1)‖ ≤
      (∑ e ∈ range (N + 1), ‖proj k N e (B - A)‖) *
        Real.exp (max (∑ e ∈ range (N + 1), ‖proj k N e (B - 1)‖)
          (∑ e ∈ range (N + 1), ‖proj k N e (A - 1)‖)) / ((m + 1 : ℕ) : ℝ) := by
  set C := max (∑ e ∈ range (N + 1), ‖proj k N e (B - 1)‖)
    (∑ e ∈ range (N + 1), ‖proj k N e (A - 1)‖)
  set C3 := ∑ e ∈ range (N + 1), ‖proj k N e (B - A)‖
  have hC0 : 0 ≤ C := le_max_of_le_left (sum_nonneg fun e _ => norm_nonneg _)
  have hC30 : 0 ≤ C3 := sum_nonneg fun e _ => norm_nonneg _
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have ht1 : ‖t‖ ≤ 1 := by
    rw [ht]; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  have hBn : ‖dil k N t B‖ ≤ 1 + ‖t‖ * C := by
    have := norm_dil_one_add_le hB1 ht1
    rw [add_sub_cancel] at this
    exact this.trans (by gcongr; exact le_max_left _ _)
  have hAn : ‖dil k N t A‖ ≤ 1 + ‖t‖ * C := by
    have := norm_dil_one_add_le hA1 ht1
    rw [add_sub_cancel] at this
    exact this.trans (by gcongr; exact le_max_right _ _)
  have hdiff : ‖dil k N t B - dil k N t A‖ ≤ ‖t‖ ^ 2 * C3 := by
    rw [← map_sub]; exact norm_dil_le hBA ht1
  exact norm_pow_sub_pow_le_of_dil _ _ m ht hC0 hBn hAn hdiff

/-- The product formula: `(∏_j exp((b_j / n) X_j)) ^ n → exp(∑_j b_j X_j)`. -/
theorem tendsto_trotter (b : Fin k → ℂ) :
    Tendsto (fun n : ℕ => tblock k N (fun j => (n : ℂ)⁻¹ * b j) ^ n) atTop
      (𝓝 (texp k N (∑ j, b j • xl k N j))) := by
  have hx1 := lin_mem_tfil (k := k) (N := N) b
  have hB1 : tblock k N b - 1 ∈ tfil k N 1 := by
    have := add_mem (tfil_anti (by norm_num) (tblock_sub_one_sub_mem (k := k) (N := N) b)) hx1
    rwa [sub_add_cancel] at this
  have hBA : tblock k N b - texp k N (∑ j, b j • xl k N j) ∈ tfil k N 2 := by
    have := sub_mem (tblock_sub_one_sub_mem (k := k) (N := N) b) (texp_sub_one_sub_mem hx1)
    rwa [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at this
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ m : ℕ,
      ‖tblock k N (fun j => ((m + 1 : ℕ) : ℂ)⁻¹ * b j) ^ (m + 1) -
        texp k N (∑ j, b j • xl k N j)‖ ≤ K / ((m + 1 : ℕ) : ℝ) := by
    refine ⟨(∑ e ∈ range (N + 1), ‖proj k N e (tblock k N b - texp k N (∑ j, b j • xl k N j))‖) *
      Real.exp (max (∑ e ∈ range (N + 1), ‖proj k N e (tblock k N b - 1)‖)
        (∑ e ∈ range (N + 1), ‖proj k N e (texp k N (∑ j, b j • xl k N j) - 1)‖)), fun m => ?_⟩
    have ht : ‖(((m + 1 : ℕ) : ℂ))⁻¹‖ = ((m + 1 : ℕ) : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_natCast]
    have h := trotter_bound hB1 (texp_lin_mem b) hBA m ht
    rwa [dil_tblock, dil_texp_lin, texp_lin_pow (Nat.succ_ne_zero m)] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat K)
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact hK m

end PositiveSplitting
