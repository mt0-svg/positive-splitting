/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Part1.Grading
public import PositiveSplitting.Part1.Norm
public import Mathlib.RingTheory.Nilpotent.Exp

@[expose] public section

/-!
# The truncated exponential

`texp k N x = ∑_{n ≤ N} x ^ n / n!` in `TA k N`. Main results:

* `q_gexpTrunc`: the quotient map sends `gexpTrunc N x` to `texp k N (q x)`.
* `pow_succ_eq_zero`: an element without constant term has `x ^ (N + 1) = 0`.
* `texp_add_of_commute`: `texp (x + y) = texp x * texp y` for commuting `x, y` without
  constant term (from Mathlib's `IsNilpotent.exp_add_of_commute`); `texp_nsmul`,
  `texp_mul_texp_neg`.
* `map_texp`: algebra endomorphisms commute with `texp`.
* `texp_sub_one_sub_mem`: `texp x - 1 - x` has no term of degree below `2`.
* `continuous_texp`.
-/

namespace PositiveSplitting

open Finset

variable {k N : ℕ}

/-- The exponential of `TA k N`, cut after degree `N`. -/
noncomputable def texp (k N : ℕ) (x : TA k N) : TA k N :=
  ∑ n ∈ range (N + 1), ((n.factorial : ℂ)⁻¹) • x ^ n

theorem q_gexpTrunc (x : Alg k) : q k N (gexpTrunc N x) = texp k N (q k N x) := by
  simp [gexpTrunc, texp, map_sum, map_smul, map_pow]

theorem pow_mem_tfil {x : TA k N} (hx : x ∈ tfil k N 1) (n : ℕ) : x ^ n ∈ tfil k N n := by
  induction n with
  | zero => exact mem_tfil_zero _
  | succ n ih => rw [pow_succ]; exact mul_mem_tfil ih hx

theorem pow_succ_eq_zero {x : TA k N} (hx : x ∈ tfil k N 1) : x ^ (N + 1) = 0 :=
  eq_zero_of_mem_tfil (Nat.lt_succ_self N) (pow_mem_tfil hx (N + 1))

theorem texp_eq_isNilpotent_exp {x : TA k N} (hx : x ∈ tfil k N 1) :
    letI : Module ℚ (TA k N) := Module.compHom (TA k N) (algebraMap ℚ ℂ)
    texp k N x = IsNilpotent.exp x := by
  rw [IsNilpotent.exp_eq_sum (pow_succ_eq_zero hx), texp]
  refine sum_congr rfl fun n _ => ?_
  change _ = (algebraMap ℚ ℂ (n.factorial : ℚ)⁻¹) • x ^ n
  rw [map_inv₀, map_natCast]

theorem texp_add_of_commute {x y : TA k N} (hx : x ∈ tfil k N 1) (hy : y ∈ tfil k N 1)
    (hxy : Commute x y) : texp k N (x + y) = texp k N x * texp k N y := by
  let : Module ℚ (TA k N) := Module.compHom (TA k N) (algebraMap ℚ ℂ)
  rw [texp_eq_isNilpotent_exp hx, texp_eq_isNilpotent_exp hy,
    texp_eq_isNilpotent_exp (add_mem hx hy)]
  exact IsNilpotent.exp_add_of_commute hxy ⟨_, pow_succ_eq_zero hx⟩ ⟨_, pow_succ_eq_zero hy⟩

theorem texp_zero : texp k N 0 = 1 := by
  rw [texp, sum_eq_single 0]
  · simp
  · intro n _ hn; simp [zero_pow hn]
  · simp

theorem texp_nsmul {x : TA k N} (hx : x ∈ tfil k N 1) (n : ℕ) :
    texp k N (n • x) = texp k N x ^ n := by
  induction n with
  | zero => simp [texp_zero]
  | succ n ih =>
    rw [succ_nsmul, texp_add_of_commute (Submodule.smul_of_tower_mem _ n hx) hx
      ((Commute.refl x).smul_left n), ih, pow_succ]

theorem texp_mul_texp_neg {x : TA k N} (hx : x ∈ tfil k N 1) :
    texp k N x * texp k N (-x) = 1 := by
  rw [← texp_add_of_commute hx (neg_mem hx) (Commute.neg_right (Commute.refl x)), add_neg_cancel,
    texp_zero]

theorem map_texp (φ : TA k N →ₐ[ℂ] TA k N) (x : TA k N) : φ (texp k N x) = texp k N (φ x) := by
  simp [texp, map_sum, map_smul, map_pow]

theorem one_mem_tgr_zero : (1 : TA k N) ∈ tgr k N 0 := by
  rw [← map_one (q k N), ← gword_nil]
  exact q_mem_tgr (gword_mem_hom [])

theorem texp_sub_one_sub_mem {x : TA k N} (hx : x ∈ tfil k N 1) :
    texp k N x - 1 - x ∈ tfil k N 2 := by
  rcases N with _ | N
  · obtain rfl : x = 0 := eq_zero_of_mem_tfil (by norm_num) hx
    simp [texp_zero]
  · have hsum : (∑ i ∈ range N, ((((i + 1 + 1).factorial : ℂ))⁻¹) • x ^ (i + 1 + 1)) ∈
        tfil k (N + 1) 2 :=
      sum_mem fun i _ => Submodule.smul_mem _ _ (tfil_anti (by omega) (pow_mem_tfil hx _))
    rw [texp, sum_range_succ', sum_range_succ']
    convert hsum using 1
    simp only [zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
      pow_zero, pow_one]
    abel

theorem continuous_texp : Continuous (texp k N) := by
  unfold texp
  fun_prop

end PositiveSplitting
