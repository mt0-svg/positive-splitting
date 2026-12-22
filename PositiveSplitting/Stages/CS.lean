/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

/-!
# Cauchy-Schwarz for the skeleton of L2

Section 6 of the paper: the bounds on `b = ||Im D||` use Cauchy-Schwarz and Minkowski in
`L^2(0, 2)`, and the bounds on the moment errors use Cauchy-Schwarz on each segment.

* `integral_mul_sq_le`, `sqrt_integral_add_sq_le`: Cauchy-Schwarz and Minkowski for interval
  integrals (`a ≤ b`), under integrability of `u^2`, `v^2`, `u v`.
* `segI x u0 u1 v0 v1 = ∫_0^x (u0 + u1 t)(v0 + v1 t) dt` in closed form; `segI_self_nonneg`,
  `segI_sq_le` (Cauchy-Schwarz on a segment: the defect is `x^4/12 (u0 v1 - u1 v0)^2`) and
  `abs_segI_le`.
-/

namespace PositiveSplitting.Stages

open MeasureTheory intervalIntegral

theorem integral_mul_sq_le (a b : ℝ) (hab : a ≤ b) (u v : ℝ → ℝ)
    (hu : IntervalIntegrable (fun x => u x ^ 2) volume a b)
    (hv : IntervalIntegrable (fun x => v x ^ 2) volume a b)
    (huv : IntervalIntegrable (fun x => u x * v x) volume a b) :
    (∫ x in a..b, u x * v x) ^ 2 ≤ (∫ x in a..b, u x ^ 2) * ∫ x in a..b, v x ^ 2 := by
  have hquad : ∀ t : ℝ, 0 ≤ (∫ x in a..b, v x ^ 2) * (t * t)
      + (-2 * (∫ x in a..b, u x * v x)) * t + ∫ x in a..b, u x ^ 2 := by
    intro t
    have h1 : IntervalIntegrable (fun x => -(2 * t) * (u x * v x)) volume a b :=
      huv.const_mul _
    have h2 : IntervalIntegrable (fun x => t ^ 2 * v x ^ 2) volume a b :=
      hv.const_mul _
    have h3 : IntervalIntegrable
        (fun x => -(2 * t) * (u x * v x) + t ^ 2 * v x ^ 2) volume a b :=
      h1.add h2
    have e1 : (∫ x in a..b, (u x - t * v x) ^ 2)
        = ∫ x in a..b, (u x ^ 2 + (-(2 * t) * (u x * v x) + t ^ 2 * v x ^ 2)) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      show (u x - t * v x) ^ 2 = u x ^ 2 + (-(2 * t) * (u x * v x) + t ^ 2 * v x ^ 2)
      ring
    have key : (∫ x in a..b, (u x - t * v x) ^ 2)
        = (∫ x in a..b, u x ^ 2)
          + (-(2 * t) * (∫ x in a..b, u x * v x) + t ^ 2 * ∫ x in a..b, v x ^ 2) := by
      rw [e1, intervalIntegral.integral_add hu h3, intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h0 : 0 ≤ ∫ x in a..b, (u x - t * v x) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
    have e2 : (∫ x in a..b, v x ^ 2) * (t * t) + (-2 * (∫ x in a..b, u x * v x)) * t
        + ∫ x in a..b, u x ^ 2 = ∫ x in a..b, (u x - t * v x) ^ 2 := by
      rw [key]
      ring
    linarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith [hd]

theorem sqrt_integral_add_sq_le (a b : ℝ) (hab : a ≤ b) (u v : ℝ → ℝ)
    (hu : IntervalIntegrable (fun x => u x ^ 2) volume a b)
    (hv : IntervalIntegrable (fun x => v x ^ 2) volume a b)
    (huv : IntervalIntegrable (fun x => u x * v x) volume a b) :
    Real.sqrt (∫ x in a..b, (u x + v x) ^ 2) ≤
      Real.sqrt (∫ x in a..b, u x ^ 2) + Real.sqrt (∫ x in a..b, v x ^ 2) := by
  have hA : 0 ≤ ∫ x in a..b, u x ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have hC : 0 ≤ ∫ x in a..b, v x ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have hCS := integral_mul_sq_le a b hab u v hu hv huv
  have hB : ∫ x in a..b, u x * v x
      ≤ Real.sqrt (∫ x in a..b, u x ^ 2) * Real.sqrt (∫ x in a..b, v x ^ 2) := by
    have h1 : |∫ x in a..b, u x * v x|
        ≤ Real.sqrt ((∫ x in a..b, u x ^ 2) * ∫ x in a..b, v x ^ 2) :=
      Real.abs_le_sqrt hCS
    rw [Real.sqrt_mul hA] at h1
    exact le_trans (le_abs_self _) h1
  have hsum : ∫ x in a..b, (u x + v x) ^ 2
      = (∫ x in a..b, u x ^ 2) + 2 * (∫ x in a..b, u x * v x) + ∫ x in a..b, v x ^ 2 := by
    have h2 : IntervalIntegrable (fun x => 2 * (u x * v x)) volume a b :=
      huv.const_mul 2
    have e : ∫ x in a..b, (u x + v x) ^ 2
        = ∫ x in a..b, (u x ^ 2 + 2 * (u x * v x) + v x ^ 2) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      show (u x + v x) ^ 2 = u x ^ 2 + 2 * (u x * v x) + v x ^ 2
      ring
    rw [e, intervalIntegral.integral_add (hu.add h2) hv, intervalIntegral.integral_add hu h2,
      intervalIntegral.integral_const_mul]
  rw [hsum, Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hC, hB]

/-- `∫_0^x (u0 + u1 t)(v0 + v1 t) dt`. -/
noncomputable def segI (x u0 u1 v0 v1 : ℝ) : ℝ :=
  x * u0 * v0 + (u0 * v1 + u1 * v0) * x ^ 2 / 2 + u1 * v1 * x ^ 3 / 3

theorem segI_self_nonneg (x u0 u1 : ℝ) (hx : 0 ≤ x) : 0 ≤ segI x u0 u1 u0 u1 := by
  have e : segI x u0 u1 u0 u1 = x * (u0 + u1 * x / 2) ^ 2 + u1 ^ 2 * x ^ 3 / 12 := by
    unfold segI
    ring
  have h1 : 0 ≤ x * (u0 + u1 * x / 2) ^ 2 := mul_nonneg hx (sq_nonneg _)
  have h2 : 0 ≤ u1 ^ 2 * x ^ 3 / 12 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hx 3)) (by norm_num)
  rw [e]
  exact add_nonneg h1 h2

theorem segI_sq_le (x u0 u1 v0 v1 : ℝ) (hx : 0 ≤ x) :
    segI x u0 u1 v0 v1 ^ 2 ≤ segI x u0 u1 u0 u1 * segI x v0 v1 v0 v1 := by
  have e : segI x u0 u1 u0 u1 * segI x v0 v1 v0 v1 - segI x u0 u1 v0 v1 ^ 2
      = x ^ 4 / 12 * (u0 * v1 - u1 * v0) ^ 2 := by
    unfold segI
    ring
  have h : 0 ≤ x ^ 4 / 12 * (u0 * v1 - u1 * v0) ^ 2 :=
    mul_nonneg (div_nonneg (pow_nonneg hx 4) (by norm_num)) (sq_nonneg _)
  linarith

theorem abs_segI_le (x u0 u1 v0 v1 : ℝ) (hx : 0 ≤ x) :
    |segI x u0 u1 v0 v1| ≤ Real.sqrt (segI x u0 u1 u0 u1) * Real.sqrt (segI x v0 v1 v0 v1) := by
  rw [← Real.sqrt_mul (segI_self_nonneg x u0 u1 hx) (segI x v0 v1 v0 v1)]
  exact Real.abs_le_sqrt (segI_sq_le x u0 u1 v0 v1 hx)

end PositiveSplitting.Stages
