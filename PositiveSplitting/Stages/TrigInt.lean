/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Closed forms and signs for the constrained Rayleigh bound (L2(e))

Lemma 6.4 of the paper.
The multiplier functions on `[0, 2]` are `φ0 ρ = cos (y (ρ - 1)) - cos y` and
`φ1 ρ = sin (y (ρ - 1)) - (ρ - 1) sin y`; `yR = 4.493392`.

* `integral_phi0`, `integral_phi1`, `integral_x_phi1`, `integral_x_phi0`: the integrals, for every `y ≠ 0`.
* `pi_lt_yR`, `yR_lt`, `cos_yR_neg`, `sin_yR_neg`, `A_pos`, `B_pos`: the signs at `yR`.
-/

namespace PositiveSplitting.Stages

open Real

/-- A rational just below the first positive root `y1 = 4.4934094579...` of `tan y = y`. -/
noncomputable def yR : ℝ := 4493392 / 1000000

theorem trigInt_lin (y x : ℝ) : HasDerivAt (fun ρ : ℝ => y * (ρ - 1)) y x :=
  (((hasDerivAt_id' x).sub_const 1).const_mul y).congr_deriv (mul_one y)

theorem trigInt_sin_lin (y x : ℝ) :
    HasDerivAt (fun ρ : ℝ => Real.sin (y * (ρ - 1))) (Real.cos (y * (x - 1)) * y) x :=
  (trigInt_lin y x).sin

theorem trigInt_cos_lin (y x : ℝ) :
    HasDerivAt (fun ρ : ℝ => Real.cos (y * (ρ - 1))) (-Real.sin (y * (x - 1)) * y) x :=
  (trigInt_lin y x).cos

theorem integral_phi0 (y : ℝ) (hy : y ≠ 0) :
    ∫ ρ in (0 : ℝ)..2, (Real.cos (y * (ρ - 1)) - Real.cos y) =
      2 * Real.sin y / y - 2 * Real.cos y := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 2,
      HasDerivAt (fun ρ : ℝ => Real.sin (y * (ρ - 1)) / y - ρ * Real.cos y)
        (Real.cos (y * (x - 1)) - Real.cos y) x := by
    intro x _
    have hc : Real.cos (y * (x - 1)) * y / y = Real.cos (y * (x - 1)) := by
      rw [mul_div_assoc, div_self hy, mul_one]
    have h := ((trigInt_sin_lin y x).div_const y).sub
      ((hasDerivAt_id' x).mul_const (Real.cos y))
    refine h.congr_deriv ?_
    linear_combination hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e0 : y * ((0 : ℝ) - 1) = -y := by ring
  have e2 : y * ((2 : ℝ) - 1) = y := by ring
  simp only [e0, e2, Real.sin_neg]
  ring

theorem integral_phi1 (y : ℝ) (hy : y ≠ 0) :
    ∫ ρ in (0 : ℝ)..2, (Real.sin (y * (ρ - 1)) - (ρ - 1) * Real.sin y) = 0 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 2,
      HasDerivAt
        (fun ρ : ℝ => -Real.cos (y * (ρ - 1)) / y - (ρ - 1) * (ρ - 1) / 2 * Real.sin y)
        (Real.sin (y * (x - 1)) - (x - 1) * Real.sin y) x := by
    intro x _
    have hsub : HasDerivAt (fun ρ : ℝ => ρ - 1) 1 x := (hasDerivAt_id' x).sub_const 1
    have hc : -(-Real.sin (y * (x - 1)) * y) / y = Real.sin (y * (x - 1)) := by
      rw [neg_mul, neg_neg, mul_div_assoc, div_self hy, mul_one]
    have h := ((trigInt_cos_lin y x).neg.div_const y).sub
      (((hsub.mul hsub).div_const 2).mul_const (Real.sin y))
    refine h.congr_deriv ?_
    linear_combination hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e0 : y * ((0 : ℝ) - 1) = -y := by ring
  have e2 : y * ((2 : ℝ) - 1) = y := by ring
  simp only [e0, e2, Real.cos_neg]
  ring

theorem integral_x_phi1 (y : ℝ) (hy : y ≠ 0) :
    ∫ ρ in (0 : ℝ)..2, (ρ - 1) * (Real.sin (y * (ρ - 1)) - (ρ - 1) * Real.sin y) =
      2 * (Real.sin y - y * Real.cos y) / y ^ 2 - 2 / 3 * Real.sin y := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 2,
      HasDerivAt
        (fun ρ : ℝ => -((ρ - 1) * Real.cos (y * (ρ - 1))) / y +
          Real.sin (y * (ρ - 1)) / y ^ 2 - (ρ - 1) * (ρ - 1) * (ρ - 1) / 3 * Real.sin y)
        ((x - 1) * (Real.sin (y * (x - 1)) - (x - 1) * Real.sin y)) x := by
    intro x _
    have hsub : HasDerivAt (fun ρ : ℝ => ρ - 1) 1 x := (hasDerivAt_id' x).sub_const 1
    have hc : -(1 * Real.cos (y * (x - 1)) + (x - 1) * (-Real.sin (y * (x - 1)) * y)) / y
        + Real.cos (y * (x - 1)) * y / y ^ 2 = (x - 1) * Real.sin (y * (x - 1)) := by
      field_simp
      ring
    have h := ((((hsub.mul (trigInt_cos_lin y x)).neg.div_const y).add
      ((trigInt_sin_lin y x).div_const (y ^ 2))).sub
      ((((hsub.mul hsub).mul hsub).div_const 3).mul_const (Real.sin y)))
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply]
    linear_combination hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e0 : y * ((0 : ℝ) - 1) = -y := by ring
  have e2 : y * ((2 : ℝ) - 1) = y := by ring
  simp only [e0, e2, Real.cos_neg, Real.sin_neg]
  field_simp
  ring

theorem integral_x_phi0 (y : ℝ) (hy : y ≠ 0) :
    ∫ ρ in (0 : ℝ)..2, (ρ - 1) * (Real.cos (y * (ρ - 1)) - Real.cos y) = 0 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 2,
      HasDerivAt
        (fun ρ : ℝ => (ρ - 1) * Real.sin (y * (ρ - 1)) / y +
          Real.cos (y * (ρ - 1)) / y ^ 2 - (ρ - 1) * (ρ - 1) / 2 * Real.cos y)
        ((x - 1) * (Real.cos (y * (x - 1)) - Real.cos y)) x := by
    intro x _
    have hsub : HasDerivAt (fun ρ : ℝ => ρ - 1) 1 x := (hasDerivAt_id' x).sub_const 1
    have hc : (1 * Real.sin (y * (x - 1)) + (x - 1) * (Real.cos (y * (x - 1)) * y)) / y
        + -Real.sin (y * (x - 1)) * y / y ^ 2 = (x - 1) * Real.cos (y * (x - 1)) := by
      field_simp
      ring
    have h := (((hsub.mul (trigInt_sin_lin y x)).div_const y).add
      ((trigInt_cos_lin y x).div_const (y ^ 2))).sub
      (((hsub.mul hsub).div_const 2).mul_const (Real.cos y))
    refine h.congr_deriv ?_
    linear_combination hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e0 : y * ((0 : ℝ) - 1) = -y := by ring
  have e2 : y * ((2 : ℝ) - 1) = y := by ring
  simp only [e0, e2, Real.cos_neg, Real.sin_neg]
  ring

theorem pi_lt_yR : π < yR := by
  have h := Real.pi_lt_d2
  unfold yR
  norm_num at h ⊢
  linarith

theorem yR_lt : yR < 3 * π / 2 := by
  have h := Real.pi_gt_d2
  unfold yR
  norm_num at h ⊢
  linarith

theorem cos_yR_neg : Real.cos yR < 0 :=
  Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos, pi_lt_yR])
    (by linarith [yR_lt])

theorem sin_yR_neg : Real.sin yR < 0 := by
  have h1 : Real.sin (yR - π) = -Real.sin yR := Real.sin_sub_pi yR
  have h2 : 0 < Real.sin (yR - π) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [pi_lt_yR]) (by linarith [yR_lt, Real.pi_pos])
  linarith

theorem A_pos : 0 < Real.cos (yR / 3) - Real.cos yR := by
  have h1 : 0 < Real.cos (yR / 3) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, pi_lt_yR], by linarith [yR_lt]⟩
  linarith [cos_yR_neg]

theorem B_pos : 0 < Real.sin (yR / 3) - Real.sin yR / 3 := by
  have h1 : 0 < Real.sin (yR / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, pi_lt_yR])
      (by linarith [yR_lt, Real.pi_pos])
  linarith [sin_yR_neg]

end PositiveSplitting.Stages
