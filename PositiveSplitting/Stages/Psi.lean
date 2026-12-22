/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

/-!
# The projection polynomials of L2 and polynomial integrals

Section 6 of the paper, Projection: with `x = ρ - 1`, `ψ0 = 1 - x^2`, `ψ1 = x (1 - x^2)` on `[0, 2]`.

* `integral_poly6`: `∫_a^{a+L}` of a polynomial of degree 6 in `ρ - a`.
* `hasDerivAt_psi0`, `hasDerivAt_psi1`, the values at `0` and `2`, and the integrals
  `∫ ψ0 = 4/3`, `∫ ψ1 = 0`, `∫ ρ ψ0 = 4/3`, `∫ ρ ψ1 = 4/15`, `∫ ψ0^2 = 16/15`, `∫ ψ1^2 = 16/105`,
  `∫ ψ0'^2 = 8/3`, `∫ ψ1'^2 = 8/5`.
-/

namespace PositiveSplitting.Stages

/-- `ψ0 = 1 - (ρ - 1)^2`. -/
def psi0 (ρ : ℝ) : ℝ := 1 - (ρ - 1) ^ 2

/-- `ψ1 = (ρ - 1) (1 - (ρ - 1)^2)`. -/
def psi1 (ρ : ℝ) : ℝ := (ρ - 1) * (1 - (ρ - 1) ^ 2)

/-- `ψ0' = -2 (ρ - 1)`. -/
def dpsi0 (ρ : ℝ) : ℝ := -2 * (ρ - 1)

/-- `ψ1' = 1 - 3 (ρ - 1)^2`. -/
def dpsi1 (ρ : ℝ) : ℝ := 1 - 3 * (ρ - 1) ^ 2

theorem integral_poly6 (a L c0 c1 c2 c3 c4 c5 c6 : ℝ) :
    ∫ ρ in a..(a + L), (c0 + c1 * (ρ - a) + c2 * (ρ - a) ^ 2 + c3 * (ρ - a) ^ 3 +
      c4 * (ρ - a) ^ 4 + c5 * (ρ - a) ^ 5 + c6 * (ρ - a) ^ 6) =
      c0 * L + c1 * L ^ 2 / 2 + c2 * L ^ 3 / 3 + c3 * L ^ 4 / 4 + c4 * L ^ 5 / 5 +
        c5 * L ^ 6 / 6 + c6 * L ^ 7 / 7 := by
  have hderiv : ∀ x ∈ Set.uIcc a (a + L), HasDerivAt
      (fun ρ : ℝ => c0 * (ρ - a) + c1 * (ρ - a) ^ 2 / 2 + c2 * (ρ - a) ^ 3 / 3 +
        c3 * (ρ - a) ^ 4 / 4 + c4 * (ρ - a) ^ 5 / 5 + c5 * (ρ - a) ^ 6 / 6 +
        c6 * (ρ - a) ^ 7 / 7)
      (c0 + c1 * (x - a) + c2 * (x - a) ^ 2 + c3 * (x - a) ^ 3 + c4 * (x - a) ^ 4 +
        c5 * (x - a) ^ 5 + c6 * (x - a) ^ 6) x := by
    intro x _
    have hs : HasDerivAt (fun ρ : ℝ => ρ - a) 1 x := (hasDerivAt_id' x).sub_const a
    have h := ((((((hs.const_mul c0).add (((hs.fun_pow 2).const_mul c1).div_const 2)).add
      (((hs.fun_pow 3).const_mul c2).div_const 3)).add
      (((hs.fun_pow 4).const_mul c3).div_const 4)).add
      (((hs.fun_pow 5).const_mul c4).div_const 5)).add
      (((hs.fun_pow 6).const_mul c5).div_const 6)).add
      (((hs.fun_pow 7).const_mul c6).div_const 7)
    refine h.congr_deriv ?_
    norm_num <;> ring
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)).trans ?_
  try dsimp only
  ring

theorem psi_integral_zero_two (g : ℝ → ℝ) (c0 c1 c2 c3 c4 c5 c6 : ℝ)
    (h : ∀ ρ, g ρ = c0 + c1 * ρ + c2 * ρ ^ 2 + c3 * ρ ^ 3 + c4 * ρ ^ 4 + c5 * ρ ^ 5 +
      c6 * ρ ^ 6) :
    ∫ ρ in (0 : ℝ)..2, g ρ = c0 * 2 + c1 * 2 ^ 2 / 2 + c2 * 2 ^ 3 / 3 + c3 * 2 ^ 4 / 4 +
      c4 * 2 ^ 5 / 5 + c5 * 2 ^ 6 / 6 + c6 * 2 ^ 7 / 7 := by
  have h2 := integral_poly6 0 2 c0 c1 c2 c3 c4 c5 c6
  rw [zero_add] at h2
  simp only [sub_zero] at h2
  simp only [h]
  exact h2

theorem hasDerivAt_psi0 (ρ : ℝ) : HasDerivAt psi0 (dpsi0 ρ) ρ := by
  have hs : HasDerivAt (fun x : ℝ => x - 1) 1 ρ := (hasDerivAt_id' ρ).sub_const 1
  have hc : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 ρ := hasDerivAt_const _ _
  have h := hc.sub (hs.fun_pow 2)
  show HasDerivAt (fun x : ℝ => 1 - (x - 1) ^ 2) (dpsi0 ρ) ρ
  refine h.congr_deriv ?_
  norm_num [dpsi0] <;> ring

theorem hasDerivAt_psi1 (ρ : ℝ) : HasDerivAt psi1 (dpsi1 ρ) ρ := by
  have hs : HasDerivAt (fun x : ℝ => x - 1) 1 ρ := (hasDerivAt_id' ρ).sub_const 1
  have hc : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 ρ := hasDerivAt_const _ _
  have hq := hc.sub (hs.fun_pow 2)
  have h := hs.mul hq
  show HasDerivAt (fun x : ℝ => (x - 1) * (1 - (x - 1) ^ 2)) (dpsi1 ρ) ρ
  refine h.congr_deriv ?_
  norm_num [dpsi1] <;> ring

theorem psi0_zero : psi0 0 = 0 := by
  norm_num [psi0]

theorem psi0_two : psi0 2 = 0 := by
  norm_num [psi0]

theorem psi1_zero : psi1 0 = 0 := by
  norm_num [psi1]

theorem psi1_two : psi1 2 = 0 := by
  norm_num [psi1]

theorem integral_psi0 : ∫ ρ in (0 : ℝ)..2, psi0 ρ = 4 / 3 := by
  rw [psi_integral_zero_two psi0 0 2 (-1) 0 0 0 0 (fun ρ => by simp only [psi0]; ring)]
  norm_num

theorem integral_psi1 : ∫ ρ in (0 : ℝ)..2, psi1 ρ = 0 := by
  rw [psi_integral_zero_two psi1 0 (-2) 3 (-1) 0 0 0 (fun ρ => by simp only [psi1]; ring)]
  norm_num

theorem integral_mul_psi0 : ∫ ρ in (0 : ℝ)..2, ρ * psi0 ρ = 4 / 3 := by
  rw [psi_integral_zero_two (fun ρ => ρ * psi0 ρ) 0 0 2 (-1) 0 0 0
    (fun ρ => by simp only [psi0]; ring)]
  norm_num

theorem integral_mul_psi1 : ∫ ρ in (0 : ℝ)..2, ρ * psi1 ρ = 4 / 15 := by
  rw [psi_integral_zero_two (fun ρ => ρ * psi1 ρ) 0 0 (-2) 3 (-1) 0 0
    (fun ρ => by simp only [psi1]; ring)]
  norm_num

theorem integral_psi0_sq : ∫ ρ in (0 : ℝ)..2, psi0 ρ ^ 2 = 16 / 15 := by
  rw [psi_integral_zero_two (fun ρ => psi0 ρ ^ 2) 0 0 4 (-4) 1 0 0
    (fun ρ => by simp only [psi0]; ring)]
  norm_num

theorem integral_psi1_sq : ∫ ρ in (0 : ℝ)..2, psi1 ρ ^ 2 = 16 / 105 := by
  rw [psi_integral_zero_two (fun ρ => psi1 ρ ^ 2) 0 0 4 (-12) 13 (-6) 1
    (fun ρ => by simp only [psi1]; ring)]
  norm_num

theorem integral_dpsi0_sq : ∫ ρ in (0 : ℝ)..2, dpsi0 ρ ^ 2 = 8 / 3 := by
  rw [psi_integral_zero_two (fun ρ => dpsi0 ρ ^ 2) 4 (-8) 4 0 0 0 0
    (fun ρ => by simp only [dpsi0]; ring)]
  norm_num

theorem integral_dpsi1_sq : ∫ ρ in (0 : ℝ)..2, dpsi1 ρ ^ 2 = 8 / 5 := by
  rw [psi_integral_zero_two (fun ρ => dpsi1 ρ ^ 2) 4 (-24) 48 (-36) 9 0 0
    (fun ρ => by simp only [dpsi1]; ring)]
  norm_num

end PositiveSplitting.Stages
