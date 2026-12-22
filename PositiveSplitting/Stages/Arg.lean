/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# The two forms of the sector

`sector_iff_arg_aux`: for `0 ≤ θ < π / 2`, the nonzero `z` with `|arg z| ≤ θ` are the `z` with
`0 < Re z` and `|Im z| ≤ tan θ * Re z`. `sqrt_one_add_tan_sq_div`: the bound of `stages_lower` in the slope
`ε = tan θ` is `1 / (2 sin θ)`.
-/

namespace PositiveSplitting.Stages

theorem arg_abs_le_iff_abs_tan (θ a : ℝ) (hθ : -(Real.pi / 2) < θ) (hθ' : θ < Real.pi / 2)
    (ha : -(Real.pi / 2) < a) (ha' : a < Real.pi / 2) :
    |a| ≤ θ ↔ |Real.tan a| ≤ Real.tan θ := by
  have hm : -θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hθm : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨hθ, hθ'⟩
  have ham : a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨ha, ha'⟩
  have h1 : Real.tan (-θ) ≤ Real.tan a ↔ -θ ≤ a := Real.strictMonoOn_tan.le_iff_le hm ham
  have h2 : Real.tan a ≤ Real.tan θ ↔ a ≤ θ := Real.strictMonoOn_tan.le_iff_le ham hθm
  rw [Real.tan_neg] at h1
  rw [abs_le, abs_le, h1, h2]

theorem sector_iff_arg_aux (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ < Real.pi / 2) (z : ℂ) :
    (z ≠ 0 ∧ |Complex.arg z| ≤ θ) ↔ (0 < z.re ∧ |z.im| ≤ Real.tan θ * z.re) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθl : -(Real.pi / 2) < θ := by linarith
  constructor
  · rintro ⟨hz, h⟩
    have ha : |Complex.arg z| < Real.pi / 2 := lt_of_le_of_lt h hθ'
    have hre : 0 < z.re := by
      rcases Complex.abs_arg_lt_pi_div_two_iff.mp ha with h' | h'
      · exact h'
      · exact absurd h' hz
    refine ⟨hre, ?_⟩
    have hlt := abs_lt.mp ha
    have hA : |Real.tan (Complex.arg z)| ≤ Real.tan θ :=
      (arg_abs_le_iff_abs_tan θ (Complex.arg z) hθl hθ' hlt.1 hlt.2).mp h
    rw [Complex.tan_arg, abs_div, abs_of_pos hre, div_le_iff₀ hre] at hA
    exact hA
  · rintro ⟨hre, h⟩
    have hz : z ≠ 0 := by
      intro h0
      rw [h0] at hre
      simp at hre
    have ha : |Complex.arg z| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have hlt := abs_lt.mp ha
    refine ⟨hz, ?_⟩
    rw [arg_abs_le_iff_abs_tan θ (Complex.arg z) hθl hθ' hlt.1 hlt.2, Complex.tan_arg, abs_div,
      abs_of_pos hre, div_le_iff₀ hre]
    exact h

theorem sqrt_one_add_tan_sq_div (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < Real.pi / 2) :
    Real.sqrt (1 + Real.tan θ ^ 2) / (2 * Real.tan θ) = 1 / (2 * Real.sin θ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ'⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith)
  have hc0 : Real.cos θ ≠ 0 := hcos.ne'
  have hs0 : Real.sin θ ≠ 0 := hsin.ne'
  have hsq : 1 + Real.tan θ ^ 2 = (1 / Real.cos θ) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    linarith [Real.sin_sq_add_cos_sq θ]
  have hs : Real.sqrt (1 + Real.tan θ ^ 2) = 1 / Real.cos θ := by
    rw [hsq]
    exact Real.sqrt_sq (one_div_pos.mpr hcos).le
  rw [hs, Real.tan_eq_sin_div_cos]
  field_simp

end PositiveSplitting.Stages
