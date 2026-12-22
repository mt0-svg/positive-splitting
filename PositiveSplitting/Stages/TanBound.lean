/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.TrigInt

@[expose] public section

/-!
# `tan yR < yR`

Lemma 6.4 of the paper: the root `y1` of
`tan y = y` in `(π, 3π/2)` exceeds `yR = 4.493392`, in the form used by the Rayleigh bound,
`sin yR - yR cos yR > 0` (`S_pos`). Proof: `sin_bound` (degree 3, remainder `x^5/100`) at
`δ = 3π/2 - yR` and `δ/2`, `cos δ = 1 - 2 sin^2(δ/2)`, `π` to 6 digits.
-/

namespace PositiveSplitting.Stages

open Real

theorem tan_yR_lt_aux : Real.tan (4493392 / 1000000) < 4493392 / 1000000 := by
  have hπ1 := pi_gt_d6
  have hπ2 := pi_lt_d6
  set y : ℝ := 4493392 / 1000000 with hy
  set δ : ℝ := 3 * π / 2 - y with hδ
  have hlo : (218996 / 1000000 : ℝ) ≤ δ := by rw [hδ, hy]; linarith
  have hhi : δ ≤ 2189975 / 10000000 := by rw [hδ, hy]; linarith
  -- tan y = 1 / tan δ
  have h1 : tan y = (tan δ)⁻¹ := by
    rw [← tan_sub_pi, show y - π = π / 2 - δ by rw [hδ]; ring, tan_pi_div_two_sub]
  -- sin δ from below
  have hs := sin_bound (x := δ) (by rw [abs_of_pos (by linarith)]; linarith)
  rw [abs_of_pos (by linarith : (0 : ℝ) < δ)] at hs
  have hs' : δ - δ ^ 3 / 6 - δ ^ 5 / 100 ≤ sin δ := by
    have := (abs_le.1 hs).1; linarith
  have hsin : (218996 / 1000000 : ℝ) - (218996 / 1000000) ^ 3 / 6 - (2189975 / 10000000) ^ 5 / 100
      ≤ sin δ := by
    have m1 : (218996 / 1000000 : ℝ) - (218996 / 1000000) ^ 3 / 6 ≤ δ - δ ^ 3 / 6 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hlo) (sub_nonneg.2 hlo)]
    have m2 : δ ^ 5 ≤ (2189975 / 10000000 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) hhi 5
    linarith
  -- cos δ = 1 - 2 sin (δ/2)^2 from above
  have hs2 := sin_bound (x := δ / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  rw [abs_of_pos (by linarith : (0 : ℝ) < δ / 2)] at hs2
  have hs2' : δ / 2 - (δ / 2) ^ 3 / 6 - (δ / 2) ^ 5 / 100 ≤ sin (δ / 2) := by
    have := (abs_le.1 hs2).1; linarith
  set c : ℝ := (109498 / 1000000 : ℝ) - (109498 / 1000000) ^ 3 / 6 - (10949875 / 100000000) ^ 5 / 100
    with hc
  have hsin2 : c ≤ sin (δ / 2) := by
    have m1 : (109498 / 1000000 : ℝ) - (109498 / 1000000) ^ 3 / 6 ≤ δ / 2 - (δ / 2) ^ 3 / 6 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hlo) (sub_nonneg.2 hlo)]
    have m2 : (δ / 2) ^ 5 ≤ (10949875 / 100000000 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
    linarith
  have hc0 : 0 ≤ c := by rw [hc]; norm_num
  have hcos : cos δ ≤ 1 - 2 * c ^ 2 := by
    have e : cos δ = 1 - 2 * sin (δ / 2) ^ 2 := by
      rw [show δ = 2 * (δ / 2) by ring, cos_two_mul', cos_sq']; ring_nf
    rw [e]
    nlinarith [mul_le_mul hsin2 hsin2 hc0 (hc0.trans hsin2)]
  -- tan δ > 1 / y
  have hsinpos : 0 < sin δ := lt_of_lt_of_le (by norm_num) hsin
  have hcospos : 0 < cos δ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have key : cos δ < y * sin δ := by
    have : (1 : ℝ) - 2 * c ^ 2 <
        y * ((218996 / 1000000 : ℝ) - (218996 / 1000000) ^ 3 / 6 - (2189975 / 10000000) ^ 5 / 100) := by
      rw [hc, hy]; norm_num
    exact lt_of_le_of_lt hcos (lt_of_lt_of_le this
      (mul_le_mul_of_nonneg_left hsin (show (0 : ℝ) ≤ y by rw [hy]; norm_num)))
  rw [h1, tan_eq_sin_div_cos, inv_div, div_lt_iff₀ hsinpos]
  exact key

theorem tan_yR_lt : Real.tan yR < yR := tan_yR_lt_aux

theorem S_pos : 0 < Real.sin yR - yR * Real.cos yR := by
  have hc := cos_yR_neg
  have h := tan_yR_lt
  rw [Real.tan_eq_sin_div_cos, div_lt_iff_of_neg hc] at h
  linarith

end PositiveSplitting.Stages
