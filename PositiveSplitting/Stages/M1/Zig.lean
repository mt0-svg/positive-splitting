/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Lemma 6.6, part (a) of the proof: the zigzag of one cell

On a cell of relative length 1, the slope `2 τ - 1` (`τ ∈ [0, 1]`) is replaced by the slopes
`+1, -1, +1, -1` switching at `za τ ≤ zb τ ≤ zc τ`:
`zb = (2 - τ)/3`, `za, zc = (τ + 1)/3 ∓ √((τ + 1)(2 - τ)/18)`. Then `a^k - b^k + c^k = τ` for
`k = 1, 2, 3` (`zig_pow1` to `zig_pow3`), so the zigzag has the same end value, area and first
moment as the segment (part (a) of the proof of Lemma 6.6). `cell_psi0` to `cell_psi2`: for the three closed-form constraint polynomials, the
alternating sum over the four switches `x0 + h a, x0 + h b, x0 + h c, x0 + h` of one cell is
`(1 - τ)(ψ(x0) - ψ(x0 + h))`.
-/

namespace PositiveSplitting.M1

noncomputable def zr (τ : ℝ) : ℝ := Real.sqrt ((τ + 1) * (2 - τ) / 18)
noncomputable def za (τ : ℝ) : ℝ := (τ + 1) / 3 - zr τ
noncomputable def zb (τ : ℝ) : ℝ := (2 - τ) / 3
noncomputable def zc (τ : ℝ) : ℝ := (τ + 1) / 3 + zr τ

theorem zig_aux_sq (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    zr τ ^ 2 = (τ + 1) * (2 - τ) / 18 := by
  unfold zr
  rw [Real.sq_sqrt]
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)

theorem zig_aux_le_zr (τ x : ℝ) (h : x ^ 2 ≤ (τ + 1) * (2 - τ) / 18) : x ≤ zr τ := by
  unfold zr
  exact le_trans (le_abs_self x) (Real.abs_le_sqrt h)

theorem zig_aux_zr_le (τ y : ℝ) (hy : 0 ≤ y) (h : (τ + 1) * (2 - τ) / 18 ≤ y ^ 2) :
    zr τ ≤ y := by
  unfold zr
  calc Real.sqrt ((τ + 1) * (2 - τ) / 18) ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt h
    _ = y := Real.sqrt_sq hy

theorem zig_aux_zr_nonneg (τ : ℝ) : 0 ≤ zr τ := by
  unfold zr
  exact Real.sqrt_nonneg _

theorem zig_pow1 (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : za τ - zb τ + zc τ = τ := by
  unfold za zb zc
  ring

theorem zig_pow2 (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : za τ ^ 2 - zb τ ^ 2 + zc τ ^ 2 = τ := by
  have hr := zig_aux_sq τ h0 h1
  unfold za zb zc
  linear_combination 2 * hr

theorem zig_pow3 (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : za τ ^ 3 - zb τ ^ 3 + zc τ ^ 3 = τ := by
  have hr := zig_aux_sq τ h0 h1
  unfold za zb zc
  linear_combination (2 * (τ + 1)) * hr

theorem zig_order (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    0 ≤ za τ ∧ za τ ≤ zb τ ∧ zb τ ≤ zc τ ∧ zc τ ≤ 1 := by
  have hr0 := zig_aux_zr_nonneg τ
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold za
    have := zig_aux_zr_le τ ((τ + 1) / 3) (by linarith) (by nlinarith [mul_nonneg h0 h0])
    linarith
  · unfold za zb
    have := zig_aux_le_zr τ ((2 * τ - 1) / 3) (by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)])
    linarith
  · unfold zb zc
    have := zig_aux_le_zr τ ((1 - 2 * τ) / 3) (by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)])
    linarith
  · unfold zc
    have := zig_aux_zr_le τ ((2 - τ) / 3) (by linarith)
      (by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 - τ) (sub_nonneg.2 h1)])
    linarith

theorem cell_psi0 (x0 h a b c τ : ℝ) (h1 : a - b + c = τ) :
    (1 - (x0 + h * a)) - (1 - (x0 + h * b)) + (1 - (x0 + h * c)) - (1 - (x0 + h)) =
      (1 - τ) * ((1 - x0) - (1 - (x0 + h))) := by
  linear_combination (-h) * h1

theorem cell_psi1 (x0 h a b c τ : ℝ) (h1 : a - b + c = τ) (h2 : a ^ 2 - b ^ 2 + c ^ 2 = τ) :
    (1 - (x0 + h * a)) ^ 2 - (1 - (x0 + h * b)) ^ 2 + (1 - (x0 + h * c)) ^ 2 - (1 - (x0 + h)) ^ 2 =
      (1 - τ) * ((1 - x0) ^ 2 - (1 - (x0 + h)) ^ 2) := by
  linear_combination (-2 * (1 - x0) * h) * h1 + h ^ 2 * h2

theorem cell_psi2 (x0 h a b c τ : ℝ) (h1 : a - b + c = τ) (h2 : a ^ 2 - b ^ 2 + c ^ 2 = τ)
    (h3 : a ^ 3 - b ^ 3 + c ^ 3 = τ) :
    ((1 - (x0 + h * a) ^ 3) / 3 - (x0 + h * a) * (1 - (x0 + h * a) ^ 2) / 2) -
      ((1 - (x0 + h * b) ^ 3) / 3 - (x0 + h * b) * (1 - (x0 + h * b) ^ 2) / 2) +
      ((1 - (x0 + h * c) ^ 3) / 3 - (x0 + h * c) * (1 - (x0 + h * c) ^ 2) / 2) -
      ((1 - (x0 + h) ^ 3) / 3 - (x0 + h) * (1 - (x0 + h) ^ 2) / 2) =
      (1 - τ) * (((1 - x0 ^ 3) / 3 - x0 * (1 - x0 ^ 2) / 2) -
        ((1 - (x0 + h) ^ 3) / 3 - (x0 + h) * (1 - (x0 + h) ^ 2) / 2)) := by
  linear_combination (h * (x0 ^ 2 - 1) / 2) * h1 + (x0 * h ^ 2 / 2) * h2 + (h ^ 3 / 6) * h3

end PositiveSplitting.M1
