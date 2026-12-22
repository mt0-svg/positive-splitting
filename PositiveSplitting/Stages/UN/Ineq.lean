/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The sector and count inequalities of Theorem 8.1 (Section 8 of the paper)

* `sector_coeff`: `ρ (1 + u/n)` with `ρ > 0`, `|u| ≤ W` and `n > W (1 + 1/ε)` lies in the sector
  `0 < Re z, |Im z| ≤ ε Re z` (the sector read on `1 + u/n`).
* `count_le`: `n0 + ⌈W (1 + 1/ε)⌉ ≤ (n0 + W + 1)(1 + 1/ε)`.
-/

namespace PositiveSplitting.UN

theorem sector_coeff {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} {W ε : ℝ} (hε : 0 < ε) (hW : 0 ≤ W)
    (hn : W * (1 + 1 / ε) < n) {u : ℂ} (hu : ‖u‖ ≤ W) :
    0 < ((ρ : ℂ) * (1 + (n : ℂ)⁻¹ * u)).re ∧
      |((ρ : ℂ) * (1 + (n : ℂ)⁻¹ * u)).im| ≤ ε * ((ρ : ℂ) * (1 + (n : ℂ)⁻¹ * u)).re := by
  have hεinv : 0 ≤ 1 / ε := div_nonneg zero_le_one hε.le
  have hWle : W ≤ W * (1 + 1 / ε) := by
    have h : 0 ≤ W * (1 / ε) := mul_nonneg hW hεinv
    nlinarith [h]
  have hN : (0 : ℝ) < n := lt_of_le_of_lt (le_trans hW hWle) hn
  have hWN : W < (n : ℝ) := lt_of_le_of_lt hWle hn
  have hcast : (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  have htpos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hN
  have htN : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ hN.ne'
  have e : ε * (1 / ε) = 1 := mul_one_div_cancel hε.ne'
  have hm : ε * (W * (1 + 1 / ε)) < ε * n := mul_lt_mul_of_pos_left hn hε
  have e2 : ε * (W * (1 + 1 / ε)) = ε * W + W := by linear_combination W * e
  have hkey : W ≤ ε * (n - W) := by linarith
  rw [hcast]
  set t : ℝ := (n : ℝ)⁻¹ with ht
  have hre : ((ρ : ℂ) * (1 + (t : ℂ) * u)).re = ρ * (1 + t * u.re) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : ((ρ : ℂ) * (1 + (t : ℂ) * u)).im = ρ * (t * u.im) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre, him]
  have ha : |u.re| ≤ W := (Complex.abs_re_le_norm u).trans hu
  have hb : |u.im| ≤ W := (Complex.abs_im_le_norm u).trans hu
  have hal : -W ≤ u.re := (abs_le.mp ha).1
  have h1 : t * W < 1 := by linarith [mul_lt_mul_of_pos_left hWN htpos]
  have h2 : t * (-W) ≤ t * u.re := mul_le_mul_of_nonneg_left hal htpos.le
  have hpos : 0 < 1 + t * u.re := by linarith
  refine ⟨mul_pos hρ hpos, ?_⟩
  have h3 : t * W ≤ ε * (1 - t * W) := by
    have e3 : t * (ε * (n - W)) = ε * (1 - t * W) := by linear_combination ε * htN
    have h3' := mul_le_mul_of_nonneg_left hkey htpos.le
    linarith
  have hρt : ρ * (t * |u.im|) ≤ ρ * (t * W) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb htpos.le) hρ.le
  have h4 : ρ * (t * W) ≤ ρ * (ε * (1 - t * W)) := mul_le_mul_of_nonneg_left h3 hρ.le
  have hle : 1 - t * W ≤ 1 + t * u.re := by linarith
  have h5 : ρ * (ε * (1 - t * W)) ≤ ε * (ρ * (1 + t * u.re)) := by
    nlinarith [mul_nonneg (mul_nonneg hρ.le hε.le) (sub_nonneg.mpr hle)]
  rw [abs_mul, abs_mul, abs_of_pos hρ, abs_of_pos htpos]
  linarith

theorem count_le (n0 : ℕ) {W ε : ℝ} (hε : 0 < ε) (hW : 0 ≤ W) :
    ((n0 + ⌈W * (1 + 1 / ε)⌉₊ : ℕ) : ℝ) ≤ (n0 + W + 1) * (1 + 1 / ε) := by
  have hεinv : 0 ≤ 1 / ε := div_nonneg zero_le_one hε.le
  have hx : 0 ≤ W * (1 + 1 / ε) := mul_nonneg hW (by linarith)
  have hc : (⌈W * (1 + 1 / ε)⌉₊ : ℝ) < W * (1 + 1 / ε) + 1 := Nat.ceil_lt_add_one hx
  have hn0 : (0 : ℝ) ≤ n0 := Nat.cast_nonneg n0
  have h2 : 0 ≤ (n0 : ℝ) * (1 / ε) := mul_nonneg hn0 hεinv
  rw [Nat.cast_add]
  nlinarith [hc, h2, hεinv]

end PositiveSplitting.UN
