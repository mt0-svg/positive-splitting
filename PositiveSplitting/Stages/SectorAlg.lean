/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# The sector of Theorem 7.1, algebraic part (Section 7 of the paper, step 5)

Slopes `|Im| / Re` of a quotient, of `1 + e ζ`, and of a perturbation of a positive real, without
arguments or arctangents: `sec_div` is `tan(α + β) = (t1 + t2) / (1 - t1 t2)` written on slopes,
`sec_one_add` is `t1 = e ib / (1 - e rb)`, `sec_near_real` is `tan(arcsin x) ≤ x / (1 - x^2)`.
-/

namespace PositiveSplitting.Stages

/-- Real core of `sec_div`: the numerator `a p + b q` of `(a + b i) / (p + q i)` is positive and
its imaginary part `b p - a q` has slope at most `(t1 + t2) / (1 - t1 t2)`. -/
theorem sa_div_real (a b p q t1 t2 : ℝ) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (h12 : t1 * t2 < 1)
    (ha : 0 < a) (hp : 0 < p) (hb : |b| ≤ t1 * a) (hq : |q| ≤ t2 * p) :
    0 < a * p + b * q ∧ |b * p - a * q| ≤ (t1 + t2) / (1 - t1 * t2) * (a * p + b * q) := by
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  obtain ⟨hq1, hq2⟩ := abs_le.mp hq
  have h1 : 0 < 1 - t1 * t2 := by linarith
  have hap : 0 < a * p := mul_pos ha hp
  have hbq_abs : |b * q| ≤ (t1 * a) * (t2 * p) := by
    rw [abs_mul]
    exact mul_le_mul hb hq (abs_nonneg _) (by positivity)
  have hbq : -((t1 * a) * (t2 * p)) ≤ b * q := by
    have := (abs_le.mp hbq_abs).1
    linarith
  have hpos_key : (1 - t1 * t2) * (a * p) ≤ a * p + b * q := by nlinarith
  have hpos : 0 < a * p + b * q := by
    have := mul_pos h1 hap
    linarith
  refine ⟨hpos, ?_⟩
  have hS : |b * p - a * q| ≤ (t1 + t2) * (a * p) := by
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hb2) hp.le, mul_nonneg ha.le (sub_nonneg.mpr hq2)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hb1) hp.le, mul_nonneg ha.le (sub_nonneg.mpr hq1)]
  have hmul1 : (1 - t1 * t2) * |b * p - a * q| ≤ (1 - t1 * t2) * ((t1 + t2) * (a * p)) :=
    mul_le_mul_of_nonneg_left hS h1.le
  have hmul2 : (t1 + t2) * ((1 - t1 * t2) * (a * p)) ≤ (t1 + t2) * (a * p + b * q) :=
    mul_le_mul_of_nonneg_left hpos_key (add_nonneg ht1 ht2)
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  nlinarith [hmul1, hmul2]

/-- Real core of `sec_one_add`: `|e ζ.im| ≤ e ib` and `1 + e ζ.re ≥ 1 - e rb > 0`. -/
theorem sa_one_add_real (e rb ib a b : ℝ) (he : 0 ≤ e) (hrb : e * rb < 1) (hre : |a| ≤ rb)
    (him : |b| ≤ ib) :
    0 < 1 + e * a ∧ |e * b| ≤ e * ib / (1 - e * rb) * (1 + e * a) := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp hre
  have hib : 0 ≤ ib := le_trans (abs_nonneg _) him
  have hD : 0 < 1 - e * rb := by linarith
  have hX : 1 - e * rb ≤ 1 + e * a := by nlinarith
  have hXpos : 0 < 1 + e * a := by linarith
  refine ⟨hXpos, ?_⟩
  have hA : |e * b| ≤ e * ib := by
    rw [abs_mul, abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_left him he
  rw [div_mul_eq_mul_div, le_div_iff₀ hD]
  calc |e * b| * (1 - e * rb) ≤ (e * ib) * (1 - e * rb) :=
        mul_le_mul_of_nonneg_right hA hD.le
    _ ≤ (e * ib) * (1 + e * a) := mul_le_mul_of_nonneg_left hX (mul_nonneg he hib)

/-- Real core of `sec_near_real`: `|q| ≤ x / (1 - x^2) * (1 + p)` when `p^2 + q^2 ≤ x^2`. -/
theorem sa_near_real_aux (p q x : ℝ) (hx0 : 0 ≤ x) (hx : x < 1) (hpq : p * p + q * q ≤ x ^ 2)
    (hp : |p| ≤ x) : |q| ≤ x / (1 - x ^ 2) * (1 + p) := by
  obtain ⟨hp1, hp2⟩ := abs_le.mp hp
  have hd : 0 < 1 - x ^ 2 := by nlinarith
  have hd1 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
  have hX : 0 < 1 + p := by linarith
  have hq2 : q ^ 2 ≤ x ^ 2 - p ^ 2 := by nlinarith
  have hnn : 0 ≤ x ^ 2 - p ^ 2 := by nlinarith [sq_nonneg q]
  have hsq_d : (1 - x ^ 2) ^ 2 ≤ 1 - x ^ 2 := by nlinarith [mul_nonneg hd.le (sq_nonneg x)]
  have key : (|q| * (1 - x ^ 2)) ^ 2 ≤ (x * (1 + p)) ^ 2 := by
    have e1 : (|q| * (1 - x ^ 2)) ^ 2 = q ^ 2 * (1 - x ^ 2) ^ 2 := by
      rw [mul_pow, sq_abs]
    rw [e1]
    have h3 : q ^ 2 * (1 - x ^ 2) ^ 2 ≤ (x ^ 2 - p ^ 2) * (1 - x ^ 2) := by
      calc q ^ 2 * (1 - x ^ 2) ^ 2 ≤ (x ^ 2 - p ^ 2) * (1 - x ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_right hq2 (sq_nonneg _)
        _ ≤ (x ^ 2 - p ^ 2) * (1 - x ^ 2) := mul_le_mul_of_nonneg_left hsq_d hnn
    have h4 : (x ^ 2 - p ^ 2) * (1 - x ^ 2) ≤ (x * (1 + p)) ^ 2 := by
      nlinarith [sq_nonneg (x ^ 2 + p)]
    linarith
  have hu : 0 ≤ |q| * (1 - x ^ 2) := mul_nonneg (abs_nonneg _) hd.le
  have hv : 0 ≤ x * (1 + p) := mul_nonneg hx0 hX.le
  have hlin := (sq_le_sq₀ hu hv).mp key
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith

theorem sec_div (z c : ℂ) (t1 t2 : ℝ) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (h12 : t1 * t2 < 1)
    (hz : 0 < z.re) (hc : 0 < c.re) (hzt : |z.im| ≤ t1 * z.re) (hct : |c.im| ≤ t2 * c.re) :
    0 < (z / c).re ∧ |(z / c).im| ≤ (t1 + t2) / (1 - t1 * t2) * (z / c).re := by
  have hn : 0 < Complex.normSq c :=
    Complex.normSq_pos.mpr (fun h => by rw [h] at hc; simp at hc)
  have hre : (z / c).re = (z.re * c.re + z.im * c.im) / Complex.normSq c := by
    rw [Complex.div_re]; ring
  have him : (z / c).im = (z.im * c.re - z.re * c.im) / Complex.normSq c := by
    rw [Complex.div_im]; ring
  obtain ⟨h1, h2⟩ := sa_div_real z.re z.im c.re c.im t1 t2 ht1 ht2 h12 hz hc hzt hct
  rw [hre, him]
  refine ⟨div_pos h1 hn, ?_⟩
  rw [abs_div, abs_of_pos hn]
  have e2 : (t1 + t2) / (1 - t1 * t2) * ((z.re * c.re + z.im * c.im) / Complex.normSq c)
      = ((t1 + t2) / (1 - t1 * t2) * (z.re * c.re + z.im * c.im)) / Complex.normSq c := by
    ring
  rw [e2]
  exact div_le_div_of_nonneg_right h2 hn.le

theorem sec_one_add (e rb ib : ℝ) (ζ : ℂ) (he : 0 ≤ e) (hrb : e * rb < 1) (hre : |ζ.re| ≤ rb)
    (him : |ζ.im| ≤ ib) :
    0 < (1 + (e : ℂ) * ζ).re ∧
      |(1 + (e : ℂ) * ζ).im| ≤ e * ib / (1 - e * rb) * (1 + (e : ℂ) * ζ).re := by
  have hre' : (1 + (e : ℂ) * ζ).re = 1 + e * ζ.re := by simp
  have him' : (1 + (e : ℂ) * ζ).im = e * ζ.im := by simp
  rw [hre', him']
  exact sa_one_add_real e rb ib ζ.re ζ.im he hrb hre him

theorem sec_near_real (R x : ℝ) (ξ : ℂ) (hR : 0 < R) (hx : x < 1) (hξ : ‖ξ‖ ≤ x) :
    0 < ((R : ℂ) * (1 + ξ)).re ∧
      |((R : ℂ) * (1 + ξ)).im| ≤ x / (1 - x ^ 2) * ((R : ℂ) * (1 + ξ)).re := by
  have hx0 : 0 ≤ x := le_trans (norm_nonneg _) hξ
  have hsq : ξ.re * ξ.re + ξ.im * ξ.im ≤ x ^ 2 := by
    have h1 : ‖ξ‖ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ 2
    rwa [Complex.sq_norm, Complex.normSq_apply] at h1
  have hp : |ξ.re| ≤ x := le_trans (Complex.abs_re_le_norm ξ) hξ
  have hre : ((R : ℂ) * (1 + ξ)).re = R * (1 + ξ.re) := by simp
  have him : ((R : ℂ) * (1 + ξ)).im = R * ξ.im := by simp
  rw [hre, him]
  have hX : 0 < 1 + ξ.re := by linarith [(abs_le.mp hp).1]
  refine ⟨mul_pos hR hX, ?_⟩
  have key := sa_near_real_aux ξ.re ξ.im x hx0 hx hsq hp
  rw [abs_mul, abs_of_pos hR]
  calc R * |ξ.im| ≤ R * (x / (1 - x ^ 2) * (1 + ξ.re)) :=
        mul_le_mul_of_nonneg_left key hR.le
    _ = x / (1 - x ^ 2) * (R * (1 + ξ.re)) := by ring

end PositiveSplitting.Stages
