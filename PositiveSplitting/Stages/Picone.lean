/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

/-!
# Picone on an interval, with right derivatives

Lemma 6.3 of the paper.

* `picone_interval`: if `g(a) = g(b) = 0` and `k (b - a) < π`, then `k^2 ∫_a^b g^2 ≤ ∫_a^b g'^2`, for `g`
  continuous on `[a, b]` with a right derivative `g'` on `(a, b)` (so `g` may have kinks).
  With `w = -k tan(k (x - m))`, `m` the midpoint, `w' = -k^2 - w^2` and
  `g'^2 - k^2 g^2 = (g' - w g)^2 + (w g^2)'`; the boundary term vanishes.
* `ibp_right`: `∫_a^b u' p' = -∫_a^b u p''` when `u(a) = u(b) = 0`, `u'` a right derivative.
-/

namespace PositiveSplitting.Stages

open Real Set MeasureTheory intervalIntegral

theorem picone_interval (a b k : ℝ) (g g' : ℝ → ℝ) (hab : a < b) (hk : 0 < k)
    (hkL : k * (b - a) < π) (hc : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivWithinAt g (g' x) (Ioi x) x)
    (hi : IntervalIntegrable g' volume a b)
    (hi2 : IntervalIntegrable (fun x => g' x ^ 2) volume a b)
    (ha : g a = 0) (hb : g b = 0) :
    k ^ 2 * ∫ x in a..b, g x ^ 2 ≤ ∫ x in a..b, g' x ^ 2 := by
  set m := (a + b) / 2 with hm
  have hcos : ∀ x ∈ Icc a b, 0 < Real.cos (k * (x - m)) := by
    intro x hx
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · nlinarith [hx.1, hx.2]
    · nlinarith [hx.1, hx.2]
  set w : ℝ → ℝ := fun x => -k * Real.tan (k * (x - m)) with hw_def
  set w' : ℝ → ℝ := fun x => -k ^ 2 - w x ^ 2 with hw'_def
  have hw : ∀ x ∈ Icc a b, HasDerivAt w (w' x) x := by
    intro x hx
    have hc0 := (hcos x hx).ne'
    have h1 : HasDerivAt (fun x => k * (x - m)) k x := by
      simpa using ((hasDerivAt_id x).sub_const m).const_mul k
    have h2 := ((Real.hasDerivAt_tan hc0).comp x h1).const_mul (-k)
    convert h2 using 1
    · rw [hw_def]; rfl
    have hs := Real.sin_sq_add_cos_sq (k * (x - m))
    have e : w' x - -k * (1 / Real.cos (k * (x - m)) ^ 2 * k) =
        k ^ 2 * (1 - (Real.sin (k * (x - m)) ^ 2 + Real.cos (k * (x - m)) ^ 2)) /
          Real.cos (k * (x - m)) ^ 2 := by
      simp only [hw'_def, hw_def, Real.tan_eq_sin_div_cos]
      field_simp
      ring
    rw [hs, sub_self, mul_zero, zero_div, sub_eq_zero] at e
    exact e
  have hwc : ContinuousOn w (Icc a b) := fun x hx => (hw x hx).continuousAt.continuousWithinAt
  have hw'c : ContinuousOn w' (Icc a b) := by
    simp only [hw'_def]
    exact continuousOn_const.sub (hwc.pow 2)
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  -- the boundary term
  set F : ℝ → ℝ := fun x => w x * (g x * g x) with hF_def
  set F' : ℝ → ℝ := fun x => w' x * (g x * g x) + w x * (g' x * g x + g x * g' x) with hF'_def
  have hFd : ∀ x ∈ Ioo a b, HasDerivWithinAt F (F' x) (Ioi x) x := by
    intro x hx
    have hwx := (hw x (Ioo_subset_Icc_self hx)).hasDerivWithinAt (s := Ioi x)
    exact hwx.mul ((hd x hx).mul (hd x hx))
  have hFc : ContinuousOn F (Icc a b) := hwc.mul (hc.mul hc)
  have hgw : ContinuousOn (fun x => w x * g x) (Icc a b) := hwc.mul hc
  have hF'i : IntervalIntegrable F' volume a b := by
    have e1 : IntervalIntegrable (fun x => w' x * (g x * g x)) volume a b :=
      ContinuousOn.intervalIntegrable (by rw [huIcc]; exact hw'c.mul (hc.mul hc))
    have e2 : IntervalIntegrable (fun x => (2 * (w x * g x)) * g' x) volume a b :=
      hi.continuousOn_mul (by rw [huIcc]; exact continuousOn_const.mul hgw)
    refine (e1.add e2).congr ?_
    intro x _
    simp only [hF'_def]
    ring
  have hFint : ∫ x in a..b, F' x = F b - F a :=
    integral_eq_sub_of_hasDeriv_right_of_le hab.le hFc hFd hF'i
  have hF0 : F b - F a = 0 := by simp [hF_def, ha, hb]
  -- the main integrand
  have hgi : IntervalIntegrable (fun x => g x ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [huIcc]; exact hc.pow 2)
  have hQi : IntervalIntegrable (fun x => g' x ^ 2 - k ^ 2 * g x ^ 2) volume a b :=
    hi2.sub (hgi.const_mul _)
  have hpt : EqOn (fun x => g' x ^ 2 - k ^ 2 * g x ^ 2 - F' x)
      (fun x => (g' x - w x * g x) ^ 2) (uIcc a b) := by
    intro x _
    simp only [hF'_def, hw'_def]
    ring
  have hsq : 0 ≤ ∫ x in a..b, (g' x - w x * g x) ^ 2 :=
    integral_nonneg hab.le (fun x _ => sq_nonneg _)
  have hsub : ∫ x in a..b, (g' x ^ 2 - k ^ 2 * g x ^ 2 - F' x) =
      (∫ x in a..b, g' x ^ 2) - k ^ 2 * (∫ x in a..b, g x ^ 2) - ∫ x in a..b, F' x := by
    rw [integral_sub hQi hF'i, integral_sub hi2 (hgi.const_mul _), intervalIntegral.integral_const_mul]
  rw [integral_congr hpt] at hsub
  rw [hFint, hF0] at hsub
  linarith

theorem ibp_right (a b : ℝ) (hab : a ≤ b) (u u' p' p'' : ℝ → ℝ)
    (hc : ContinuousOn u (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivWithinAt u (u' x) (Ioi x) x)
    (hi : IntervalIntegrable u' volume a b)
    (hp : ∀ x, HasDerivAt p' (p'' x) x) (hp'' : Continuous p'')
    (ua : u a = 0) (ub : u b = 0) :
    ∫ x in a..b, u' x * p' x = -∫ x in a..b, u x * p'' x := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hp'c : Continuous p' := continuous_iff_continuousAt.2 fun x => (hp x).continuousAt
  have e1 : IntervalIntegrable (fun x => u' x * p' x) volume a b :=
    hi.mul_continuousOn hp'c.continuousOn
  have e2 : IntervalIntegrable (fun x => u x * p'' x) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [huIcc]; exact hc.mul hp''.continuousOn)
  have hFd : ∀ x ∈ Ioo a b, HasDerivWithinAt (fun x => u x * p' x)
      (u' x * p' x + u x * p'' x) (Ioi x) x :=
    fun x hx => (hd x hx).mul (hp x).hasDerivWithinAt
  have h : ∫ x in a..b, (u' x * p' x + u x * p'' x) = u b * p' b - u a * p' a :=
    integral_eq_sub_of_hasDeriv_right_of_le hab (hc.mul hp'c.continuousOn) hFd (e1.add e2)
  rw [integral_add e1 e2, ua, ub, zero_mul, zero_mul, sub_zero] at h
  linarith

end PositiveSplitting.Stages
