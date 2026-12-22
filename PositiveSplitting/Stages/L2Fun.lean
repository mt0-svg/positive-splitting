/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Rayleigh
public import PositiveSplitting.Stages.Psi
public import PositiveSplitting.Stages.CS

@[expose] public section

/-!
# The bound on `||Im D||` in Theorem 6.1(ii)

Section 6 of the paper: for `f` continuous on `[0, 2]`, vanishing at both
ends, with a right derivative `f'` bounded by `T` (here `f = Im D` as a function of `ρ = Re U`),
`ε0 = ∫ f`, `ε1 = ∫ ρ f`, `α = 3 ε0 / 4`, `β = 15 (ε1 - ε0) / 4`, the function
`h = f - α ψ0 - β ψ1` satisfies the hypotheses of `Stages.rayleigh`, and Minkowski gives

`||f|| ≤ (√2 T + |α| ||ψ0'|| + |β| ||ψ1'||) / yR + |α| ||ψ0|| + |β| ||ψ1||`

with `||ψ0||^2 = 16/15`, `||ψ1||^2 = 16/105`, `||ψ0'||^2 = 8/3`, `||ψ1'||^2 = 8/5` (`l2_function_bound`).
-/

namespace PositiveSplitting.Stages

open Real Set MeasureTheory intervalIntegral

theorem continuous_psi0 : Continuous psi0 := by unfold psi0; fun_prop

theorem continuous_psi1 : Continuous psi1 := by unfold psi1; fun_prop

theorem continuous_dpsi0 : Continuous dpsi0 := by unfold dpsi0; fun_prop

theorem continuous_dpsi1 : Continuous dpsi1 := by unfold dpsi1; fun_prop

/-- `√(∫ (c u)^2) = |c| √(∫ u^2)`. -/
theorem sqrt_integral_const_mul_sq (c : ℝ) (u : ℝ → ℝ) (a b : ℝ) :
    Real.sqrt (∫ x in a..b, (c * u x) ^ 2) = |c| * Real.sqrt (∫ x in a..b, u x ^ 2) := by
  have e : ∫ x in a..b, (c * u x) ^ 2 = c ^ 2 * ∫ x in a..b, u x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_congr fun x _ => by ring
  rw [e, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Minkowski for a continuous function and two continuous multiples. -/
theorem sqrt_integral_two_le (c d : ℝ) (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) :
    Real.sqrt (∫ x in (0 : ℝ)..2, (c * u x + d * v x) ^ 2) ≤
      |c| * Real.sqrt (∫ x in (0 : ℝ)..2, u x ^ 2) + |d| * Real.sqrt (∫ x in (0 : ℝ)..2, v x ^ 2) := by
  have h := sqrt_integral_add_sq_le 0 2 (by norm_num) (fun x => c * u x) (fun x => d * v x)
    (((continuous_const.mul hu).pow 2).intervalIntegrable _ _)
    (((continuous_const.mul hv).pow 2).intervalIntegrable _ _)
    (((continuous_const.mul hu).mul (continuous_const.mul hv)).intervalIntegrable _ _)
  rw [sqrt_integral_const_mul_sq, sqrt_integral_const_mul_sq] at h
  exact h

theorem l2_function_bound (f f' : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T) (hfc : Continuous f)
    (hfd : ∀ x ∈ Ioo (0 : ℝ) 2, HasDerivWithinAt f (f' x) (Ioi x) x)
    (hfm : Measurable f') (hfb : ∀ x, |f' x| ≤ T) (hf0 : f 0 = 0) (hf2 : f 2 = 0)
    (ε0 ε1 : ℝ) (hε0 : ∫ x in (0 : ℝ)..2, f x = ε0) (hε1 : ∫ x in (0 : ℝ)..2, x * f x = ε1) :
    Real.sqrt (∫ x in (0 : ℝ)..2, f x ^ 2) ≤
      (Real.sqrt 2 * T + |3 / 4 * ε0| * Real.sqrt (8 / 3) +
          |15 / 4 * (ε1 - ε0)| * Real.sqrt (8 / 5)) / yR +
        |3 / 4 * ε0| * Real.sqrt (16 / 15) + |15 / 4 * (ε1 - ε0)| * Real.sqrt (16 / 105) := by
  set α := 3 / 4 * ε0 with hα
  set β := 15 / 4 * (ε1 - ε0) with hβ
  have huI : uIcc (0 : ℝ) 2 = Icc 0 2 := uIcc_of_le (by norm_num)
  -- the projection
  set p : ℝ → ℝ := fun x => α * psi0 x + β * psi1 x with hp
  set p' : ℝ → ℝ := fun x => α * dpsi0 x + β * dpsi1 x with hp'
  have hpc : Continuous p := (continuous_const.mul continuous_psi0).add
    (continuous_const.mul continuous_psi1)
  have hp'c : Continuous p' := (continuous_const.mul continuous_dpsi0).add
    (continuous_const.mul continuous_dpsi1)
  set h : ℝ → ℝ := fun x => f x - p x with hh
  set h' : ℝ → ℝ := fun x => f' x - p' x with hh'
  -- integrability of f'
  have hf'i : IntervalIntegrable f' volume 0 2 :=
    (intervalIntegrable_const (c := T)).mono_fun' hfm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        show ‖f' x‖ ≤ T
        rw [Real.norm_eq_abs]; exact hfb x)
  have hf'2 : IntervalIntegrable (fun x => f' x ^ 2) volume 0 2 :=
    (intervalIntegrable_const (c := T ^ 2)).mono_fun' (hfm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        show ‖f' x ^ 2‖ ≤ T ^ 2
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfb x) 2)
  have hf'p' : IntervalIntegrable (fun x => f' x * p' x) volume 0 2 :=
    hf'i.mul_continuousOn hp'c.continuousOn
  -- the hypotheses of the Rayleigh bound
  have hcont : Continuous h := hfc.sub hpc
  have hc : ContinuousOn h (Icc 0 2) := hcont.continuousOn
  have hd : ∀ x ∈ Ioo (0 : ℝ) 2, HasDerivWithinAt h (h' x) (Ioi x) x := by
    intro x hx
    have hpd : HasDerivAt p (p' x) x :=
      ((hasDerivAt_psi0 x).const_mul α).add ((hasDerivAt_psi1 x).const_mul β)
    exact (hfd x hx).sub hpd.hasDerivWithinAt
  have hi : IntervalIntegrable h' volume 0 2 := hf'i.sub (hp'c.intervalIntegrable _ _)
  have hi2 : IntervalIntegrable (fun x => h' x ^ 2) volume 0 2 := by
    refine ((hf'2.sub (hf'p'.const_mul 2)).add ((hp'c.pow 2).intervalIntegrable _ _)).congr ?_
    intro x _
    simp only [hh', Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    ring
  have h0 : h 0 = 0 := by simp only [hh, hp, hf0, psi0_zero, psi1_zero]; ring
  have h2 : h 2 = 0 := by simp only [hh, hp, hf2, psi0_two, psi1_two]; ring
  have ifc : IntervalIntegrable f volume 0 2 := hfc.intervalIntegrable _ _
  have ixf : IntervalIntegrable (fun x => x * f x) volume 0 2 :=
    (continuous_id.mul hfc).intervalIntegrable _ _
  have i0 : IntervalIntegrable psi0 volume 0 2 := continuous_psi0.intervalIntegrable _ _
  have i1 : IntervalIntegrable psi1 volume 0 2 := continuous_psi1.intervalIntegrable _ _
  have ix0 : IntervalIntegrable (fun x => x * psi0 x) volume 0 2 :=
    (continuous_id.mul continuous_psi0).intervalIntegrable _ _
  have ix1 : IntervalIntegrable (fun x => x * psi1 x) volume 0 2 :=
    (continuous_id.mul continuous_psi1).intervalIntegrable _ _
  have m0 : ∫ x in (0 : ℝ)..2, h x = 0 := by
    have e : ∫ x in (0 : ℝ)..2, h x =
        (∫ x in (0 : ℝ)..2, f x) - (α * (∫ x in (0 : ℝ)..2, psi0 x) + β * ∫ x in (0 : ℝ)..2, psi1 x) := by
      show ∫ x in (0 : ℝ)..2, (f x - (α * psi0 x + β * psi1 x)) = _
      rw [integral_sub ifc ((i0.const_mul α).add (i1.const_mul β)),
        integral_add (i0.const_mul α) (i1.const_mul β), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rw [e, hε0, integral_psi0, integral_psi1, hα]
    ring
  have m1 : ∫ x in (0 : ℝ)..2, x * h x = 0 := by
    have e : ∫ x in (0 : ℝ)..2, x * h x = (∫ x in (0 : ℝ)..2, x * f x) -
        (α * (∫ x in (0 : ℝ)..2, x * psi0 x) + β * ∫ x in (0 : ℝ)..2, x * psi1 x) := by
      have e' : ∫ x in (0 : ℝ)..2, x * h x =
          ∫ x in (0 : ℝ)..2, (x * f x - (α * (x * psi0 x) + β * (x * psi1 x))) :=
        integral_congr fun x _ => by simp only [hh, hp]; ring
      rw [e', integral_sub ixf ((ix0.const_mul α).add (ix1.const_mul β)),
        integral_add (ix0.const_mul α) (ix1.const_mul β), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rw [e, hε1, integral_mul_psi0, integral_mul_psi1, hα, hβ]
    ring
  have hR := rayleigh h h' hc hd hi hi2 h0 h2 m0 m1
  -- `||h|| ≤ ||h'|| / yR`
  have hyR : 0 < yR := by linarith [pi_lt_yR, Real.pi_pos]
  have hhh : Real.sqrt (∫ x in (0 : ℝ)..2, h x ^ 2) ≤
      Real.sqrt (∫ x in (0 : ℝ)..2, h' x ^ 2) / yR := by
    have hle : ∫ x in (0 : ℝ)..2, h x ^ 2 ≤ (∫ x in (0 : ℝ)..2, h' x ^ 2) / yR ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [hR]
    calc Real.sqrt (∫ x in (0 : ℝ)..2, h x ^ 2)
        ≤ Real.sqrt ((∫ x in (0 : ℝ)..2, h' x ^ 2) / yR ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (∫ x in (0 : ℝ)..2, h' x ^ 2) / yR := by
        rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hyR.le]
  -- `||h'|| ≤ √2 T + |α| ||ψ0'|| + |β| ||ψ1'||`
  have hf'n : Real.sqrt (∫ x in (0 : ℝ)..2, f' x ^ 2) ≤ Real.sqrt 2 * T := by
    have hle : ∫ x in (0 : ℝ)..2, f' x ^ 2 ≤ ∫ x in (0 : ℝ)..2, T ^ 2 :=
      integral_mono_on (by norm_num) hf'2 intervalIntegrable_const fun x _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hfb x) 2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    calc Real.sqrt (∫ x in (0 : ℝ)..2, f' x ^ 2) ≤ Real.sqrt (2 * T ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt 2 * T := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hT]
  have hh'n : Real.sqrt (∫ x in (0 : ℝ)..2, h' x ^ 2) ≤
      Real.sqrt 2 * T + |α| * Real.sqrt (8 / 3) + |β| * Real.sqrt (8 / 5) := by
    have hmk := sqrt_integral_add_sq_le 0 2 (by norm_num) f' (fun x => -α * dpsi0 x + -β * dpsi1 x)
      hf'2 (((continuous_const.mul continuous_dpsi0).add
        (continuous_const.mul continuous_dpsi1)).pow 2 |>.intervalIntegrable _ _)
      (hf'i.mul_continuousOn ((continuous_const.mul continuous_dpsi0).add
        (continuous_const.mul continuous_dpsi1)).continuousOn)
    have e : ∫ x in (0 : ℝ)..2, (f' x + (-α * dpsi0 x + -β * dpsi1 x)) ^ 2 =
        ∫ x in (0 : ℝ)..2, h' x ^ 2 :=
      integral_congr fun x _ => by simp only [hh', hp']; ring
    rw [e] at hmk
    have h2 := sqrt_integral_two_le (-α) (-β) dpsi0 dpsi1 continuous_dpsi0 continuous_dpsi1
    rw [integral_dpsi0_sq, integral_dpsi1_sq, abs_neg, abs_neg] at h2
    linarith
  -- `||f|| ≤ ||h|| + |α| ||ψ0|| + |β| ||ψ1||`
  have hfn : Real.sqrt (∫ x in (0 : ℝ)..2, f x ^ 2) ≤
      Real.sqrt (∫ x in (0 : ℝ)..2, h x ^ 2) + |α| * Real.sqrt (16 / 15) +
        |β| * Real.sqrt (16 / 105) := by
    have hmk := sqrt_integral_add_sq_le 0 2 (by norm_num) h p
      ((hcont.pow 2).intervalIntegrable _ _)
      ((hpc.pow 2).intervalIntegrable _ _)
      ((hcont.mul hpc).intervalIntegrable _ _)
    have e : ∫ x in (0 : ℝ)..2, (h x + p x) ^ 2 = ∫ x in (0 : ℝ)..2, f x ^ 2 :=
      integral_congr fun x _ => by simp only [hh]; ring
    rw [e] at hmk
    have h2 := sqrt_integral_two_le α β psi0 psi1 continuous_psi0 continuous_psi1
    rw [integral_psi0_sq, integral_psi1_sq] at h2
    have e2 : ∫ x in (0 : ℝ)..2, p x ^ 2 = ∫ x in (0 : ℝ)..2, (α * psi0 x + β * psi1 x) ^ 2 := rfl
    rw [e2] at hmk
    linarith
  have hdiv : Real.sqrt (∫ x in (0 : ℝ)..2, h' x ^ 2) / yR ≤
      (Real.sqrt 2 * T + |α| * Real.sqrt (8 / 3) + |β| * Real.sqrt (8 / 5)) / yR :=
    div_le_div_of_nonneg_right hh'n hyR.le
  linarith

end PositiveSplitting.Stages
