/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.L2Fun
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

/-!
# The bound on `||Im D||` in Theorem 6.7

For `f` continuous on `[0, 2]`, vanishing at both ends,
with a right derivative bounded by `T`, the projection `h = f - α ψ0 - β ψ1`
(`α = 3 ε0/4`, `β = 15 (ε1 - ε0)/4`, as in `Stages.l2_function_bound`) has `h(0) = h(2) = 0`,
`∫ h = ∫ ρ h = 0` and a right derivative bounded by `μ = T + 2|α| + 2|β|` on `[0, 2)`
(`|ψ0'|, |ψ1'| ≤ 2` there), so `h` is `μ`-Lipschitz on `[0, 2]` and `g(t) = h(2t)/(2μ)`,
extended from `[0, 1]` by `LipschitzOnWith.extend_real`, is admissible for Lemma 6.6. With Lemma 6.6
in the form `∫₀¹ g² ≤ M`: `∫₀² h² = 8 μ² ∫₀¹ g² ≤ 8 M μ²`, and Minkowski gives

`||f|| ≤ √(8 M) (T + 2|α| + 2|β|) + |α| ||ψ0|| + |β| ||ψ1||` (`l2m_function_bound`).
-/

namespace PositiveSplitting.M1

open Real Set MeasureTheory intervalIntegral PositiveSplitting.Stages

theorem abs_dpsi0_le (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 2) : |dpsi0 x| ≤ 2 := by
  unfold dpsi0; rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2]

theorem abs_dpsi1_le (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 2) : |dpsi1 x| ≤ 2 := by
  unfold dpsi1; rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2, sq_nonneg (x - 1)]

/-- A function with right derivative bounded by `μ` on `[0, 2)` is `μ`-Lipschitz on `[0, 2]`. -/
theorem abs_sub_le_of_deriv_right (h h' : ℝ → ℝ) (μ : ℝ) (hc : Continuous h)
    (hd : ∀ x, HasDerivWithinAt h (h' x) (Ioi x) x) (hb : ∀ x ∈ Icc (0 : ℝ) 2, |h' x| ≤ μ)
    (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 2) (hy : y ∈ Icc (0 : ℝ) 2) : |h y - h x| ≤ μ * |y - x| := by
  wlog hxy : x ≤ y generalizing x y
  · have := this y x hy hx (le_of_not_ge hxy)
    rwa [abs_sub_comm, abs_sub_comm x y] at this
  have key := norm_image_sub_le_of_norm_deriv_right_le_segment (f := h) (f' := h') (a := x) (b := 2)
    (C := μ) hc.continuousOn (fun z _ => (hd z).Ici_of_Ioi)
    (fun z hz => by rw [Real.norm_eq_abs]; exact hb z ⟨hx.1.trans hz.1, hz.2.le⟩) y ⟨hxy, hy.2⟩
  rw [Real.norm_eq_abs] at key
  rwa [abs_of_nonneg (sub_nonneg.2 hxy)]

theorem l2m_function_bound (f f' : ℝ → ℝ) (T : ℝ) (hT : 0 < T) (hfc : Continuous f)
    (hfd : ∀ x, HasDerivWithinAt f (f' x) (Ioi x) x) (hfm : Measurable f')
    (hfb : ∀ x, |f' x| ≤ T) (hf0 : f 0 = 0) (hf2 : f 2 = 0)
    (ε0 ε1 : ℝ) (hε0 : ∫ x in (0 : ℝ)..2, f x = ε0) (hε1 : ∫ x in (0 : ℝ)..2, x * f x = ε1)
    (M : ℝ) (hM : ∀ g : ℝ → ℝ, LipschitzWith 1 g → g 0 = 0 → g 1 = 0 →
      ∫ t in (0 : ℝ)..1, g t = 0 → ∫ t in (0 : ℝ)..1, t * g t = 0 →
      ∫ t in (0 : ℝ)..1, g t ^ 2 ≤ M) :
    Real.sqrt (∫ x in (0 : ℝ)..2, f x ^ 2) ≤
      Real.sqrt (8 * M) * (T + 2 * |3 / 4 * ε0| + 2 * |15 / 4 * (ε1 - ε0)|) +
        |3 / 4 * ε0| * Real.sqrt (16 / 15) + |15 / 4 * (ε1 - ε0)| * Real.sqrt (16 / 105) := by
  set α := 3 / 4 * ε0 with hα
  set β := 15 / 4 * (ε1 - ε0) with hβ
  set μ := T + 2 * |α| + 2 * |β| with hμ
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  -- the projection
  set p : ℝ → ℝ := fun x => α * psi0 x + β * psi1 x with hp
  have hpc : Continuous p := (continuous_const.mul continuous_psi0).add
    (continuous_const.mul continuous_psi1)
  set h : ℝ → ℝ := fun x => f x - p x with hh
  set h' : ℝ → ℝ := fun x => f' x - (α * dpsi0 x + β * dpsi1 x) with hh'
  have hcont : Continuous h := hfc.sub hpc
  have hd : ∀ x, HasDerivWithinAt h (h' x) (Ioi x) x := by
    intro x
    have hpd : HasDerivAt p (α * dpsi0 x + β * dpsi1 x) x :=
      ((hasDerivAt_psi0 x).const_mul α).add ((hasDerivAt_psi1 x).const_mul β)
    exact (hfd x).sub hpd.hasDerivWithinAt
  have hb : ∀ x ∈ Icc (0 : ℝ) 2, |h' x| ≤ μ := by
    intro x hx
    simp only [hh', hμ]
    calc |f' x - (α * dpsi0 x + β * dpsi1 x)| ≤ |f' x| + |α| * |dpsi0 x| + |β| * |dpsi1 x| := by
          have e1 := abs_sub (f' x) (α * dpsi0 x + β * dpsi1 x)
          have e2 := abs_add_le (α * dpsi0 x) (β * dpsi1 x)
          rw [abs_mul α, abs_mul β] at e2
          linarith
      _ ≤ T + |α| * 2 + |β| * 2 := by
          have := mul_le_mul_of_nonneg_left (abs_dpsi0_le x hx) (abs_nonneg α)
          have := mul_le_mul_of_nonneg_left (abs_dpsi1_le x hx) (abs_nonneg β)
          linarith [hfb x]
      _ = T + 2 * |α| + 2 * |β| := by ring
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
  -- the rescaled function `g(t) = h(2t)/(2μ)`, 1-Lipschitz on `[0, 1]`
  set g : ℝ → ℝ := fun t => h (2 * t) / (2 * μ) with hg
  have hgL : LipschitzOnWith 1 g (Icc (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    simp only [hg]
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * μ), div_le_iff₀ (by positivity)]
    have := abs_sub_le_of_deriv_right h h' μ hcont hd hb (2 * y) (2 * x)
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    calc |h (2 * x) - h (2 * y)| ≤ μ * |2 * x - 2 * y| := this
      _ = |x - y| * (2 * μ) := by
          rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, abs_two]; ring
  obtain ⟨G, hGL, hGeq⟩ := hgL.extend_real
  have hGg : ∀ t ∈ uIcc (0 : ℝ) 1, G t = g t := fun t ht =>
    (hGeq (by rwa [uIcc_of_le zero_le_one] at ht)).symm
  have hG0 : G 0 = 0 := by
    rw [hGg 0 (by simp)]; simp only [hg, mul_zero, h0, zero_div]
  have hG1 : G 1 = 0 := by
    rw [hGg 1 (by simp)]; simp only [hg, mul_one, h2, zero_div]
  have hcomp : ∀ φ : ℝ → ℝ, ∫ t in (0 : ℝ)..1, φ (2 * t) = (1 / 2) * ∫ x in (0 : ℝ)..2, φ x := by
    intro φ
    rw [intervalIntegral.integral_comp_mul_left φ (two_ne_zero), mul_zero, mul_one, smul_eq_mul]
    ring
  have hGm0 : ∫ t in (0 : ℝ)..1, G t = 0 := by
    rw [integral_congr hGg]
    simp only [hg]
    rw [intervalIntegral.integral_div, hcomp h, m0]; simp
  have hGm1 : ∫ t in (0 : ℝ)..1, t * G t = 0 := by
    rw [integral_congr fun t ht => by rw [hGg t ht]]
    have e : ∀ t, t * g t = (1 / (4 * μ)) * ((2 * t) * h (2 * t)) := by
      intro t; simp only [hg]; field_simp; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, hcomp (fun x => x * h x), m1]; simp
  have hGsq := hM G hGL hG0 hG1 hGm0 hGm1
  have hGsq' : ∫ t in (0 : ℝ)..1, G t ^ 2 = (1 / (8 * μ ^ 2)) * ∫ x in (0 : ℝ)..2, h x ^ 2 := by
    rw [integral_congr fun t ht => by rw [hGg t ht]]
    have e : ∀ t, g t ^ 2 = (1 / (4 * μ ^ 2)) * (h (2 * t) ^ 2) := by
      intro t; simp only [hg]; field_simp; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, hcomp (fun x => h x ^ 2)]
    field_simp
    ring
  have hM0 : 0 ≤ M := by
    have : 0 ≤ ∫ t in (0 : ℝ)..1, G t ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
    linarith
  have hh2 : ∫ x in (0 : ℝ)..2, h x ^ 2 ≤ 8 * M * μ ^ 2 := by
    rw [hGsq'] at hGsq
    have h8 : 0 < 8 * μ ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hGsq h8.le
    rw [← mul_assoc, mul_one_div_cancel h8.ne', one_mul] at this
    linarith
  have hhn : Real.sqrt (∫ x in (0 : ℝ)..2, h x ^ 2) ≤ Real.sqrt (8 * M) * μ := by
    calc Real.sqrt (∫ x in (0 : ℝ)..2, h x ^ 2) ≤ Real.sqrt (8 * M * μ ^ 2) := Real.sqrt_le_sqrt hh2
      _ = Real.sqrt (8 * M) * μ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hμ0.le]
  -- Minkowski: `||f|| ≤ ||h|| + |α| ||ψ0|| + |β| ||ψ1||`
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
  linarith

end PositiveSplitting.M1
