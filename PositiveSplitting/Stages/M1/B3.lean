/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.Calculus.LagrangeMultipliers
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PositiveSplitting.Stages.M1.Defs

@[expose] public section

/-!
# Lemma 6.6, part (c) of the proof

For switches `s 0 < ... < s (m-1)` in `(0, 1)`, `m ≥ 3` (indices from 0),
the profile `prof s t = t - 2 Σ_i (-1)^i (t - s_i)^+` (slope `+1` first), the energy
`Jf s = ∫_0^1 prof s ^ 2` and the three constraints in closed form (`Fc`: `g(1)`, `∫ g`, `∫ t g`):
at a local maximum of `Jf` on a level set of `Fc`, `∫_{s_k}^1 g = q(s_k)` for one quadratic `q`
(`b3`), that is `G(s_k) = G(1) - q(s_k)`, `G = ∫_0^t g`.

`Jf` is strictly differentiable (`hasStrictFDerivAt_Jf`) with `∂_k Jf = 4 (-1)^k ∫_{s_k}^1 g`:
differentiation under the integral sign at every point (the integrand is differentiable in `s`
off the finitely many `t = s_i`), then continuity of the derivative. Mathlib's multiplier theorem
`IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt` allows a zero multiplier on `Jf`; it is
excluded because a nonzero quadratic does not vanish at three points.
-/

namespace PositiveSplitting.M1

open MeasureTheory Filter Topology Set

variable {m : ℕ}

/-- `1` right of `x`, `0` elsewhere. -/
noncomputable def ind (x t : ℝ) : ℝ := (Ioi x).indicator 1 t


/-- The derivative of `s ↦ prof s t ^ 2` off the switches. -/
noncomputable def L (s : Fin m → ℝ) (t : ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin m, (4 * (-1 : ℝ) ^ (i : ℕ) * (prof s t * ind (s i) t)) • ContinuousLinearMap.proj i

/-- The derivative of `Jf`. -/
noncomputable def DJ (s : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin m, (4 * (-1 : ℝ) ^ (i : ℕ) * ∫ t in s i..1, prof s t) • ContinuousLinearMap.proj i

theorem continuous_prof_uncurry : Continuous (fun p : (Fin m → ℝ) × ℝ => prof p.1 p.2) := by
  unfold prof; fun_prop

theorem continuous_prof (s : Fin m → ℝ) : Continuous (prof s) :=
  continuous_prof_uncurry.comp (Continuous.prodMk_right s)

theorem hasFDerivAt_relu (t : ℝ) (s₀ : Fin m → ℝ) (i : Fin m) (h : s₀ i ≠ t) :
    HasFDerivAt (fun s : Fin m → ℝ => max (t - s i) 0)
      (-(ind (s₀ i) t) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) s₀ := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hev : (fun s : Fin m → ℝ => max (t - s i) 0) =ᶠ[𝓝 s₀] fun s => t - s i := by
      filter_upwards [(isOpen_lt (continuous_apply i) continuous_const).mem_nhds hlt] with s hs
      have hs' : s i < t := hs
      exact max_eq_left (by linarith)
    have hind : ind (s₀ i) t = 1 := by simp [ind, hlt]
    rw [hind]
    refine (((hasFDerivAt_const t s₀).sub (hasFDerivAt_apply i s₀)).congr_of_eventuallyEq
      hev).congr_fderiv ?_
    ext v; simp
  · have hev : (fun s : Fin m → ℝ => max (t - s i) 0) =ᶠ[𝓝 s₀] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_apply i)).mem_nhds hgt] with s hs
      have hs' : t < s i := hs
      exact max_eq_right (by linarith)
    have hind : ind (s₀ i) t = 0 := by simp [ind, not_lt.2 hgt.le]
    rw [hind]
    exact ((hasFDerivAt_const (0 : ℝ) s₀).congr_of_eventuallyEq hev).congr_fderiv (by simp)

theorem hasFDerivAt_sq (t : ℝ) (s₀ : Fin m → ℝ) (h : ∀ i, s₀ i ≠ t) :
    HasFDerivAt (fun s => prof s t * prof s t) (L s₀ t) s₀ := by
  have hp := (((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasFDerivAt_relu t s₀ i (h i)).const_mul ((-1 : ℝ) ^ (i : ℕ))).const_mul 2).const_sub t)
  have hp' : HasFDerivAt (fun s => prof s t) _ s₀ := hp
  refine (hp'.fun_mul hp').congr_fderiv ?_
  ext v
  simp only [L, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `|prof s t| ≤ 1 + 2 m (1 + ‖s‖)` on `[0, 1]` and `prof · t` is `2m`-Lipschitz. -/
theorem abs_prof_le (s : Fin m → ℝ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    |prof s t| ≤ 1 + 2 * m * (1 + ‖s‖) := by
  have hi : ∀ i : Fin m, |(-1 : ℝ) ^ (i : ℕ) * max (t - s i) 0| ≤ 1 + ‖s‖ := by
    intro i
    have h1 : |s i| ≤ ‖s‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm s i
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [abs_le.1 h1, ht.2]) (by positivity)
  have hs := Finset.abs_sum_le_sum_abs (fun i : Fin m => (-1 : ℝ) ^ (i : ℕ) * max (t - s i) 0)
    Finset.univ
  have hs2 : ∑ i : Fin m, |(-1 : ℝ) ^ (i : ℕ) * max (t - s i) 0| ≤ m + m * ‖s‖ := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  unfold prof
  calc |t - 2 * ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * max (t - s i) 0|
      ≤ |t| + |2 * ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * max (t - s i) 0| := abs_sub _ _
    _ ≤ 1 + 2 * (m + m * ‖s‖) := by
        rw [abs_mul, abs_two, abs_of_nonneg ht.1]; linarith [ht.2]
    _ = 1 + 2 * m * (1 + ‖s‖) := by ring

theorem abs_prof_sub_le (s s' : Fin m → ℝ) (t : ℝ) :
    |prof s t - prof s' t| ≤ 2 * m * ‖s - s'‖ := by
  have hi : ∀ i : Fin m, |(-1 : ℝ) ^ (i : ℕ) * max (t - s' i) 0 - (-1 : ℝ) ^ (i : ℕ) * max (t - s i) 0|
      ≤ ‖s - s'‖ := by
    intro i
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    calc |max (t - s' i) 0 - max (t - s i) 0| ≤ |(t - s' i) - (t - s i)| :=
          abs_max_sub_max_le_abs _ _ _
      _ = |(s - s') i| := by rw [Pi.sub_apply]; congr 1; ring
      _ ≤ ‖s - s'‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (s - s') i
  have h := Finset.abs_sum_le_sum_abs (fun i : Fin m => (-1 : ℝ) ^ (i : ℕ) * max (t - s' i) 0 -
    (-1 : ℝ) ^ (i : ℕ) * max (t - s i) 0) Finset.univ
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have he : prof s t - prof s' t = 2 * ∑ i : Fin m, ((-1 : ℝ) ^ (i : ℕ) * max (t - s' i) 0 -
      (-1 : ℝ) ^ (i : ℕ) * max (t - s i) 0) := by
    unfold prof; rw [Finset.sum_sub_distrib]; ring
  rw [he, abs_mul, abs_two]
  nlinarith

theorem prof_mul_ind (s : Fin m → ℝ) (x t : ℝ) :
    prof s t * ind x t = (Ioi x).indicator (prof s) t := by
  by_cases h : t ∈ Ioi x <;> simp [ind, h]

theorem integral_prof_ind (s : Fin m → ℝ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, prof s t * ind x t = ∫ t in x..1, prof s t := by
  have hc := continuous_prof s
  simp_rw [prof_mul_ind, ← compl_Iic, indicator_compl, Pi.sub_apply]
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 1)]
  · rw [show (Iic x) = {t | t ≤ x} from rfl, intervalIntegral.integral_indicator hx,
      intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 1)
        (hc.intervalIntegrable 0 x)]
  · have h := hc.intervalIntegrable (μ := volume) 0 1
    exact ⟨h.1.indicator measurableSet_Iic, h.2.indicator measurableSet_Iic⟩

theorem intervalIntegrable_prof_ind (s : Fin m → ℝ) (x : ℝ) :
    IntervalIntegrable (fun t => prof s t * ind x t) volume 0 1 := by
  simp_rw [prof_mul_ind]
  have h := (continuous_prof s).intervalIntegrable (μ := volume) 0 1
  exact ⟨h.1.indicator measurableSet_Ioi, h.2.indicator measurableSet_Ioi⟩

theorem hasFDerivAt_Jf (s : Fin m → ℝ) :
    HasFDerivAt Jf (∫ t in (0 : ℝ)..1, L s t) s := by
  set K : ℝ := 2 * m * (2 * (1 + 2 * m * (1 + (‖s‖ + 1)))) with hK
  have hK0 : 0 ≤ K := by positivity
  refine (intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip (μ := volume)
    (F := fun s t => prof s t * prof s t) (bound := fun _ => K) (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun s' =>
      ((continuous_prof s').mul (continuous_prof s')).aestronglyMeasurable)
    (((continuous_prof s).mul (continuous_prof s)).intervalIntegrable 0 1) ?_ ?_
    (show IntervalIntegrable (fun _ : ℝ => K) volume 0 1 from intervalIntegrable_const) ?_).2
  · -- measurability of the derivative
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    refine AEStronglyMeasurable.smul_const ?_ _
    refine (aestronglyMeasurable_const.mul ?_)
    exact ((continuous_prof s).measurable.mul
      (measurable_const.indicator measurableSet_Ioi)).aestronglyMeasurable
  · -- Lipschitz bound on the unit ball
    refine Eventually.of_forall fun t ht => LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
    have hxs : ‖x‖ ≤ ‖s‖ + 1 := by
      have := norm_le_norm_add_norm_sub' x s
      rw [Metric.mem_ball, dist_eq_norm] at hx; linarith
    have hys : ‖y‖ ≤ ‖s‖ + 1 := by
      have := norm_le_norm_add_norm_sub' y s
      rw [Metric.mem_ball, dist_eq_norm] at hy; linarith
    have h1 := abs_prof_le x t ht'
    have h2 := abs_prof_le y t ht'
    have h3 := abs_prof_sub_le x y t
    rw [Real.dist_eq, dist_eq_norm, Real.coe_nnabs, abs_of_nonneg hK0,
      show prof x t * prof x t - prof y t * prof y t
        = (prof x t - prof y t) * (prof x t + prof y t) by ring, abs_mul]
    have h4 : |prof x t + prof y t| ≤ 2 * (1 + 2 * m * (1 + (‖s‖ + 1))) := by
      have := abs_add_le (prof x t) (prof y t)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    calc |prof x t - prof y t| * |prof x t + prof y t|
        ≤ (2 * m * ‖x - y‖) * (2 * (1 + 2 * m * (1 + (‖s‖ + 1)))) :=
          mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
      _ = K * ‖x - y‖ := by rw [hK]; ring
  · -- differentiability off the switches
    filter_upwards [(Set.finite_range s).countable.ae_notMem volume] with t ht _
    exact hasFDerivAt_sq t s fun i hi => ht ⟨i, hi⟩

theorem integral_L (s : Fin m → ℝ) (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, L s t) = DJ s := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin m)), IntervalIntegrable
      (fun t => (4 * (-1 : ℝ) ^ (i : ℕ) * (prof s t * ind (s i) t)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) volume 0 1 := by
    intro i _
    have h := (intervalIntegrable_prof_ind s (s i)).const_mul (4 * (-1 : ℝ) ^ (i : ℕ))
    exact ⟨Integrable.smul_const h.1 _, Integrable.smul_const h.2 _⟩
  unfold L DJ
  rw [intervalIntegral.integral_finsetSum hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
    integral_prof_ind s (s i) (hs i)]

theorem continuous_DJ : Continuous (DJ (m := m)) := by
  have hI : ∀ i : Fin m, Continuous fun s : Fin m → ℝ => ∫ t in s i..1, prof s t := by
    intro i
    have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (a₀ := 1) (f := fun s t => prof s t) continuous_prof_uncurry (continuous_apply i)
    have e : (fun s : Fin m → ℝ => ∫ t in s i..1, prof s t) =
        fun s => -∫ t in (1 : ℝ)..s i, prof s t :=
      funext fun s => intervalIntegral.integral_symm _ _
    rw [e]
    exact h.neg
  unfold DJ
  exact continuous_finsetSum _ fun i _ =>
    (continuous_const.mul (hI i)).smul (continuous_const (y := ContinuousLinearMap.proj i))

theorem hasStrictFDerivAt_Jf (s₀ : Fin m → ℝ) (hs₀ : ∀ i, s₀ i ∈ Ioo (0 : ℝ) 1) :
    HasStrictFDerivAt Jf (DJ s₀) s₀ := by
  refine hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt ?_ continuous_DJ.continuousAt
  have ho : IsOpen (Set.pi univ fun _ : Fin m => Ioo (0 : ℝ) 1) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  filter_upwards [ho.mem_nhds fun i _ => hs₀ i] with s hs
  rw [← integral_L s fun i => Ioo_subset_Icc_self (hs i (mem_univ i))]
  exact hasFDerivAt_Jf s

/-! The constraints in closed form, strictly differentiable everywhere. -/

theorem hasStrictFDerivAt_psum (p p' : ℝ → ℝ) (hp : ∀ x, HasStrictDerivAt p (p' x) x)
    (c : ℝ) (s : Fin m → ℝ) :
    HasStrictFDerivAt (fun s : Fin m → ℝ => c * ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * p (s i))
      (∑ i : Fin m, (c * (-1 : ℝ) ^ (i : ℕ) * p' (s i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) s := by
  have hterm : ∀ i : Fin m, HasStrictFDerivAt (fun s : Fin m → ℝ => (-1 : ℝ) ^ (i : ℕ) * p (s i))
      (((-1 : ℝ) ^ (i : ℕ) * p' (s i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) s := by
    intro i
    have h1 : HasStrictFDerivAt (fun s : Fin m → ℝ => p (s i))
        (p' (s i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) s :=
      HasStrictDerivAt.comp_hasStrictFDerivAt s (hp (s i)) (hasStrictFDerivAt_apply i s)
    exact (h1.const_mul ((-1 : ℝ) ^ (i : ℕ))).congr_fderiv (by rw [smul_smul])
  have h := (HasStrictFDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i).const_mul c
  refine h.congr_fderiv ?_
  ext v
  simp [Finset.mul_sum, mul_assoc]

theorem hsd0 (x : ℝ) : HasStrictDerivAt (fun x : ℝ => 1 - x) (-1) x :=
  HasStrictDerivAt.const_sub 1 (hasStrictDerivAt_id x)

theorem hsd1 (x : ℝ) : HasStrictDerivAt (fun x : ℝ => (1 - x) ^ 2) (-(2 * (1 - x))) x :=
  HasStrictDerivAt.congr_deriv
    (HasStrictDerivAt.fun_pow (HasStrictDerivAt.const_sub 1 (hasStrictDerivAt_id x)) 2)
    (by simp only [id_eq]; push_cast; ring)

theorem hsd2 (x : ℝ) :
    HasStrictDerivAt (fun x : ℝ => (1 - x ^ 3) / 3 - x * (1 - x ^ 2) / 2) ((x ^ 2 - 1) / 2) x :=
  HasStrictDerivAt.congr_deriv
    (HasStrictDerivAt.fun_sub
      (HasStrictDerivAt.div_const (HasStrictDerivAt.const_sub 1
        (HasStrictDerivAt.fun_pow (hasStrictDerivAt_id x) 3)) 3)
      (HasStrictDerivAt.div_const (HasStrictDerivAt.fun_mul (hasStrictDerivAt_id x)
        (HasStrictDerivAt.const_sub 1 (HasStrictDerivAt.fun_pow (hasStrictDerivAt_id x) 2))) 2))
    (by simp only [id_eq]; push_cast; ring)


/-- `∂_k F_p = (-1)^k dF p (s k)`. -/
noncomputable def dF (p : Fin 3) (x : ℝ) : ℝ := ![2, 2 * (1 - x), 1 - x ^ 2] p

noncomputable def DF (p : Fin 3) (s : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin m, ((-1 : ℝ) ^ (i : ℕ) * dF p (s i)) • ContinuousLinearMap.proj i

theorem hasStrictFDerivAt_Fc (p : Fin 3) (s : Fin m → ℝ) :
    HasStrictFDerivAt (Fc p) (DF p s) s := by
  fin_cases p
  · refine ((hasStrictFDerivAt_psum _ _ hsd0 (-2) s).const_add 1).congr_fderiv
      (Finset.sum_congr rfl fun i _ => ?_)
    simp [dF] <;> ring
  · refine ((hasStrictFDerivAt_psum _ _ hsd1 (-1) s).const_add (1 / 2)).congr_fderiv
      (Finset.sum_congr rfl fun i _ => ?_)
    simp [dF] <;> ring
  · refine ((hasStrictFDerivAt_psum _ _ hsd2 (-2) s).const_add (1 / 3)).congr_fderiv
      (Finset.sum_congr rfl fun i _ => ?_)
    simp [dF] <;> ring

/-! Part (c) of the proof of Lemma 6.6. -/

theorem eval_single (c : Fin m → ℝ) (k : Fin m) :
    (∑ i : Fin m, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) (Pi.single k 1)
      = c k := by
  simp [Pi.single_apply]

theorem quad_zero (A B C x y z : ℝ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : A + B * x + C * x ^ 2 = 0) (hy : A + B * y + C * y ^ 2 = 0)
    (hz : A + B * z + C * z ^ 2 = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have h1 : B + C * (x + y) = 0 := by
    have : (x - y) * (B + C * (x + y)) = 0 := by linear_combination hx - hy
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxy)
  have h2 : B + C * (x + z) = 0 := by
    have : (x - z) * (B + C * (x + z)) = 0 := by linear_combination hx - hz
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxz)
  have hC : C = 0 := by
    have : (y - z) * C = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hyz)
  have hB : B = 0 := by rw [hC] at h1; linarith
  exact ⟨by rw [hB, hC] at hx; linarith, hB, hC⟩

/-- Part (c): at a local maximum of `Jf` on a level set of the constraints, with `m ≥ 3` increasing
switches in `(0, 1)`, `∫_{s_k}^1 g` is a quadratic function of `s_k`. -/
theorem b3 (s₀ : Fin m → ℝ) (hm : 3 ≤ m) (hmono : StrictMono s₀)
    (hs₀ : ∀ i, s₀ i ∈ Ioo (0 : ℝ) 1)
    (hmax : IsLocalMaxOn Jf {s | ∀ p, Fc p s = Fc p s₀} s₀) :
    ∃ a b c : ℝ, ∀ k, ∫ t in s₀ k..1, prof s₀ t = a + b * s₀ k + c * s₀ k ^ 2 := by
  obtain ⟨Λ, Λ₀, hne, hsum⟩ := IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt
    (Or.inr hmax) (fun p => hasStrictFDerivAt_Fc p s₀) (hasStrictFDerivAt_Jf s₀ hs₀)
  have hk : ∀ k, Λ 0 * 2 + Λ 1 * (2 * (1 - s₀ k)) + Λ 2 * (1 - s₀ k ^ 2) +
      Λ₀ * (4 * ∫ t in s₀ k..1, prof s₀ t) = 0 := by
    intro k
    have h := congrArg (fun f => f (Pi.single k 1)) hsum
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, DF, DJ, eval_single, Fin.sum_univ_three,
      ContinuousLinearMap.zero_apply] at h
    simp only [dF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h
    have hpow : (-1 : ℝ) ^ (k : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
    apply mul_left_cancel₀ hpow
    linear_combination h
  by_cases h0 : Λ₀ = 0
  · exfalso
    have hq : ∀ k, (2 * Λ 0 + 2 * Λ 1 + Λ 2) + (-2 * Λ 1) * s₀ k + (-Λ 2) * s₀ k ^ 2 = 0 := by
      intro k; linear_combination hk k - (4 * ∫ t in s₀ k..1, prof s₀ t) * h0
    have i01 : s₀ ⟨0, by omega⟩ < s₀ ⟨1, by omega⟩ := hmono (Fin.mk_lt_mk.2 (by norm_num))
    have i02 : s₀ ⟨0, by omega⟩ < s₀ ⟨2, by omega⟩ := hmono (Fin.mk_lt_mk.2 (by norm_num))
    have i12 : s₀ ⟨1, by omega⟩ < s₀ ⟨2, by omega⟩ := hmono (Fin.mk_lt_mk.2 (by norm_num))
    obtain ⟨hA, hB, hC⟩ := quad_zero _ _ _ _ _ _ i01.ne i02.ne i12.ne (hq _) (hq _) (hq _)
    apply hne
    refine Prod.ext (funext fun p => ?_) h0
    fin_cases p <;> simp <;> linarith
  · refine ⟨-(2 * Λ 0 + 2 * Λ 1 + Λ 2) / (4 * Λ₀), 2 * Λ 1 / (4 * Λ₀), Λ 2 / (4 * Λ₀),
      fun k => ?_⟩
    have h4 : (4 * Λ₀) ≠ 0 := mul_ne_zero (by norm_num) h0
    apply mul_left_cancel₀ h4
    field_simp
    linear_combination hk k

end PositiveSplitting.M1
