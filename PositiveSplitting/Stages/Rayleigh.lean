/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Picone
public import PositiveSplitting.Stages.TanBound

@[expose] public section

/-!
# The constrained Rayleigh bound (L2(e))

Lemma 6.4 of the paper.

`rayleigh_gen`: for `h` continuous on `[0, 2]` with a right derivative `h'` on `(0, 2)` (`h'`, `h'^2`
integrable), `h(0) = h(2) = 0` and `∫ h = ∫ ρ h = 0`, `y^2 ∫ h^2 ≤ ∫ h'^2`, for a parameter `y` with
`0 < y < 3π/2`, `cos y < 0`, `sin y < 0`, `cos(y/3) - cos y > 0`, `sin(y/3) - sin(y)/3 > 0` and
`sin y - y cos y > 0` (all true at `yR = 4.493392`).

Proof: `P = t0 φ0 + t1 φ1` (`rayP`) with `φ0 = cos(y(ρ - 1)) - cos y`, `φ1 = sin(y(ρ - 1)) - (ρ - 1) sin y`
solves `P'' + y^2 P = -(y^2 cos y t0 + y^2 sin y t1 (ρ - 1))`; the coefficients `t0`, `t1` make
`g = h + P` vanish at `2/3` and `4/3`, so Picone on three intervals gives `Q(g) ≥ 0`
(`Q(u) = ∫ u'^2 - y^2 ∫ u^2`); one integration by parts gives `Q(h, P) = 0` and
`Q(P) = y^2 (t0^2 cos y ∫ φ0 + t1^2 sin y ∫ (ρ - 1) φ1) ≤ 0`.
-/

namespace PositiveSplitting.Stages

open Real Set MeasureTheory intervalIntegral

/-- The multiplier combination `t0 φ0 + t1 φ1`. -/
noncomputable def rayP (y t0 t1 x : ℝ) : ℝ :=
  t0 * (Real.cos (y * (x - 1)) - Real.cos y) + t1 * (Real.sin (y * (x - 1)) - (x - 1) * Real.sin y)

/-- Its derivative. -/
noncomputable def rayP' (y t0 t1 x : ℝ) : ℝ :=
  t0 * (-y * Real.sin (y * (x - 1))) + t1 * (y * Real.cos (y * (x - 1)) - Real.sin y)

/-- Its second derivative. -/
noncomputable def rayP'' (y t0 t1 x : ℝ) : ℝ :=
  t0 * (-y ^ 2 * Real.cos (y * (x - 1))) + t1 * (-y ^ 2 * Real.sin (y * (x - 1)))

theorem hasDerivAt_rayP (y t0 t1 x : ℝ) : HasDerivAt (rayP y t0 t1) (rayP' y t0 t1 x) x := by
  have hin : HasDerivAt (fun x => y * (x - 1)) y x := by
    simpa using ((hasDerivAt_id' x).sub_const 1).const_mul y
  have h := (((hin.cos).sub_const (Real.cos y)).const_mul t0).add
    (((hin.sin).sub (((hasDerivAt_id' x).sub_const 1).mul_const (Real.sin y))).const_mul t1)
  convert h using 1
  all_goals first | rfl | (simp only [rayP']; ring)

theorem hasDerivAt_rayP' (y t0 t1 x : ℝ) : HasDerivAt (rayP' y t0 t1) (rayP'' y t0 t1 x) x := by
  have hin : HasDerivAt (fun x => y * (x - 1)) y x := by
    simpa using ((hasDerivAt_id' x).sub_const 1).const_mul y
  have h := ((hin.sin.const_mul (-y)).const_mul t0).add
    (((hin.cos.const_mul y).sub_const (Real.sin y)).const_mul t1)
  convert h using 1
  all_goals first | rfl | (simp only [rayP'']; ring)

theorem continuous_rayP (y t0 t1 : ℝ) : Continuous (rayP y t0 t1) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_rayP y t0 t1 x).continuousAt

theorem continuous_rayP' (y t0 t1 : ℝ) : Continuous (rayP' y t0 t1) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_rayP' y t0 t1 x).continuousAt

theorem continuous_rayP'' (y t0 t1 : ℝ) : Continuous (rayP'' y t0 t1) := by
  unfold rayP''
  fun_prop

theorem rayP_zero (y t0 t1 : ℝ) : rayP y t0 t1 0 = 0 := by
  simp only [rayP]
  rw [show y * ((0 : ℝ) - 1) = -y by ring, Real.cos_neg, Real.sin_neg]
  ring

theorem rayP_two (y t0 t1 : ℝ) : rayP y t0 t1 2 = 0 := by
  simp only [rayP]
  rw [show y * ((2 : ℝ) - 1) = y by ring]
  ring

theorem rayP_two_thirds (y t0 t1 : ℝ) :
    rayP y t0 t1 (2 / 3) = t0 * (Real.cos (y / 3) - Real.cos y) -
      t1 * (Real.sin (y / 3) - Real.sin y / 3) := by
  simp only [rayP]
  rw [show y * ((2 : ℝ) / 3 - 1) = -(y / 3) by ring, Real.cos_neg, Real.sin_neg]
  ring

theorem rayP_four_thirds (y t0 t1 : ℝ) :
    rayP y t0 t1 (4 / 3) = t0 * (Real.cos (y / 3) - Real.cos y) +
      t1 * (Real.sin (y / 3) - Real.sin y / 3) := by
  simp only [rayP]
  rw [show y * ((4 : ℝ) / 3 - 1) = y / 3 by ring]
  ring

theorem rayP_ode (y t0 t1 x : ℝ) :
    rayP'' y t0 t1 x + y ^ 2 * rayP y t0 t1 x =
      -(y ^ 2 * Real.cos y * t0 + y ^ 2 * Real.sin y * t1 * (x - 1)) := by
  simp only [rayP, rayP'']
  ring

/-- `∫ u P'' + y^2 ∫ u P` for a continuous `u`, from the equation of `P`. -/
theorem integral_mul_rayP_ode (y t0 t1 : ℝ) (u : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 2)) :
    (∫ x in (0 : ℝ)..2, u x * rayP'' y t0 t1 x) + y ^ 2 * ∫ x in (0 : ℝ)..2, u x * rayP y t0 t1 x =
      -(y ^ 2 * Real.cos y * t0 * (∫ x in (0 : ℝ)..2, u x) +
        y ^ 2 * Real.sin y * t1 * ∫ x in (0 : ℝ)..2, (x - 1) * u x) := by
  have huI : uIcc (0 : ℝ) 2 = Icc 0 2 := uIcc_of_le (by norm_num)
  have i1 : IntervalIntegrable (fun x => u x * rayP'' y t0 t1 x) volume 0 2 :=
    ContinuousOn.intervalIntegrable (by rw [huI]; exact hu.mul (continuous_rayP'' y t0 t1).continuousOn)
  have i2 : IntervalIntegrable (fun x => u x * rayP y t0 t1 x) volume 0 2 :=
    ContinuousOn.intervalIntegrable (by rw [huI]; exact hu.mul (continuous_rayP y t0 t1).continuousOn)
  have i3 : IntervalIntegrable u volume 0 2 := ContinuousOn.intervalIntegrable (by rw [huI]; exact hu)
  have i4 : IntervalIntegrable (fun x => (x - 1) * u x) volume 0 2 :=
    ContinuousOn.intervalIntegrable (by rw [huI]; exact (continuousOn_id.sub continuousOn_const).mul hu)
  rw [← intervalIntegral.integral_const_mul, ← integral_add i1 (i2.const_mul _), ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← integral_add (i3.const_mul _) (i4.const_mul _), ← intervalIntegral.integral_neg]
  refine integral_congr fun x _ => ?_
  have e := rayP_ode y t0 t1 x
  linear_combination u x * e

/-- The constrained Rayleigh bound on `[0, 2]`, for every `y` with the sign facts listed. -/
theorem rayleigh_gen (y : ℝ) (hy0 : 0 < y) (hy3 : y < 3 * π / 2) (hcy : Real.cos y < 0)
    (hsy : Real.sin y < 0) (hA : 0 < Real.cos (y / 3) - Real.cos y)
    (hB : 0 < Real.sin (y / 3) - Real.sin y / 3) (hS : 0 < Real.sin y - y * Real.cos y)
    (h h' : ℝ → ℝ) (hc : ContinuousOn h (Icc 0 2))
    (hd : ∀ x ∈ Ioo (0 : ℝ) 2, HasDerivWithinAt h (h' x) (Ioi x) x)
    (hi : IntervalIntegrable h' volume 0 2)
    (hi2 : IntervalIntegrable (fun x => h' x ^ 2) volume 0 2)
    (h0 : h 0 = 0) (h2 : h 2 = 0) (m0 : ∫ x in (0 : ℝ)..2, h x = 0)
    (m1 : ∫ x in (0 : ℝ)..2, x * h x = 0) :
    y ^ 2 * ∫ x in (0 : ℝ)..2, h x ^ 2 ≤ ∫ x in (0 : ℝ)..2, h' x ^ 2 := by
  have huI : uIcc (0 : ℝ) 2 = Icc 0 2 := uIcc_of_le (by norm_num)
  set A := Real.cos (y / 3) - Real.cos y with hA_def
  set B := Real.sin (y / 3) - Real.sin y / 3 with hB_def
  set t0 := -(h (2 / 3) + h (4 / 3)) / (2 * A) with ht0
  set t1 := (h (2 / 3) - h (4 / 3)) / (2 * B) with ht1
  set P := rayP y t0 t1 with hP_def
  set P' := rayP' y t0 t1 with hP'_def
  set P'' := rayP'' y t0 t1 with hP''_def
  have hPc : Continuous P := continuous_rayP y t0 t1
  have hP'c : Continuous P' := continuous_rayP' y t0 t1
  -- g = h + P vanishes at 0, 2/3, 4/3, 2
  set g : ℝ → ℝ := fun x => h x + P x with hg_def
  set g' : ℝ → ℝ := fun x => h' x + P' x with hg'_def
  have hgc : ContinuousOn g (Icc 0 2) := hc.add hPc.continuousOn
  have hgd : ∀ x ∈ Ioo (0 : ℝ) 2, HasDerivWithinAt g (g' x) (Ioi x) x :=
    fun x hx => (hd x hx).add (hasDerivAt_rayP y t0 t1 x).hasDerivWithinAt
  have hg'i : IntervalIntegrable g' volume 0 2 :=
    hi.add (hP'c.intervalIntegrable 0 2)
  have hg'2 : IntervalIntegrable (fun x => g' x ^ 2) volume 0 2 := by
    have e1 : IntervalIntegrable (fun x => h' x * P' x) volume 0 2 :=
      hi.mul_continuousOn hP'c.continuousOn
    have e2 : IntervalIntegrable (fun x => P' x ^ 2) volume 0 2 :=
      (hP'c.pow 2).intervalIntegrable 0 2
    refine ((hi2.add (e1.const_mul 2)).add e2).congr ?_
    intro x _
    simp only [hg'_def]
    ring
  have hg0 : g 0 = 0 := by simp only [hg_def, h0, hP_def, rayP_zero, add_zero]
  have hg2 : g 2 = 0 := by simp only [hg_def, h2, hP_def, rayP_two, add_zero]
  have hA0 : A ≠ 0 := hA.ne'
  have hB0 : B ≠ 0 := hB.ne'
  have hg23 : g (2 / 3) = 0 := by
    simp only [hg_def, hP_def, rayP_two_thirds, ← hA_def, ← hB_def, ht0, ht1]
    field_simp
    ring
  have hg43 : g (4 / 3) = 0 := by
    simp only [hg_def, hP_def, rayP_four_thirds, ← hA_def, ← hB_def, ht0, ht1]
    field_simp
    ring
  -- Picone on the three intervals
  have piece : ∀ a b : ℝ, 0 ≤ a → b ≤ 2 → b - a = 2 / 3 → g a = 0 → g b = 0 →
      y ^ 2 * ∫ x in a..b, g x ^ 2 ≤ ∫ x in a..b, g' x ^ 2 := by
    intro a b ha hb hL hga hgb
    have hab : a < b := by linarith
    have hsub : uIcc a b ⊆ uIcc 0 2 := by
      rw [uIcc_of_le hab.le, huI]; exact Icc_subset_Icc ha hb
    refine picone_interval a b y g g' hab hy0 (by rw [hL]; linarith) ?_ ?_
      (hg'i.mono_set hsub) (hg'2.mono_set hsub) hga hgb
    · exact hgc.mono (Icc_subset_Icc ha hb)
    · intro x hx
      exact hgd x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have p1 := piece 0 (2 / 3) le_rfl (by norm_num) (by norm_num) hg0 hg23
  have p2 := piece (2 / 3) (4 / 3) (by norm_num) (by norm_num) (by norm_num) hg23 hg43
  have p3 := piece (4 / 3) 2 (by norm_num) le_rfl (by norm_num) hg43 hg2
  have hgsq : IntervalIntegrable (fun x => g x ^ 2) volume 0 2 :=
    ContinuousOn.intervalIntegrable (by rw [huI]; exact hgc.pow 2)
  have sub3 : ∀ (f : ℝ → ℝ), IntervalIntegrable f volume 0 2 →
      (∫ x in (0 : ℝ)..2, f x) = (∫ x in (0 : ℝ)..(2 / 3), f x) +
        (∫ x in (2 / 3 : ℝ)..(4 / 3), f x) + ∫ x in (4 / 3 : ℝ)..2, f x := by
    intro f hf
    have s1 : uIcc (0 : ℝ) (2 / 3) ⊆ uIcc 0 2 := by
      rw [uIcc_of_le (by norm_num), huI]; exact Icc_subset_Icc le_rfl (by norm_num)
    have s2 : uIcc (2 / 3 : ℝ) (4 / 3) ⊆ uIcc 0 2 := by
      rw [uIcc_of_le (by norm_num), huI]; exact Icc_subset_Icc (by norm_num) (by norm_num)
    have s3 : uIcc (4 / 3 : ℝ) 2 ⊆ uIcc 0 2 := by
      rw [uIcc_of_le (by norm_num), huI]; exact Icc_subset_Icc (by norm_num) le_rfl
    rw [integral_add_adjacent_intervals (hf.mono_set s1) (hf.mono_set s2),
      integral_add_adjacent_intervals ((hf.mono_set s1).trans (hf.mono_set s2)) (hf.mono_set s3)]
  have hQg : y ^ 2 * ∫ x in (0 : ℝ)..2, g x ^ 2 ≤ ∫ x in (0 : ℝ)..2, g' x ^ 2 := by
    rw [sub3 _ hgsq, sub3 _ hg'2]
    linarith [p1, p2, p3]
  -- expansions of ∫ g^2 and ∫ g'^2
  have ihh : IntervalIntegrable (fun x => h x ^ 2) volume 0 2 :=
    ContinuousOn.intervalIntegrable (by rw [huI]; exact hc.pow 2)
  have ihP : IntervalIntegrable (fun x => h x * P x) volume 0 2 :=
    ContinuousOn.intervalIntegrable (by rw [huI]; exact hc.mul hPc.continuousOn)
  have iPP : IntervalIntegrable (fun x => P x ^ 2) volume 0 2 := (hPc.pow 2).intervalIntegrable 0 2
  have ih'P' : IntervalIntegrable (fun x => h' x * P' x) volume 0 2 :=
    hi.mul_continuousOn hP'c.continuousOn
  have iP'P' : IntervalIntegrable (fun x => P' x ^ 2) volume 0 2 :=
    (hP'c.pow 2).intervalIntegrable 0 2
  have eg : ∫ x in (0 : ℝ)..2, g x ^ 2 = (∫ x in (0 : ℝ)..2, h x ^ 2) +
      2 * (∫ x in (0 : ℝ)..2, h x * P x) + ∫ x in (0 : ℝ)..2, P x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← integral_add ihh (ihP.const_mul 2), ← integral_add (ihh.add
      (ihP.const_mul 2)) iPP]
    refine integral_congr fun x _ => ?_
    simp only [hg_def]
    ring
  have eg' : ∫ x in (0 : ℝ)..2, g' x ^ 2 = (∫ x in (0 : ℝ)..2, h' x ^ 2) +
      2 * (∫ x in (0 : ℝ)..2, h' x * P' x) + ∫ x in (0 : ℝ)..2, P' x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← integral_add hi2 (ih'P'.const_mul 2), ← integral_add (hi2.add
      (ih'P'.const_mul 2)) iP'P']
    refine integral_congr fun x _ => ?_
    simp only [hg'_def]
    ring
  -- the cross term vanishes
  have ibp1 : ∫ x in (0 : ℝ)..2, h' x * P' x = -∫ x in (0 : ℝ)..2, h x * P'' x :=
    ibp_right 0 2 (by norm_num) h h' P' P'' hc hd hi (hasDerivAt_rayP' y t0 t1)
      (continuous_rayP'' y t0 t1) h0 h2
  have mx : ∫ x in (0 : ℝ)..2, (x - 1) * h x = 0 := by
    have ixh : IntervalIntegrable (fun x => x * h x) volume 0 2 :=
      ContinuousOn.intervalIntegrable (by rw [huI]; exact continuousOn_id.mul hc)
    have ih : IntervalIntegrable h volume 0 2 := ContinuousOn.intervalIntegrable (by rw [huI]; exact hc)
    have : ∫ x in (0 : ℝ)..2, (x - 1) * h x = (∫ x in (0 : ℝ)..2, x * h x) - ∫ x in (0 : ℝ)..2, h x := by
      rw [← integral_sub ixh ih]
      exact integral_congr fun x _ => by ring
    rw [this, m0, m1, sub_zero]
  have cross := integral_mul_rayP_ode y t0 t1 h hc
  rw [m0, mx] at cross
  -- the P part is nonpositive
  have ibp2 : ∫ x in (0 : ℝ)..2, P' x * P' x = -∫ x in (0 : ℝ)..2, P x * P'' x :=
    ibp_right 0 2 (by norm_num) P P' P' P'' hPc.continuousOn
      (fun x _ => (hasDerivAt_rayP y t0 t1 x).hasDerivWithinAt) (hP'c.intervalIntegrable 0 2)
      (hasDerivAt_rayP' y t0 t1) (continuous_rayP'' y t0 t1) (rayP_zero y t0 t1) (rayP_two y t0 t1)
  have selfP := integral_mul_rayP_ode y t0 t1 P hPc.continuousOn
  have hy0' : y ≠ 0 := hy0.ne'
  have IP : ∫ x in (0 : ℝ)..2, P x = t0 * (2 * Real.sin y / y - 2 * Real.cos y) := by
    have j0 : IntervalIntegrable (fun x => Real.cos (y * (x - 1)) - Real.cos y) volume 0 2 :=
      Continuous.intervalIntegrable (by fun_prop) 0 2
    have j1 : IntervalIntegrable (fun x => Real.sin (y * (x - 1)) - (x - 1) * Real.sin y) volume 0 2 :=
      Continuous.intervalIntegrable (by fun_prop) 0 2
    simp only [hP_def, rayP]
    rw [integral_add (j0.const_mul t0) (j1.const_mul t1), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_phi0 y hy0', integral_phi1 y hy0', mul_zero, add_zero]
  have IxP : ∫ x in (0 : ℝ)..2, (x - 1) * P x =
      t1 * (2 * (Real.sin y - y * Real.cos y) / y ^ 2 - 2 / 3 * Real.sin y) := by
    have j0 : IntervalIntegrable (fun x => (x - 1) * (Real.cos (y * (x - 1)) - Real.cos y))
        volume 0 2 := Continuous.intervalIntegrable (by fun_prop) 0 2
    have j1 : IntervalIntegrable
        (fun x => (x - 1) * (Real.sin (y * (x - 1)) - (x - 1) * Real.sin y)) volume 0 2 :=
      Continuous.intervalIntegrable (by fun_prop) 0 2
    have : ∫ x in (0 : ℝ)..2, (x - 1) * P x = t0 * (∫ x in (0 : ℝ)..2,
        (x - 1) * (Real.cos (y * (x - 1)) - Real.cos y)) + t1 * ∫ x in (0 : ℝ)..2,
        (x - 1) * (Real.sin (y * (x - 1)) - (x - 1) * Real.sin y) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← integral_add (j0.const_mul t0)
        (j1.const_mul t1)]
      refine integral_congr fun x _ => ?_
      simp only [hP_def, rayP]
      ring
    rw [this, integral_x_phi0 y hy0', integral_x_phi1 y hy0', mul_zero, zero_add]
  rw [IP, IxP] at selfP
  -- Q(P) ≤ 0
  have hQP : (∫ x in (0 : ℝ)..2, P' x ^ 2) - y ^ 2 * ∫ x in (0 : ℝ)..2, P x ^ 2 ≤ 0 := by
    have e1 : ∫ x in (0 : ℝ)..2, P' x ^ 2 = ∫ x in (0 : ℝ)..2, P' x * P' x :=
      integral_congr fun x _ => by ring
    have e2 : ∫ x in (0 : ℝ)..2, P x ^ 2 = ∫ x in (0 : ℝ)..2, P x * P x :=
      integral_congr fun x _ => by ring
    rw [e1, e2, ibp2]
    have hI0 : 0 ≤ 2 * Real.sin y / y - 2 * Real.cos y := by
      have : 2 * Real.sin y / y - 2 * Real.cos y = 2 * (Real.sin y - y * Real.cos y) / y := by
        field_simp
      rw [this]; positivity
    have hJ1 : 0 ≤ 2 * (Real.sin y - y * Real.cos y) / y ^ 2 - 2 / 3 * Real.sin y := by
      have : 0 ≤ 2 * (Real.sin y - y * Real.cos y) / y ^ 2 := by positivity
      linarith
    have k1 : y ^ 2 * Real.cos y * t0 * (t0 * (2 * Real.sin y / y - 2 * Real.cos y)) ≤ 0 := by
      have : y ^ 2 * Real.cos y * t0 * (t0 * (2 * Real.sin y / y - 2 * Real.cos y)) =
          (y ^ 2 * t0 ^ 2 * (2 * Real.sin y / y - 2 * Real.cos y)) * Real.cos y := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hcy.le
    have k2 : y ^ 2 * Real.sin y * t1 *
        (t1 * (2 * (Real.sin y - y * Real.cos y) / y ^ 2 - 2 / 3 * Real.sin y)) ≤ 0 := by
      have : y ^ 2 * Real.sin y * t1 *
          (t1 * (2 * (Real.sin y - y * Real.cos y) / y ^ 2 - 2 / 3 * Real.sin y)) =
          (y ^ 2 * t1 ^ 2 * (2 * (Real.sin y - y * Real.cos y) / y ^ 2 - 2 / 3 * Real.sin y)) *
            Real.sin y := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsy.le
    linarith
  -- combine: Q(h) = Q(g) - 2 Q(h, P) - Q(P) with Q(h, P) = 0
  have hcross : (∫ x in (0 : ℝ)..2, h' x * P' x) - y ^ 2 * ∫ x in (0 : ℝ)..2, h x * P x = 0 := by
    rw [ibp1]; linarith
  rw [eg, eg'] at hQg
  linarith [hQg, hcross, hQP]

/-- The constrained Rayleigh bound at `yR = 4.493392` (`yR < y1`, `tan y1 = y1`): for `h` on
`[0, 2]` with `h(0) = h(2) = 0`, `∫ h = ∫ ρ h = 0`, `yR^2 ∫ h^2 ≤ ∫ h'^2`. -/
theorem rayleigh (h h' : ℝ → ℝ) (hc : ContinuousOn h (Icc 0 2))
    (hd : ∀ x ∈ Ioo (0 : ℝ) 2, HasDerivWithinAt h (h' x) (Ioi x) x)
    (hi : IntervalIntegrable h' volume 0 2)
    (hi2 : IntervalIntegrable (fun x => h' x ^ 2) volume 0 2)
    (h0 : h 0 = 0) (h2 : h 2 = 0) (m0 : ∫ x in (0 : ℝ)..2, h x = 0)
    (m1 : ∫ x in (0 : ℝ)..2, x * h x = 0) :
    yR ^ 2 * ∫ x in (0 : ℝ)..2, h x ^ 2 ≤ ∫ x in (0 : ℝ)..2, h' x ^ 2 :=
  rayleigh_gen yR (by linarith [pi_lt_yR, Real.pi_pos]) yR_lt cos_yR_neg sin_yR_neg A_pos B_pos
    S_pos h h' hc hd hi hi2 h0 h2 m0 m1

end PositiveSplitting.Stages
