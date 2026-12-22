/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Seg
public import PositiveSplitting.Stages.Psi
public import PositiveSplitting.Stages.CS
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Piecewise affine functions along the staircase

Section 6 of the paper: `Im D` as a function of `ρ = Re U` on `[0, 2]`, so that the
Rayleigh bound applies to it. Segment `m` occupies `[rh x m, rh x (m + 1)]`, of length `x m > 0`.

* `ramp x m ρ = min (max (ρ - rh x m) 0) (x m)`, `pw x sl M = Σ_{m < M} sl m * ramp x m`, the
  continuous piecewise affine function with slope `sl m` on segment `m`, `0` at `ρ = 0`.
* `pwd x sl M`, the step function `sl m` on `[rh x m, rh x (m + 1))`: the right derivative of `pw`
  everywhere (`hasDerivWithinAt_pw`), bounded by `max |sl|` (`abs_pwd_le`).
* `pw_on_seg`: on segment `j`, `pw = pwv x sl j + sl j (ρ - rh x j)`, with the node value
  `pwv x sl j = Σ_{m < j} sl m x m`.
* `integral_pw_mul`: `∫_0^{rh x M} pw * g = Σ_j segI (x j) (pwv j) (sl j) (v0 j) (v1 j)` for `g`
  continuous and affine on each segment, `g = v0 j + v1 j (ρ - rh x j)`.
-/

namespace PositiveSplitting.Stages

open Finset Set MeasureTheory intervalIntegral

/-- The ramp of segment `m`. -/
noncomputable def ramp (x : ℕ → ℝ) (m : ℕ) (ρ : ℝ) : ℝ := min (max (ρ - rh x m) 0) (x m)

/-- The piecewise affine function of slopes `sl`. -/
noncomputable def pw (x sl : ℕ → ℝ) (M : ℕ) (ρ : ℝ) : ℝ := ∑ m ∈ range M, sl m * ramp x m ρ

/-- Its right derivative, the step function of the slopes. -/
noncomputable def pwd (x sl : ℕ → ℝ) (M : ℕ) (ρ : ℝ) : ℝ :=
  ∑ m ∈ range M, sl m * (if ρ ∈ Ico (rh x m) (rh x (m + 1)) then 1 else 0)

/-- The value at node `j`. -/
noncomputable def pwv (x sl : ℕ → ℝ) (j : ℕ) : ℝ := ∑ m ∈ range j, sl m * x m

theorem continuous_ramp (x : ℕ → ℝ) (m : ℕ) : Continuous (ramp x m) := by
  unfold ramp
  fun_prop

theorem continuous_pw (x sl : ℕ → ℝ) (M : ℕ) : Continuous (pw x sl M) := by
  unfold pw
  exact continuous_finset_sum _ fun m _ => continuous_const.mul (continuous_ramp x m)

theorem rh_mono (x : ℕ → ℝ) (M : ℕ) (hx : ∀ m < M, 0 < x m) {m n : ℕ} (hmn : m ≤ n)
    (hn : n ≤ M) : rh x m ≤ rh x n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    rw [rh_succ]
    have := hx n (by omega)
    linarith [ih (by omega)]

theorem hasDerivWithinAt_ramp (x : ℕ → ℝ) (m : ℕ) (hx : 0 < x m) (ρ : ℝ) :
    HasDerivWithinAt (ramp x m) (if ρ ∈ Ico (rh x m) (rh x (m + 1)) then 1 else 0) (Ioi ρ) ρ := by
  rw [rh_succ]
  by_cases h1 : ρ < rh x m
  · rw [if_neg (fun h => absurd h.1 (not_le.2 h1))]
    have heq : ramp x m =ᶠ[nhds ρ] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h1] with y hy
      simp only [ramp]
      rw [max_eq_right (by linarith [show y < rh x m from hy]), min_eq_left hx.le]
    exact ((hasDerivAt_const ρ (0 : ℝ)).congr_of_eventuallyEq heq).hasDerivWithinAt
  · push_neg at h1
    by_cases h2 : ρ < rh x m + x m
    · rw [if_pos ⟨h1, h2⟩]
      have hlin : HasDerivWithinAt (fun y => y - rh x m) 1 (Ioi ρ) ρ :=
        ((hasDerivAt_id' ρ).sub_const (rh x m)).hasDerivWithinAt
      refine hlin.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT h2] with y hy
        simp only [ramp]
        rw [max_eq_left (by linarith [hy.1]), min_eq_left (by linarith [hy.2])]
      · simp only [ramp]
        rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    · push_neg at h2
      rw [if_neg (fun h => absurd h.2 (not_lt.2 h2))]
      refine (hasDerivWithinAt_const ρ (Ioi ρ) (x m)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with y hy
        simp only [ramp]
        rw [max_eq_left (by linarith [show ρ < y from hy]),
          min_eq_right (by linarith [show ρ < y from hy])]
      · simp only [ramp]
        rw [max_eq_left (by linarith), min_eq_right (by linarith)]

theorem hasDerivWithinAt_pw (x sl : ℕ → ℝ) (M : ℕ) (hx : ∀ m < M, 0 < x m) (ρ : ℝ) :
    HasDerivWithinAt (pw x sl M) (pwd x sl M ρ) (Ioi ρ) ρ := by
  unfold pw pwd
  exact HasDerivWithinAt.fun_sum fun m hm =>
    (hasDerivWithinAt_ramp x m (hx m (mem_range.1 hm)) ρ).const_mul (sl m)

theorem pw_on_seg (x sl : ℕ → ℝ) (M : ℕ) (hx : ∀ m < M, 0 < x m) (j : ℕ) (hj : j < M) (ρ : ℝ)
    (hρ : ρ ∈ Icc (rh x j) (rh x (j + 1))) :
    pw x sl M ρ = pwv x sl j + sl j * (ρ - rh x j) := by
  have hρ2 : ρ ≤ rh x j + x j := by rw [← rh_succ]; exact hρ.2
  unfold pw pwv
  rw [← sum_range_add_sum_Ico _ (show j + 1 ≤ M by omega), sum_range_succ]
  have hlow : ∑ m ∈ range j, sl m * ramp x m ρ = ∑ m ∈ range j, sl m * x m := by
    refine sum_congr rfl fun m hm => ?_
    have hm' := mem_range.1 hm
    have hmono := rh_mono x M hx (show m + 1 ≤ j by omega) (by omega)
    rw [rh_succ] at hmono
    have hxm := hx m (by omega)
    simp only [ramp]
    rw [max_eq_left (by linarith [hρ.1]), min_eq_right (by linarith [hρ.1])]
  have hmid : ramp x j ρ = ρ - rh x j := by
    simp only [ramp]
    rw [max_eq_left (by linarith [hρ.1]), min_eq_left (by linarith)]
  have hhigh : ∑ m ∈ Ico (j + 1) M, sl m * ramp x m ρ = 0 := by
    refine sum_eq_zero fun m hm => ?_
    have hm' := mem_Ico.1 hm
    have hmono := rh_mono x M hx hm'.1 hm'.2.le
    have hxm := hx m hm'.2
    simp only [ramp]
    rw [max_eq_right (by linarith [hρ.2]), min_eq_left hxm.le, mul_zero]
  rw [hlow, hmid, hhigh, add_zero]

theorem pw_zero (x sl : ℕ → ℝ) (M : ℕ) (hx : ∀ m < M, 0 < x m) : pw x sl M 0 = 0 := by
  unfold pw
  refine sum_eq_zero fun m hm => ?_
  have h0 := rh_mono x M hx (Nat.zero_le m) (mem_range.1 hm).le
  rw [rh_zero] at h0
  simp only [ramp]
  rw [max_eq_right (by linarith), min_eq_left (hx m (mem_range.1 hm)).le, mul_zero]

theorem pw_end (x sl : ℕ → ℝ) (M : ℕ) (hx : ∀ m < M, 0 < x m) :
    pw x sl M (rh x M) = pwv x sl M := by
  unfold pw pwv
  refine sum_congr rfl fun m hm => ?_
  have hm' := mem_range.1 hm
  have hmono := rh_mono x M hx (show m + 1 ≤ M by omega) le_rfl
  rw [rh_succ] at hmono
  have hxm := hx m hm'
  simp only [ramp]
  rw [max_eq_left (by linarith), min_eq_right (by linarith)]

theorem abs_pwd_le (x sl : ℕ → ℝ) (M : ℕ) (hx : ∀ m < M, 0 < x m) (T : ℝ) (hT0 : 0 ≤ T)
    (hsl : ∀ m < M, |sl m| ≤ T) (ρ : ℝ) : |pwd x sl M ρ| ≤ T := by
  -- at most one indicator is nonzero
  by_cases hex : ∃ j < M, ρ ∈ Ico (rh x j) (rh x (j + 1))
  · obtain ⟨j, hj, hρ⟩ := hex
    have hone : pwd x sl M ρ = sl j := by
      unfold pwd
      rw [sum_eq_single j]
      · rw [if_pos hρ, mul_one]
      · intro m hm hmj
        rw [if_neg, mul_zero]
        intro hρm
        rcases lt_or_gt_of_ne hmj with h | h
        · have := rh_mono x M hx (show m + 1 ≤ j by omega) hj.le
          linarith [hρm.2, hρ.1]
        · have := rh_mono x M hx (show j + 1 ≤ m by omega) (mem_range.1 hm).le
          linarith [hρ.2, hρm.1]
      · intro hjM
        exact absurd (mem_range.2 hj) hjM
    rw [hone]
    exact hsl j hj
  · push_neg at hex
    have hzero : pwd x sl M ρ = 0 := by
      unfold pwd
      exact sum_eq_zero fun m hm => by rw [if_neg (hex m (mem_range.1 hm)), mul_zero]
    rw [hzero, abs_zero]
    exact hT0

theorem measurable_pwd (x sl : ℕ → ℝ) (M : ℕ) : Measurable (pwd x sl M) := by
  unfold pwd
  exact Finset.measurable_sum _ fun m _ =>
    measurable_const.mul (Measurable.ite measurableSet_Ico measurable_const measurable_const)

/-- `∫_a^{a+L} (u0 + u1 (ρ - a)) (v0 + v1 (ρ - a)) = segI L u0 u1 v0 v1`. -/
theorem integral_affine_mul (a L u0 u1 v0 v1 : ℝ) :
    ∫ ρ in a..(a + L), (u0 + u1 * (ρ - a)) * (v0 + v1 * (ρ - a)) = segI L u0 u1 v0 v1 := by
  have h := integral_poly6 a L (u0 * v0) (u0 * v1 + u1 * v0) (u1 * v1) 0 0 0 0
  rw [show segI L u0 u1 v0 v1 = u0 * v0 * L + (u0 * v1 + u1 * v0) * L ^ 2 / 2 +
      u1 * v1 * L ^ 3 / 3 + 0 * L ^ 4 / 4 + 0 * L ^ 5 / 5 + 0 * L ^ 6 / 6 + 0 * L ^ 7 / 7 by
    unfold segI; ring, ← h]
  exact integral_congr fun ρ _ => by ring

/-- The integral of `pw` against a continuous function affine on each segment. -/
theorem integral_pw_mul (x sl : ℕ → ℝ) (M : ℕ) (hx : ∀ m < M, 0 < x m) (g : ℝ → ℝ)
    (hg : Continuous g) (v0 v1 : ℕ → ℝ)
    (hgseg : ∀ j < M, ∀ ρ ∈ Icc (rh x j) (rh x (j + 1)), g ρ = v0 j + v1 j * (ρ - rh x j)) :
    ∫ ρ in (0 : ℝ)..(rh x M), pw x sl M ρ * g ρ =
      ∑ j ∈ range M, segI (x j) (pwv x sl j) (sl j) (v0 j) (v1 j) := by
  have hc : Continuous fun ρ => pw x sl M ρ * g ρ := (continuous_pw x sl M).mul hg
  rw [← rh_zero x, ← sum_integral_adjacent_intervals fun j _ => hc.intervalIntegrable _ _]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  have hle : rh x j ≤ rh x (j + 1) := rh_mono x M hx (Nat.le_succ j) hj'
  rw [show rh x (j + 1) = rh x j + x j from rh_succ x j, ← integral_affine_mul]
  refine integral_congr fun ρ hρ => ?_
  rw [Set.uIcc_of_le (by rw [← rh_succ]; exact hle), ← rh_succ] at hρ
  beta_reduce
  rw [pw_on_seg x sl M hx j hj' ρ hρ, hgseg j hj' ρ hρ]

end PositiveSplitting.Stages
