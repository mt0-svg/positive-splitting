/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.M1.B3
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Lemma 6.6: the constraints and the profile in closed form

For switches in `[0, 1]`: `prof s 1 = F0 s`, `∫₀¹ prof s = F1 s`, `∫₀¹ t prof s t = F2 s`
(`∫₀¹ max (t - x) 0 = (1 - x)²/2` and `∫₀¹ t max (t - x) 0 = (1 - x³)/3 - x (1 - x²)/2`), so the
integral constraints `Feas` are the closed-form constraints `Fc` (`feas_iff`). `prof s 0 = 0` for
nonnegative switches.
-/

namespace PositiveSplitting.M1

open MeasureTheory Set

theorem integral_relu (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ t in (0 : ℝ)..1, max (t - x) 0 = (1 - x) ^ 2 / 2 := by
  have hcont : Continuous (fun t : ℝ => max (t - x) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  have hsplit : ∫ t in (0 : ℝ)..1, max (t - x) 0
      = (∫ t in (0 : ℝ)..x, max (t - x) 0) + ∫ t in x..1, max (t - x) 0 :=
    (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)).symm
  have h1 : ∫ t in (0 : ℝ)..x, max (t - x) 0 = 0 := by
    have h : ∫ t in (0 : ℝ)..x, max (t - x) 0 = ∫ _ in (0 : ℝ)..x, (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le hx0] at ht
      show max (t - x) 0 = 0
      exact max_eq_right (show t - x ≤ 0 by linarith [(Set.mem_Icc.mp ht).2])
    rw [h, intervalIntegral.integral_zero]
  have h2 : ∫ t in x..1, max (t - x) 0 = ∫ t in x..1, (t - x) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hx1] at ht
    show max (t - x) 0 = t - x
    exact max_eq_left (show 0 ≤ t - x by linarith [(Set.mem_Icc.mp ht).1])
  have hi1 : IntervalIntegrable (fun t : ℝ => t) MeasureTheory.volume x 1 :=
    continuous_id.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun _ : ℝ => x) MeasureTheory.volume x 1 :=
    continuous_const.intervalIntegrable _ _
  rw [hsplit, h1, h2, zero_add, intervalIntegral.integral_sub hi1 hi2,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem integral_mul_relu (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ t in (0 : ℝ)..1, t * max (t - x) 0 = (1 - x ^ 3) / 3 - x * (1 - x ^ 2) / 2 := by
  have hcont : Continuous (fun t : ℝ => t * max (t - x) 0) :=
    continuous_id.mul ((continuous_id.sub continuous_const).max continuous_const)
  have hsplit : ∫ t in (0 : ℝ)..1, t * max (t - x) 0
      = (∫ t in (0 : ℝ)..x, t * max (t - x) 0) + ∫ t in x..1, t * max (t - x) 0 :=
    (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)).symm
  have h1 : ∫ t in (0 : ℝ)..x, t * max (t - x) 0 = 0 := by
    have h : ∫ t in (0 : ℝ)..x, t * max (t - x) 0 = ∫ _ in (0 : ℝ)..x, (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le hx0] at ht
      show t * max (t - x) 0 = 0
      rw [max_eq_right (show t - x ≤ 0 by linarith [(Set.mem_Icc.mp ht).2]), mul_zero]
    rw [h, intervalIntegral.integral_zero]
  have h2 : ∫ t in x..1, t * max (t - x) 0 = ∫ t in x..1, (t ^ 2 - x * t) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hx1] at ht
    show t * max (t - x) 0 = t ^ 2 - x * t
    rw [max_eq_left (show 0 ≤ t - x by linarith [(Set.mem_Icc.mp ht).1])]
    ring
  have hi1 : IntervalIntegrable (fun t : ℝ => t ^ 2) MeasureTheory.volume x 1 :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ => x * t) MeasureTheory.volume x 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [hsplit, h1, h2, zero_add, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, integral_pow, integral_id]
  norm_num
  ring

theorem prof_zero {m : ℕ} (s : Fin m → ℝ) (hs : ∀ i, 0 ≤ s i) : prof s 0 = 0 := by
  have h : ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * max (0 - s i) 0 = 0 :=
    Finset.sum_eq_zero (fun i _ => by
      rw [max_eq_right (show 0 - s i ≤ 0 by linarith [hs i]), mul_zero])
  unfold prof
  rw [h]
  ring

theorem prof_one {m : ℕ} (s : Fin m → ℝ) (hs : ∀ i, s i ≤ 1) : prof s 1 = F0 s := by
  have h : ∀ i : Fin m, max (1 - s i) 0 = 1 - s i :=
    fun i => max_eq_left (show 0 ≤ 1 - s i by linarith [hs i])
  unfold prof F0
  simp only [h]
  ring

theorem integral_prof {m : ℕ} (s : Fin m → ℝ) (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, prof s t = F1 s := by
  have hc : ∀ i : Fin m, Continuous (fun t : ℝ => (-1 : ℝ) ^ (i : ℕ) * max (t - s i) 0) :=
    fun i => continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
  have hI : ∀ i : Fin m, IntervalIntegrable (fun t : ℝ => (-1 : ℝ) ^ (i : ℕ) * max (t - s i) 0)
      MeasureTheory.volume 0 1 := fun i => (hc i).intervalIntegrable _ _
  have hint : ∫ t in (0 : ℝ)..1, ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * max (t - s i) 0
      = ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * ((1 - s i) ^ 2 / 2) := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => hI i)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [intervalIntegral.integral_const_mul, integral_relu (s i) (hs i).1 (hs i).2]
  have hid : IntervalIntegrable (fun t : ℝ => t) MeasureTheory.volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have hcs : Continuous (fun t : ℝ => ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * max (t - s i) 0) :=
    continuous_finsetSum _ (fun i _ => hc i)
  have hsum : IntervalIntegrable
      (fun t : ℝ => 2 * ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * max (t - s i) 0)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul hcs).intervalIntegrable _ _
  have hS : 2 * ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * ((1 - s i) ^ 2 / 2)
      = ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * (1 - s i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  unfold prof F1
  rw [intervalIntegral.integral_sub hid hsum, integral_id,
    intervalIntegral.integral_const_mul, hint, hS]
  ring

theorem integral_mul_prof {m : ℕ} (s : Fin m → ℝ) (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, t * prof s t = F2 s := by
  have hc : ∀ i : Fin m,
      Continuous (fun t : ℝ => (-1 : ℝ) ^ (i : ℕ) * (t * max (t - s i) 0)) :=
    fun i => continuous_const.mul
      (continuous_id.mul ((continuous_id.sub continuous_const).max continuous_const))
  have hI : ∀ i : Fin m,
      IntervalIntegrable (fun t : ℝ => (-1 : ℝ) ^ (i : ℕ) * (t * max (t - s i) 0))
        MeasureTheory.volume 0 1 := fun i => (hc i).intervalIntegrable _ _
  have hint : ∫ t in (0 : ℝ)..1, ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * (t * max (t - s i) 0)
      = ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * ((1 - s i ^ 3) / 3 - s i * (1 - s i ^ 2) / 2) := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => hI i)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [intervalIntegral.integral_const_mul, integral_mul_relu (s i) (hs i).1 (hs i).2]
  have hfun : ∀ t : ℝ, t * prof s t
      = t ^ 2 - 2 * ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * (t * max (t - s i) 0) := by
    intro t
    have key : t * ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * max (t - s i) 0
        = ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * (t * max (t - s i) 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    unfold prof
    linear_combination (-2 : ℝ) * key
  have hsq : IntervalIntegrable (fun t : ℝ => t ^ 2) MeasureTheory.volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have hcs : Continuous
      (fun t : ℝ => ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * (t * max (t - s i) 0)) :=
    continuous_finsetSum _ (fun i _ => hc i)
  have hS : IntervalIntegrable
      (fun t : ℝ => 2 * ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * (t * max (t - s i) 0))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul hcs).intervalIntegrable _ _
  have hsq1 : ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 := by
    rw [integral_pow]
    norm_num
  have hcong : ∫ t in (0 : ℝ)..1, t * prof s t
      = ∫ t in (0 : ℝ)..1,
        (t ^ 2 - 2 * ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * (t * max (t - s i) 0)) :=
    intervalIntegral.integral_congr (fun t _ => hfun t)
  rw [hcong, intervalIntegral.integral_sub hsq hS, intervalIntegral.integral_const_mul, hint,
    hsq1]
  unfold F2
  ring

theorem feas_iff {m : ℕ} (s : Fin m → ℝ) (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) :
    Feas (prof s) ↔ ∀ p, Fc p s = 0 := by
  unfold Feas
  rw [prof_one s (fun i => (hs i).2), integral_prof s hs, integral_mul_prof s hs]
  constructor
  · rintro ⟨h0, h1, h2⟩ p
    fin_cases p
    · exact h0
    · exact h1
    · exact h2
  · intro h
    exact ⟨h 0, h 1, h 2⟩

end PositiveSplitting.M1
