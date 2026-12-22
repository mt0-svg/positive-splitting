/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Seg
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Step (ii) of Theorem 6.1: the zigzag term

Section 6 of the paper, step (ii): `P = ∑ segP ≥ 1 / (6 (s - 1/2)^2) = 2 / (3 (M - 1)^2)` for
`M = 2 s` segments of total length 2, with `Re D = 0` at both ends.
-/

namespace PositiveSplitting.Stages

open Finset

/-- Completing the square: `segP = x (Re D + sg x / 2)^2 + x^3 / 12`. -/
theorem zz_seg_complete (x : ℕ → ℝ) (m : ℕ) :
    segP x m = x m * (dr x m + sg m * x m / 2) ^ 2 + x m ^ 3 / 12 := by
  unfold segP
  linear_combination (-(x m) ^ 3 / 4) * sg_sq m

theorem zz_seg_zero (x : ℕ → ℝ) : segP x 0 = x 0 ^ 3 / 3 := by
  simp [segP, dr_zero]

theorem zz_seg_last (x : ℕ → ℝ) (n : ℕ) (h : dr x (n + 1 + 1) = 0) :
    segP x (n + 1) = x (n + 1) ^ 3 / 3 := by
  have h1 : dr x (n + 1) = -(sg (n + 1) * x (n + 1)) := by
    have := dr_succ x (n + 1)
    linarith
  unfold segP
  rw [h1]
  ring

/-- Tangent line of `t^3` at `μ`: `t^3 - 3 μ^2 t + 2 μ^3 = (t - μ)^2 (t + 2μ)`. -/
theorem zz_tangent (t μ : ℝ) (ht : 0 ≤ t) (hμ : 0 ≤ μ) :
    3 * μ ^ 2 * t - 2 * μ ^ 3 ≤ t ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (t - μ)) (by linarith : (0 : ℝ) ≤ t + 2 * μ)]

/-- End segment: `t^3 / 3 ≥ μ^2 t / 4 - μ^3 / 12`, from `(t - μ/2)^2 (t + μ) ≥ 0`. -/
theorem zz_end_bound (t μ : ℝ) (ht : 0 ≤ t) (hμ : 0 ≤ μ) :
    μ ^ 2 / 4 * t - μ ^ 3 / 12 ≤ t ^ 3 / 3 := by
  nlinarith [mul_nonneg (sq_nonneg (t - μ / 2)) (by linarith : (0 : ℝ) ≤ t + μ)]

theorem zz_interior (x : ℕ → ℝ) (m : ℕ) (μ : ℝ) (hx : 0 ≤ x m) (hμ : 0 ≤ μ) :
    μ ^ 2 / 4 * x m - μ ^ 3 / 6 ≤ segP x m := by
  rw [zz_seg_complete]
  have h1 := zz_tangent (x m) μ hx hμ
  have h2 : 0 ≤ x m * (dr x m + sg m * x m / 2) ^ 2 := mul_nonneg hx (sq_nonneg _)
  linarith

theorem zz_split (f : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ range (n + 1 + 1), f m = ∑ i ∈ range n, f (i + 1) + f 0 + f (n + 1) := by
  rw [sum_range_succ, sum_range_succ']

theorem zigzag_lower (M : ℕ) (hM : 2 ≤ M) (x : ℕ → ℝ) (hx : ∀ m < M, 0 < x m)
    (hsum : rh x M = 2) (hdr : dr x M = 0) :
    2 / (3 * ((M : ℝ) - 1) ^ 2) ≤ ∑ m ∈ range M, segP x m := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 + 1 := ⟨M - 2, by omega⟩
  have hn : ((n + 1 + 1 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 := by push_cast; ring
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = 2 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hμ' : ((n : ℝ) + 1) * μ = 2 := by rw [hμ]; field_simp
  have h3 : ((n : ℝ) + 1) * μ ^ 3 = 2 * μ ^ 2 := by
    linear_combination μ ^ 2 * hμ'
  have hgoal : 2 / (3 * ((n : ℝ) + 1) ^ 2) = μ ^ 2 / 6 := by
    rw [hμ]; field_simp; ring
  have hs : ∑ i ∈ range n, x (i + 1) + x 0 + x (n + 1) = 2 := by
    rw [← zz_split x n]; exact hsum
  have hs' : μ ^ 2 * (∑ i ∈ range n, x (i + 1) + x 0 + x (n + 1)) = μ ^ 2 * 2 := by
    rw [hs]
  have hS : ∑ i ∈ range n, (μ ^ 2 / 4 * x (i + 1) - μ ^ 3 / 6)
      ≤ ∑ i ∈ range n, segP x (i + 1) :=
    Finset.sum_le_sum fun i hi =>
      zz_interior x (i + 1) μ (hx (i + 1) (by have := Finset.mem_range.mp hi; omega)).le hμ0
  have hI : ∑ i ∈ range n, (μ ^ 2 / 4 * x (i + 1) - μ ^ 3 / 6)
      = μ ^ 2 / 4 * ∑ i ∈ range n, x (i + 1) - n * (μ ^ 3 / 6) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have hE0 : μ ^ 2 / 4 * x 0 - μ ^ 3 / 12 ≤ x 0 ^ 3 / 3 :=
    zz_end_bound (x 0) μ (hx 0 (by omega)).le hμ0
  have hE1 : μ ^ 2 / 4 * x (n + 1) - μ ^ 3 / 12 ≤ x (n + 1) ^ 3 / 3 :=
    zz_end_bound (x (n + 1)) μ (hx (n + 1) (by omega)).le hμ0
  rw [hn, hgoal, zz_split (segP x) n, zz_seg_zero, zz_seg_last x n hdr]
  linarith [hS, hI, hE0, hE1, hs', h3]

end PositiveSplitting.Stages
