/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# The contraction of Theorem 7.1, generic part

`exists_fixed_closedBall`: Banach's fixed point theorem on a closed ball of `ℂ × ℂ` (sup norm),
for a map that moves the centre by at most half the radius and is a 1/2-contraction on the ball.
`mono_lip`: the Lipschitz bound of a monomial `a ^ i * b ^ j` on the polydisc of radius `r`.
-/

namespace PositiveSplitting.Stages

theorem exists_fixed_closedBall (Φ : ℂ × ℂ → ℂ × ℂ) (x₀ : ℂ × ℂ) (r : ℝ) (hr : 0 ≤ r)
    (h0 : ‖Φ x₀ - x₀‖ ≤ r / 2)
    (hL : ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      ‖Φ x - Φ y‖ ≤ (1 / 2) * ‖x - y‖) :
    ∃ x ∈ Metric.closedBall x₀ r, Φ x = x := by
  have hsc : IsComplete (Metric.closedBall x₀ r) := Metric.isClosed_closedBall.isComplete
  have hmaps : Set.MapsTo Φ (Metric.closedBall x₀ r) (Metric.closedBall x₀ r) := by
    intro x hx
    have hx' : ‖x - x₀‖ ≤ r := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.1 hx
    have hx0 : x₀ ∈ Metric.closedBall x₀ r := Metric.mem_closedBall_self hr
    have h1 := hL x hx x₀ hx0
    have h3 : ‖Φ x - Φ x₀‖ ≤ r / 2 := by
      calc ‖Φ x - Φ x₀‖ ≤ (1 / 2) * ‖x - x₀‖ := h1
        _ ≤ (1 / 2) * r := mul_le_mul_of_nonneg_left hx' (by norm_num)
        _ = r / 2 := by ring
    have e : Φ x - x₀ = (Φ x - Φ x₀) + (Φ x₀ - x₀) := by ring
    rw [Metric.mem_closedBall, dist_eq_norm, e]
    linarith [norm_add_le (Φ x - Φ x₀) (Φ x₀ - x₀)]
  have hctr : ContractingWith (1 / 2 : NNReal)
      (hmaps.restrict Φ (Metric.closedBall x₀ r) (Metric.closedBall x₀ r)) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, dist_eq_norm]
    have hc : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [hc]
    exact hL _ x.2 _ y.2
  obtain ⟨y, hy, hfix, -, -⟩ :=
    ContractingWith.exists_fixedPoint' hsc hmaps hctr (Metric.mem_closedBall_self hr)
      (edist_ne_top _ _)
  exact ⟨y, hy, hfix⟩

theorem ctr_pow_succ (a a' : ℂ) (r : ℝ) (ha : ‖a‖ ≤ r) (ha' : ‖a'‖ ≤ r) (n : ℕ) :
    ‖a ^ (n + 1) - a' ^ (n + 1)‖ ≤ ((n : ℝ) + 1) * r ^ n * ‖a - a'‖ := by
  have hr : 0 ≤ r := (norm_nonneg a).trans ha
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1 + 1) - a' ^ (n + 1 + 1)
        = a ^ (n + 1) * (a - a') + (a ^ (n + 1) - a' ^ (n + 1)) * a' := by ring
    rw [e]
    have h1 : ‖a ^ (n + 1) * (a - a')‖ ≤ r ^ (n + 1) * ‖a - a'‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg a) ha _) (norm_nonneg _)
    have h2 : ‖(a ^ (n + 1) - a' ^ (n + 1)) * a'‖ ≤ (((n : ℝ) + 1) * r ^ n * ‖a - a'‖) * r := by
      rw [norm_mul]
      exact mul_le_mul ih ha' (norm_nonneg _)
        (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hr _)) (norm_nonneg _))
    calc ‖a ^ (n + 1) * (a - a') + (a ^ (n + 1) - a' ^ (n + 1)) * a'‖
        ≤ ‖a ^ (n + 1) * (a - a')‖ + ‖(a ^ (n + 1) - a' ^ (n + 1)) * a'‖ := norm_add_le _ _
      _ ≤ r ^ (n + 1) * ‖a - a'‖ + (((n : ℝ) + 1) * r ^ n * ‖a - a'‖) * r := add_le_add h1 h2
      _ = (((n + 1 : ℕ) : ℝ) + 1) * r ^ (n + 1) * ‖a - a'‖ := by push_cast; ring

theorem ctr_pow_bound (a a' : ℂ) (r : ℝ) (ha : ‖a‖ ≤ r) (ha' : ‖a'‖ ≤ r) (i : ℕ) :
    ‖a ^ i - a' ^ i‖ ≤ (i : ℝ) * r ^ (i - 1) * ‖a - a'‖ := by
  cases i with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel, Nat.cast_succ]
    exact ctr_pow_succ a a' r ha ha' n

theorem ctr_exp_id (i j : ℕ) (r : ℝ) :
    (i : ℝ) * r ^ (i - 1) * r ^ j + r ^ i * ((j : ℝ) * r ^ (j - 1))
      = ((i : ℝ) + j) * r ^ (i + j - 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
      obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
      rw [show p + 1 - 1 = p by omega, show q + 1 - 1 = q by omega,
        show p + 1 + (q + 1) - 1 = p + q + 1 by omega]
      push_cast
      ring

theorem mono_lip (i j : ℕ) (r : ℝ) (a b a' b' : ℂ) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r)
    (ha' : ‖a'‖ ≤ r) (hb' : ‖b'‖ ≤ r) :
    ‖a ^ i * b ^ j - a' ^ i * b' ^ j‖ ≤ (i + j) * r ^ (i + j - 1) * max ‖a - a'‖ ‖b - b'‖ := by
  have hr : 0 ≤ r := (norm_nonneg a).trans ha
  have hda : ‖a - a'‖ ≤ max ‖a - a'‖ ‖b - b'‖ := le_max_left _ _
  have hdb : ‖b - b'‖ ≤ max ‖a - a'‖ ‖b - b'‖ := le_max_right _ _
  have hX : (0 : ℝ) ≤ (i : ℝ) * r ^ (i - 1) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _)
  have hY : (0 : ℝ) ≤ (j : ℝ) * r ^ (j - 1) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _)
  have hsplit : a ^ i * b ^ j - a' ^ i * b' ^ j
      = (a ^ i - a' ^ i) * b ^ j + a' ^ i * (b ^ j - b' ^ j) := by ring
  have h1 : ‖(a ^ i - a' ^ i) * b ^ j‖ ≤ (i : ℝ) * r ^ (i - 1) * ‖a - a'‖ * r ^ j := by
    rw [norm_mul]
    exact mul_le_mul (ctr_pow_bound a a' r ha ha' i)
      (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg b) hb j)
      (norm_nonneg _) (mul_nonneg hX (norm_nonneg _))
  have h2 : ‖a' ^ i * (b ^ j - b' ^ j)‖ ≤ r ^ i * ((j : ℝ) * r ^ (j - 1) * ‖b - b'‖) := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg a') ha' i) (ctr_pow_bound b b' r hb hb' j)
      (norm_nonneg _) (pow_nonneg hr i)
  rw [hsplit]
  calc ‖(a ^ i - a' ^ i) * b ^ j + a' ^ i * (b ^ j - b' ^ j)‖
      ≤ ‖(a ^ i - a' ^ i) * b ^ j‖ + ‖a' ^ i * (b ^ j - b' ^ j)‖ := norm_add_le _ _
    _ ≤ (i : ℝ) * r ^ (i - 1) * ‖a - a'‖ * r ^ j
        + r ^ i * ((j : ℝ) * r ^ (j - 1) * ‖b - b'‖) := add_le_add h1 h2
    _ ≤ (i : ℝ) * r ^ (i - 1) * max ‖a - a'‖ ‖b - b'‖ * r ^ j
        + r ^ i * ((j : ℝ) * r ^ (j - 1) * max ‖a - a'‖ ‖b - b'‖) :=
      add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hda hX) (pow_nonneg hr j))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdb hY) (pow_nonneg hr i))
    _ = ((i : ℝ) + j) * r ^ (i + j - 1) * max ‖a - a'‖ ‖b - b'‖ := by
      linear_combination (max ‖a - a'‖ ‖b - b'‖) * ctr_exp_id i j r

end PositiveSplitting.Stages
