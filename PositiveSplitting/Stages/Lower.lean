/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Core
public import PositiveSplitting.Stages.Zigzag

@[expose] public section

/-!
# Theorem 6.1 on the real staircase

`lower_core`: Section 6 of the paper in the closed forms of `Stages.Seg`. With `M` segments
of total real length 2, `Re D` and `Im D` zero at both ends, `|τ_m| ≤ T` and
`Re Q = ∑ (P_m - R_m - 2 τ_m C_m) = 0`:
`2 / (3 (M - 1)^2) ≤ P ≤ K^2 R ≤ K^2 (2/3) T^2` (steps (ii), (i), (iii)), `K = T + √(1 + T^2)`,
hence `√(1 + T^2) / T ≤ M`.
-/

namespace PositiveSplitting.Stages

open Finset

theorem lower_core (M : ℕ) (hM : 2 ≤ M) (x τ : ℕ → ℝ) (T : ℝ) (hT : 0 < T)
    (hx : ∀ m < M, 0 < x m) (hτ : ∀ m < M, |τ m| ≤ T) (hsum : rh x M = 2) (hdr : dr x M = 0)
    (hdi : di x τ M = 0)
    (hQ : ∑ m ∈ range M, (segP x m - segR x τ m - 2 * τ m * segC x τ m) = 0) :
    Real.sqrt (1 + T ^ 2) / T ≤ M := by
  have h2 := zigzag_lower M hM x hx hsum hdr
  have h1 := cross_bound M x τ T hT hx hτ hQ
  have h3 := excursion_upper M x τ T hx hτ hsum hdi
  set s := Real.sqrt (1 + T ^ 2) with hsdef
  have hs2 : s ^ 2 = 1 + T ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  set K := T + s with hK
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hP : 2 / (3 * ((M : ℝ) - 1) ^ 2) ≤ K ^ 2 * (2 / 3 * T ^ 2) :=
    h2.trans (h1.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg K)))
  have hP' := (div_le_iff₀ (by positivity)).1 hP
  have hy : 1 ≤ ((M : ℝ) - 1) * K * T := by
    have hpos : 0 < ((M : ℝ) - 1) * K * T := by positivity
    have : 1 ≤ (((M : ℝ) - 1) * K * T) ^ 2 := by nlinarith
    nlinarith
  -- `(M - 1) T = (M - 1) T (T + s) (s - T) ≥ s - T`, since `(T + s)(s - T) = 1`
  have hsT : 0 < s - T := by nlinarith
  have hMT : s ≤ M * T := by nlinarith [mul_le_mul_of_nonneg_right hy hsT.le]
  rw [div_le_iff₀ hT]
  exact hMT

end PositiveSplitting.Stages
