/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The staircase of a two-letter method, in real coordinates

A method `exp(c_0 X_0) exp(c_1 X_1) exp(c_2 X_0) ⋯` with `M` exponentials runs a staircase of
`M` segments; segment `m` moves `U = A + B` by `c_m` and `D = A - B` by `sg m * c_m`. Write
`c_m = x_m (1 + i τ_m)` with `x_m = Re c_m > 0`. Parametrised by `ρ = Re U`, segment `m` has
length `x_m`, `Re D` has slope `sg m` and `Im D` slope `sg m * τ_m` (Section 6 of the paper).

* `dr x k`, `di x τ k`, `rh x k`: `Re D`, `Im D` and `Re U` at node `k` (after `k` segments).
* `segP`, `segR`, `segC`: the integrals over segment `m` of `(Re D)^2`, `(Im D)^2` and
  `Re D * Im D` with respect to `ρ` (closed forms; no integral is used).
-/

namespace PositiveSplitting.Stages

open Finset

noncomputable section

/-- The sign of segment `m`: `+1` for the letter `X_0`, `-1` for `X_1`. -/
def sg (m : ℕ) : ℝ := (-1) ^ m

/-- `Re D` at node `k`. -/
def dr (x : ℕ → ℝ) (k : ℕ) : ℝ := ∑ m ∈ range k, sg m * x m

/-- `Im D` at node `k`. -/
def di (x τ : ℕ → ℝ) (k : ℕ) : ℝ := ∑ m ∈ range k, sg m * (x m * τ m)

/-- `Re U` at node `k`. -/
def rh (x : ℕ → ℝ) (k : ℕ) : ℝ := ∑ m ∈ range k, x m

/-- `∫ (Re D)^2 dρ` over segment `m`. -/
def segP (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  x m * dr x m ^ 2 + sg m * dr x m * x m ^ 2 + x m ^ 3 / 3

/-- `∫ (Im D)^2 dρ` over segment `m`. -/
def segR (x τ : ℕ → ℝ) (m : ℕ) : ℝ :=
  x m * di x τ m ^ 2 + sg m * τ m * di x τ m * x m ^ 2 + τ m ^ 2 * x m ^ 3 / 3

/-- `∫ Re D * Im D dρ` over segment `m`. -/
def segC (x τ : ℕ → ℝ) (m : ℕ) : ℝ :=
  x m * dr x m * di x τ m + sg m * (dr x m * τ m + di x τ m) * x m ^ 2 / 2 + τ m * x m ^ 3 / 3

theorem sg_sq (m : ℕ) : sg m ^ 2 = 1 := by
  rw [sg, ← pow_mul, mul_comm, pow_mul]; norm_num

theorem abs_sg (m : ℕ) : |sg m| = 1 := by
  rw [sg, abs_pow, abs_neg, abs_one, one_pow]

theorem dr_zero (x : ℕ → ℝ) : dr x 0 = 0 := by simp [dr]

theorem di_zero (x τ : ℕ → ℝ) : di x τ 0 = 0 := by simp [di]

theorem rh_zero (x : ℕ → ℝ) : rh x 0 = 0 := by simp [rh]

theorem dr_succ (x : ℕ → ℝ) (k : ℕ) : dr x (k + 1) = dr x k + sg k * x k := by
  simp [dr, sum_range_succ]

theorem di_succ (x τ : ℕ → ℝ) (k : ℕ) : di x τ (k + 1) = di x τ k + sg k * (x k * τ k) := by
  simp [di, sum_range_succ]

theorem rh_succ (x : ℕ → ℝ) (k : ℕ) : rh x (k + 1) = rh x k + x k := by
  simp [rh, sum_range_succ]

end

end PositiveSplitting.Stages
