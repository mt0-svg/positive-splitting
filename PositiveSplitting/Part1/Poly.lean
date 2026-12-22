/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# A real polynomial vanishing on an interval

If `∑_{e ≤ D} t ^ e * p e = 0` for every `t ∈ (0, r]`, `r > 0`, then it vanishes for every real `t`
(`sum_pow_mul_eq_zero_of_Ioc`), in particular at `t = 1`.
-/

namespace PositiveSplitting

open Finset Polynomial

theorem sum_pow_mul_eq_zero_of_Ioc {D : ℕ} {p : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : ∀ t ∈ Set.Ioc 0 r, ∑ e ∈ range (D + 1), t ^ e * p e = 0) (t : ℝ) :
    ∑ e ∈ range (D + 1), t ^ e * p e = 0 := by
  set P : ℝ[X] := ∑ e ∈ range (D + 1), C (p e) * X ^ e with hP
  have heval : ∀ s : ℝ, P.eval s = ∑ e ∈ range (D + 1), s ^ e * p e := by
    intro s
    rw [hP, eval_finsetSum]
    refine sum_congr rfl fun e _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]
  have hzero : P = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (Set.Ioc_infinite hr).mono fun s hs => ?_
    simp only [Set.mem_ofPred_eq, IsRoot.def, heval]
    exact h s hs
  rw [← heval, hzero, eval_zero]

end PositiveSplitting
