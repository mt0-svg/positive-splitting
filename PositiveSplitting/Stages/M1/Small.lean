/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PositiveSplitting.Stages.M1.Defs

@[expose] public section

/-!
# Lemma 6.6, parts (b) and (e) of the proof: the profiles with few switches

`m3_value`, `m4_value`: the stationary profiles with three and four switches, in the arc lengths
(computed with PARI/GP). With three switches the arcs are `x0, x1, 1/2 - x0, 1/2 - x1`
and the constraints `∫ g = 0`, `∫ t g = 0` read `hG`, `hM`; the resultant in `x0` is
`(2 x0 - 1)(8 x0² - 8 x0 + 1)`, so `x0 = (2 - √2)/4`, `x1 = √2/4` and `J = (3√2 - 4)/24`.
With four switches the arcs are `x0, 1/4, x2, 1/4, 1/2 - x0 - x2`; `hG` gives `x0 = 1/4 - x2/2`,
then `4 x2² + 2 x2 - 1 = 0`, `J = 1/12 - x2/4 = 7/48 - √5/16`.
`infeasible_small`: no profile with at most two switches meets the three constraints.
-/

namespace PositiveSplitting.M1

theorem m3_value (x0 x1 : ℝ) (h0 : 0 < x0) (h0' : x0 < 1 / 2) (h1 : 0 < x1) (h1' : x1 < 1 / 2)
    (hG : 2 * x0 * x1 - x1 + 1 / 4 = 0)
    (hM : x0 ^ 2 * x1 + x0 * x1 ^ 2 - x1 ^ 2 / 2 - x1 / 4 + 1 / 8 = 0) :
    2 * x0 ^ 2 * x1 - 2 * x0 * x1 ^ 2 + x1 ^ 2 - x1 / 2 + 1 / 12 = (3 * Real.sqrt 2 - 4) / 24 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have key : (2 * x0 - 1) * (8 * x0 ^ 2 - 8 * x0 + 1) = 0 := by
    linear_combination (32 * (2 * x0 ^ 3 + (2 * x1 - 1) * x0 ^ 2 + (-2 * x1 - 3 / 4) * x0
      + (x1 / 2 + 3 / 8))) * hG - 32 * (2 * x0 - 1) ^ 2 * hM
  have hne : 2 * x0 - 1 ≠ 0 := by
    intro h
    linarith
  have quad : 8 * x0 ^ 2 - 8 * x0 + 1 = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h hne
    · exact h
  have fac : (x0 - (2 - Real.sqrt 2) / 4) * (x0 - (2 + Real.sqrt 2) / 4) = 0 := by
    linear_combination (1 / 8) * quad - (1 / 16) * hs2
  have hx0 : x0 = (2 - Real.sqrt 2) / 4 := by
    rcases mul_eq_zero.mp fac with h | h
    · linear_combination h
    · exfalso
      linarith
  subst hx0
  have hx1 : x1 = Real.sqrt 2 / 4 := by
    linear_combination (-Real.sqrt 2) * hG + (-x1 / 2) * hs2
  subst hx1
  linear_combination (Real.sqrt 2 / 16 - 1 / 8) * hs2

theorem m4_value (x0 x2 : ℝ) (h0 : 0 < x0) (h2 : 0 < x2) (h4 : 0 < 1 / 2 - x0 - x2)
    (hG : x0 + x2 / 2 - 1 / 4 = 0)
    (hM : x0 ^ 2 / 2 + (x2 / 2 + 1 / 4) * x0 + x2 ^ 2 / 4 + 3 / 16 * x2 - 1 / 8 = 0) :
    x0 ^ 2 + (x2 - 1 / 2) * x0 + x2 ^ 2 / 2 - 3 / 8 * x2 + 1 / 12 ≤ (3 * Real.sqrt 2 - 4) / 24 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hx0 : x0 = 1 / 4 - x2 / 2 := by linear_combination hG
  subst hx0
  have hq : 4 * x2 ^ 2 + 2 * x2 - 1 = 0 := by linear_combination 32 * hM
  have hx2 : 3 / 10 < x2 := by nlinarith
  have hs : 7 / 5 < Real.sqrt 2 := by nlinarith
  have key2 : 1 - Real.sqrt 2 / 2 ≤ x2 := by linarith
  nlinarith [hq, key2]

theorem infeasible_small {n : ℕ} (hn : n ≤ 2) (s : Fin n → ℝ) :
    ¬ (F0 s = 0 ∧ F1 s = 0 ∧ F2 s = 0) := by
  rintro ⟨h0, h1, h2⟩
  interval_cases n
  · norm_num [F0, Fin.sum_univ_zero] at h0
  · simp only [F0, F1, Fin.sum_univ_one] at h0 h1
    norm_num at h0 h1
    have e : s 0 = 1 / 2 := by linarith
    rw [e] at h1
    norm_num at h1
  · simp only [F0, F1, F2, Fin.sum_univ_two] at h0 h1 h2
    norm_num at h0 h1 h2
    have e1 : s 1 - s 0 = 1 / 2 := by linarith
    have e1' : (s 1 - s 0) * (2 - s 0 - s 1) = 1 / 2 * (2 - s 0 - s 1) := by rw [e1]
    have e2 : s 0 + s 1 = 1 := by linarith
    have hs0 : s 0 = 1 / 4 := by linarith
    have hs1 : s 1 = 3 / 4 := by linarith
    rw [hs0, hs1] at h2
    norm_num at h2

end PositiveSplitting.M1
