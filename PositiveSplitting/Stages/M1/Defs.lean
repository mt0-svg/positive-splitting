/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Lemma 6.6: the bang-bang profiles

For switches `s 0, ..., s (m-1)` (indices from 0), the profile
`prof s t = t - 2 Σ_i (-1)^i max (t - s_i) 0` has slope `+1` before the first switch and changes
slope at each switch; for increasing switches the slopes alternate `+1, -1, +1, ...`.
`Jf s = ∫₀¹ (prof s)²`, and `F0`, `F1`, `F2` are `g(1)`, `∫₀¹ g`, `∫₀¹ t g` in closed form for
switches in `[0, 1]` (`M1.ClosedForm`). `M1val = (3√2 - 4)/24` is the value of Lemma 6.6.
-/

namespace PositiveSplitting.M1

open MeasureTheory

variable {m : ℕ}

noncomputable def prof (s : Fin m → ℝ) (t : ℝ) : ℝ :=
  t - 2 * ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * max (t - s i) 0

noncomputable def Jf (s : Fin m → ℝ) : ℝ := ∫ t in (0 : ℝ)..1, prof s t * prof s t

/-- `g(1)`, `∫ g`, `∫ t g` in closed form (the integrals for switches in `[0, 1]`). -/
noncomputable def F0 (s : Fin m → ℝ) : ℝ := 1 + -2 * ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * (1 - s i)
noncomputable def F1 (s : Fin m → ℝ) : ℝ :=
  1 / 2 + -1 * ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * (1 - s i) ^ 2
noncomputable def F2 (s : Fin m → ℝ) : ℝ :=
  1 / 3 + -2 * ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * ((1 - s i ^ 3) / 3 - s i * (1 - s i ^ 2) / 2)
noncomputable def Fc : Fin 3 → (Fin m → ℝ) → ℝ := ![F0, F1, F2]

/-- The three constraints of Lemma 6.6 on a function. -/
def Feas (f : ℝ → ℝ) : Prop :=
  f 1 = 0 ∧ ∫ t in (0 : ℝ)..1, f t = 0 ∧ ∫ t in (0 : ℝ)..1, t * f t = 0

/-- The value of Lemma 6.6. -/
noncomputable def M1val : ℝ := (3 * Real.sqrt 2 - 4) / 24

end PositiveSplitting.M1
