/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# The definitions of the flow statements

Copied verbatim from `PositiveSplitting.Challenge` (which nothing imports), so that the proof
modules and `PositiveSplitting.Flow.Main` declare the same constants.
-/

open Filter Topology

namespace PositiveSplitting

/-- `φ` is a local flow of `f` near `x₀`, in complex time. -/
def IsLocalFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → E)
    (φ : ℂ → E → E) (x₀ : E) : Prop :=
  ∀ᶠ p : ℂ × E in 𝓝 ((0 : ℂ), x₀),
    ContinuousAt (fun q : ℂ × E => φ q.1 q.2) p ∧ φ 0 p.2 = p.2 ∧
      HasDerivAt (fun t => φ t p.2) (f (φ p.1 p.2)) p.1

/-- The composite `e^{a_{1,1} T f_1} ⋯ e^{a_{s,k} T f_k} x₀` of Definition 1.5 of
arXiv 2407.02127: flows applied right to left. -/
def splitFlow {E : Type*} {k s : ℕ} (Φ : Fin k → ℂ → E → E) (a : Fin s → Fin k → ℂ) (T : ℂ)
    (x₀ : E) : E :=
  ((List.finRange s).flatMap fun i => (List.finRange k).map fun j => (j, a i j)).foldr
    (fun p x => Φ p.1 (p.2 * T) x) x₀

end PositiveSplitting
