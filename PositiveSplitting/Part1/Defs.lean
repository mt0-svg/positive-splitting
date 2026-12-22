/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Span.Defs

@[expose] public section

/-!
# The definitions of the frozen statements

Copied verbatim from `PositiveSplitting.Challenge` (which nothing imports), so that the proof
modules and the final module `PositiveSplitting.Part1.Main` declare the same constants.
-/

namespace PositiveSplitting

abbrev A := FreeAlgebra ℂ (Fin 2)
noncomputable def X (j : Fin 2) : A := FreeAlgebra.ι ℂ j
noncomputable def word (w : List (Fin 2)) : A := (w.map X).prod
noncomputable def highDeg (N : ℕ) : Submodule ℂ A :=
  Submodule.span ℂ {x | ∃ w : List (Fin 2), N < w.length ∧ x = word w}
noncomputable def expTrunc (N : ℕ) (x : A) : A :=
  ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℂ)⁻¹) • x ^ k
abbrev Alg (k : ℕ) := FreeAlgebra ℂ (Fin k)
noncomputable def gen {k : ℕ} (j : Fin k) : Alg k := FreeAlgebra.ι ℂ j
noncomputable def gword {k : ℕ} (w : List (Fin k)) : Alg k := (w.map gen).prod
noncomputable def ghighDeg (k N : ℕ) : Submodule ℂ (Alg k) :=
  Submodule.span ℂ {x | ∃ w : List (Fin k), N < w.length ∧ x = gword w}
noncomputable def gexpTrunc {k : ℕ} (N : ℕ) (x : Alg k) : Alg k :=
  ∑ n ∈ Finset.range (N + 1), ((n.factorial : ℂ)⁻¹) • x ^ n
noncomputable def block {k : ℕ} (N : ℕ) (c : Fin k → ℂ) : Alg k :=
  (List.ofFn fun j => gexpTrunc N (c j • gen j)).prod

end PositiveSplitting
