/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Part1.Model
public import Mathlib.Algebra.Algebra.Opposite

@[expose] public section

/-!
# Word reversal on the free algebra

`revL k` reverses every word: it is linear, reverses products, fixes the generators, so it fixes
truncated exponentials of combinations of generators, and it maps `ghighDeg k N` into itself.
The composite of flows is represented by the product of the factors in reversed order; reversal
turns the product of `sector_splitting` into it.
-/

namespace PositiveSplitting

open Finset

variable {k : ℕ}

/-- Word reversal, as a linear endomorphism of the free algebra. -/
noncomputable def revL (k : ℕ) : Alg k →ₗ[ℂ] Alg k :=
  (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap ∘ₗ
    (FreeAlgebra.lift ℂ fun j : Fin k => MulOpposite.op (gen j)).toLinearMap

theorem revL_mul (x y : Alg k) : revL k (x * y) = revL k y * revL k x := by
  simp [revL]

theorem revL_one : revL k 1 = 1 := by
  simp [revL]

theorem revL_gen (j : Fin k) : revL k (gen j) = gen j := by
  simp [revL, gen]

theorem revL_gword (w : List (Fin k)) : revL k (gword w) = gword w.reverse := by
  induction w with
  | nil => simp [gword_nil, revL_one]
  | cons a w ih =>
    rw [gword_cons, revL_mul, ih, revL_gen, List.reverse_cons, gword_append, gword_singleton]

theorem revL_pow (x : Alg k) (n : ℕ) : revL k (x ^ n) = revL k x ^ n := by
  induction n with
  | zero => simp [revL_one]
  | succ n ih => rw [pow_succ, revL_mul, ih, pow_succ']

theorem revL_gexpTrunc (N : ℕ) (x : Alg k) : revL k (gexpTrunc N x) = gexpTrunc N (revL k x) := by
  simp only [gexpTrunc, map_sum, map_smul, revL_pow]

theorem revL_prod (l : List (Alg k)) : revL k l.prod = (l.map (revL k)).reverse.prod := by
  induction l with
  | nil => simp [revL_one]
  | cons a l ih =>
    rw [List.prod_cons, revL_mul, ih, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton]

theorem revL_mem_ghighDeg (N : ℕ) {x : Alg k} (hx : x ∈ ghighDeg k N) :
    revL k x ∈ ghighDeg k N := by
  have hle : (ghighDeg k N).map (revL k) ≤ ghighDeg k N := by
    rw [ghighDeg, Submodule.map_span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [revL_gword]
    exact Submodule.subset_span ⟨w.reverse, by simpa using hw, rfl⟩
  exact hle (Submodule.mem_map_of_mem hx)

end PositiveSplitting
