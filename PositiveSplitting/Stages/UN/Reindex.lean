/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# Antidiagonal sums against double sums

A double sum over `n, m < M` of terms that vanish once `n + m ≥ K` (with `K ≤ M`) is the sum over
the antidiagonals `n + m = d`, `d < K`.
-/

namespace PositiveSplitting.UN

open Finset

theorem sum_antidiagonal_eq_sum_range_range {R : Type*} [AddCommMonoid R] (f : ℕ → ℕ → R)
    {K M : ℕ} (hKM : K ≤ M) (hf : ∀ n m : ℕ, K ≤ n + m → f n m = 0) :
    ∑ d ∈ range K, ∑ p ∈ antidiagonal d, f p.1 p.2 = ∑ n ∈ range M, ∑ m ∈ range M, f n m := by
  have h1 : ∑ d ∈ range K, ∑ p ∈ antidiagonal d, f p.1 p.2
      = ∑ i ∈ range K, ∑ j ∈ range (K - i), f i j := by
    rw [← Finset.sum_range_diag_flip K f]
    refine Finset.sum_congr rfl fun d _ => ?_
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ f d
  have h2 : ∑ i ∈ range K, ∑ j ∈ range (K - i), f i j
      = ∑ n ∈ range M, ∑ m ∈ range M, f n m := by
    calc ∑ i ∈ range K, ∑ j ∈ range (K - i), f i j
        = ∑ i ∈ range M, ∑ j ∈ range (K - i), f i j := by
          refine Finset.sum_subset (Finset.range_subset_range.2 hKM) fun i _ hi => ?_
          rw [Finset.mem_range, not_lt] at hi
          rw [show K - i = 0 by omega]
          simp
      _ = ∑ i ∈ range M, ∑ j ∈ range M, f i j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_subset
            (Finset.range_subset_range.2 ((Nat.sub_le K i).trans hKM)) fun j _ hj => ?_
          rw [Finset.mem_range, not_lt] at hj
          exact hf i j (by omega)
  exact h1.trans h2

end PositiveSplitting.UN
