/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.NilExp

@[expose] public section

/-!
# Telescoping identities for powers and for the truncated exponential

In any ring, `x^n - y^n = ∑_{i<n} x^i (x - y) y^(n-1-i)`; hence
`nexp M (a + t b) - nexp M a = t · nexpDiff M a b t` with an explicit `nexpDiff` (no division by
`t`).
-/

namespace PositiveSplitting.UN

open Finset

variable {A : Type*} [Ring A] [Algebra ℂ A]

omit [Algebra ℂ A] in
/-- `x^n - y^n = ∑_{i<n} x^i (x - y) y^(n-1-i)`, in any ring. -/
theorem pow_sub_pow_eq_sum (x y : A) (n : ℕ) :
    x ^ n - y ^ n = ∑ i ∈ range n, x ^ i * (x - y) * y ^ (n - 1 - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ i ∈ range n, x ^ i * (x - y) * y ^ (n + 1 - 1 - i)
        = (∑ i ∈ range n, x ^ i * (x - y) * y ^ (n - 1 - i)) * y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      have e : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
      rw [e, pow_succ]
      simp only [mul_assoc]
    rw [Finset.sum_range_succ, h1, ← ih]
    have e : n + 1 - 1 - n = 0 := by omega
    rw [e, pow_zero, mul_one, pow_succ x n, pow_succ y n]
    simp only [sub_mul, mul_sub]
    abel

/-- The difference quotient of the truncated exponential. -/
noncomputable def nexpDiff (M : ℕ) (a b : A) (t : ℂ) : A :=
  ∑ n ∈ range M, ((n.factorial : ℂ)⁻¹) • ∑ i ∈ range n, (a + t • b) ^ i * b * a ^ (n - 1 - i)

theorem nexp_add_smul_sub (M : ℕ) (a b : A) (t : ℂ) :
    nexp M (a + t • b) - nexp M a = t • nexpDiff M a b t := by
  have hxy : a + t • b - a = t • b := by abel
  unfold nexp nexpDiff
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← smul_sub, pow_sub_pow_eq_sum, hxy]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul,
    mul_comm ((n.factorial : ℂ)⁻¹) t]

end PositiveSplitting.UN
