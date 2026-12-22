/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Part1.Subst
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

/-!
# Sums over the roots of unity

`omega K = exp (2 π i / K)`. For `0 < d < K`, `∑_{j < K} ω ^ (j d) = 0` (`sum_omega_pow`); hence
for a polynomial function of degree `D < K`, `∑_{j < K} f (λ ω ^ j) = K • f 0`
(`IsPolyFn.sum_roots`): the sum over the roots of unity of the induction step.
-/

namespace PositiveSplitting

open Finset

variable {k N : ℕ}

/-- `ω = exp (2 π i / K)`. -/
noncomputable def omega (K : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / K)

theorem omega_isPrimitiveRoot {K : ℕ} (hK : K ≠ 0) : IsPrimitiveRoot (omega K) K :=
  Complex.isPrimitiveRoot_exp K hK

theorem sum_omega_pow {K d : ℕ} (hd : 0 < d) (hdK : d < K) :
    ∑ j ∈ range K, (omega K ^ d) ^ j = 0 := by
  have hp := omega_isPrimitiveRoot (show K ≠ 0 by omega)
  have hne : omega K ^ d ≠ 1 := hp.pow_ne_one_of_pos_of_lt hd.ne' hdK
  rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow, sub_self, zero_div]

theorem IsPolyFn.sum_roots {f : ℂ → TA k N} {D K : ℕ} (hf : IsPolyFn f D) (hDK : D < K)
    (t : ℂ) : ∑ j ∈ range K, f (t * omega K ^ j) = (K : ℂ) • f 0 := by
  obtain ⟨c, hc0, hc⟩ := hf.eval_zero
  rw [← hc0]
  simp_rw [hc]
  rw [sum_comm]
  simp_rw [← sum_smul]
  rw [sum_eq_single 0]
  · simp [hc0]
  · intro e he he0
    have : ∑ j ∈ range K, (t * omega K ^ j) ^ e = t ^ e * ∑ j ∈ range K, (omega K ^ e) ^ j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j e]
    rw [this, sum_omega_pow (Nat.pos_of_ne_zero he0) (by rw [mem_range] at he; omega), mul_zero,
      zero_smul]
  · intro h; simp at h

end PositiveSplitting
