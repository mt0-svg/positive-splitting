/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Identity (i): the derivative of the exponential along a curve, as an operator identity

For commuting `L, B` in a `ℂ`-algebra and every degree `d`,
`∑_{i+j=d} L^i B^j / (d+1)! = ∑_{n+m=d} (L - B)^n B^m / ((n+1)! m!)` (`ident_deg`), by the hockey
stick sum `sum_antidiagonal_add_pow_mul` (no polynomial ring, no cancellation of `L - B`). At
`L = u ⬝`, `B = ⬝ u` it reads
`∑_{i+j=d} u^i v u^j / (d+1)! = ∑_{n+m=d} (ad u)^n v ⬝ u^m / ((n+1)! m!)` (`ident_deg_apply`).
`derivative_pow_nc`: the formal derivative of a power over a noncommutative ring.
-/

namespace PositiveSplitting.UN

open Finset

/-- Hockey stick, operator form: `∑_{i+j=d} (D+B)^i B^j = ∑_{i+j=d} C(d+1,i+1) D^i B^j`. -/
theorem sum_antidiagonal_add_pow_mul {R : Type*} [Ring R] {D B : R} (h : Commute D B) (d : ℕ) :
    ∑ p ∈ antidiagonal d, (D + B) ^ p.1 * B ^ p.2 =
      ∑ p ∈ antidiagonal d, ((d + 1).choose (p.1 + 1) : R) * (D ^ p.1 * B ^ p.2) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpas : ∀ p ∈ antidiagonal (d + 1),
        (((d + 1 + 1).choose (p.1 + 1) : ℕ) : R) * (D ^ p.1 * B ^ p.2) =
          ((d + 1).choose p.1 : R) * (D ^ p.1 * B ^ p.2) +
            ((d + 1).choose (p.1 + 1) : R) * (D ^ p.1 * B ^ p.2) := by
      intro p _
      rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
    rw [sum_congr rfl hpas, sum_add_distrib]
    have h1 : ∑ p ∈ antidiagonal (d + 1), ((d + 1).choose p.1 : R) * (D ^ p.1 * B ^ p.2) =
        (D + B) ^ (d + 1) := by
      rw [h.add_pow']
      refine sum_congr rfl fun p _ => ?_
      rw [nsmul_eq_mul]
    have h2 : ∑ p ∈ antidiagonal (d + 1), ((d + 1).choose (p.1 + 1) : R) * (D ^ p.1 * B ^ p.2) =
        (∑ p ∈ antidiagonal d, ((d + 1).choose (p.1 + 1) : R) * (D ^ p.1 * B ^ p.2)) * B := by
      rw [Nat.sum_antidiagonal_succ', Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_add,
        sum_mul]
      refine sum_congr rfl fun p _ => ?_
      simp only [pow_succ, mul_assoc]
    rw [h1, h2, ← ih, Nat.sum_antidiagonal_succ', sum_mul, pow_zero, mul_one]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [pow_succ, mul_assoc]

/-- Identity (i), degree `d`, between commuting `L, B` of a `ℂ`-algebra:
`∑_{i+j=d} L^i B^j / (d+1)! = ∑_{n+m=d} (L - B)^n B^m / ((n+1)! m!)`. -/
theorem ident_deg {E : Type*} [Ring E] [Algebra ℂ E] {L B : E} (h : Commute L B) (d : ℕ) :
    ∑ p ∈ antidiagonal d, ((d + 1).factorial : ℂ)⁻¹ • (L ^ p.1 * B ^ p.2) =
      ∑ p ∈ antidiagonal d,
        (((p.1 + 1).factorial : ℂ) * (p.2.factorial : ℂ))⁻¹ • ((L - B) ^ p.1 * B ^ p.2) := by
  have hD : Commute (L - B) B := h.sub_left (Commute.refl B)
  have key := sum_antidiagonal_add_pow_mul hD d
  rw [sub_add_cancel] at key
  rw [← smul_sum, key, smul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rw [← Nat.cast_comm, ← nsmul_eq_mul, smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have hf := Nat.add_choose_mul_factorial_mul_factorial (p.1 + 1) p.2
  rw [← Nat.choose_symm_add, show p.1 + 1 + p.2 = d + 1 by omega] at hf
  have hne : ((d + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (d + 1).factorial_ne_zero
  have hne1 : ((p.1 + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (p.1 + 1).factorial_ne_zero
  have hne2 : (p.2.factorial : ℂ) ≠ 0 := by exact_mod_cast p.2.factorial_ne_zero
  have hne3 : ((d + 1).choose (p.1 + 1) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rw [← hf]
  push_cast
  field_simp

/-- The operator form at `u`: left and right multiplications commute. -/
theorem ident_deg_apply {A : Type*} [Ring A] [Algebra ℂ A] (u v : A) (d : ℕ) :
    ∑ p ∈ antidiagonal d, ((d + 1).factorial : ℂ)⁻¹ • (u ^ p.1 * v * u ^ p.2) =
      ∑ p ∈ antidiagonal d, (((p.1 + 1).factorial : ℂ) * (p.2.factorial : ℂ))⁻¹ •
        (((LinearMap.mulLeft ℂ u - LinearMap.mulRight ℂ u) ^ p.1) v * u ^ p.2) := by
  have hc : Commute (LinearMap.mulLeft ℂ u) (LinearMap.mulRight ℂ u) :=
    LinearMap.commute_mulLeft_right u u
  have hD : Commute (LinearMap.mulLeft ℂ u - LinearMap.mulRight ℂ u) (LinearMap.mulRight ℂ u) :=
    hc.sub_left (Commute.refl _)
  have hid := ident_deg hc d
  have hsw : ∀ m n : ℕ, (LinearMap.mulLeft ℂ u - LinearMap.mulRight ℂ u) ^ m *
      LinearMap.mulRight ℂ u ^ n = LinearMap.mulRight ℂ u ^ n *
        (LinearMap.mulLeft ℂ u - LinearMap.mulRight ℂ u) ^ m := fun m n => (hD.pow_pow m n).eq
  simp_rw [hsw] at hid
  have := congrArg (fun T : Module.End ℂ A => T v) hid
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    LinearMap.pow_mulLeft, LinearMap.pow_mulRight, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply] at this
  convert this using 3 with p _ p _
  rw [mul_assoc]

/-- Noncommutative derivative of a power. -/
theorem derivative_pow_nc {A : Type*} [Semiring A] (f : Polynomial A) (n : ℕ) :
    Polynomial.derivative (f ^ (n + 1)) =
      ∑ p ∈ antidiagonal n, f ^ p.1 * Polynomial.derivative f * f ^ p.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Polynomial.derivative_mul, ih, Nat.sum_antidiagonal_succ, mul_sum]
    simp only [pow_zero, one_mul, pow_succ', mul_assoc]

end PositiveSplitting.UN
