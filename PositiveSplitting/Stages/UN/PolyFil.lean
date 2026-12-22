/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.Filt
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

/-!
# The coefficientwise filtration of `A[t]`

For a filtration `𝓕 : NilFil A M` of a `ℂ`-algebra `A` (not necessarily commutative), the
polynomials whose coefficients all lie in `𝓕.F d` form the filtration `𝓕.poly` of `A[t]`; the
formal derivative and the constants `C a` respect it.
-/

namespace PositiveSplitting.UN

open Polynomial Finset

variable {A : Type*} [Ring A] [Algebra ℂ A] {M : ℕ}

/-- The polynomials with every coefficient in `𝓕.F d`. -/
noncomputable def polyF (𝓕 : NilFil A M) (d : ℕ) : Submodule ℂ (Polynomial A) where
  carrier := {p | ∀ i, p.coeff i ∈ 𝓕.F d}
  add_mem' := by
    intro p q hp hq i
    have hp' : ∀ i, p.coeff i ∈ 𝓕.F d := hp
    have hq' : ∀ i, q.coeff i ∈ 𝓕.F d := hq
    rw [Polynomial.coeff_add]
    exact Submodule.add_mem _ (hp' i) (hq' i)
  zero_mem' := by
    intro i
    rw [Polynomial.coeff_zero]
    exact Submodule.zero_mem _
  smul_mem' := by
    intro c p hp i
    have hp' : ∀ i, p.coeff i ∈ 𝓕.F d := hp
    rw [Polynomial.coeff_smul]
    exact Submodule.smul_mem _ c (hp' i)

theorem mem_polyF (𝓕 : NilFil A M) (d : ℕ) (p : Polynomial A) :
    p ∈ polyF 𝓕 d ↔ ∀ i, p.coeff i ∈ 𝓕.F d :=
  Iff.rfl

/-- The coefficientwise filtration of `A[t]`. -/
noncomputable def NilFil.poly (𝓕 : NilFil A M) : NilFil (Polynomial A) M where
  F := polyF 𝓕
  mem_zero := by
    intro x
    rw [mem_polyF]
    intro i
    exact 𝓕.mem_zero _
  anti := by
    intro d e h p hp
    rw [mem_polyF] at hp ⊢
    intro i
    exact 𝓕.anti h (hp i)
  mul_mem := by
    intro d e x y hx hy
    rw [mem_polyF] at hx hy ⊢
    intro i
    rw [Polynomial.coeff_mul]
    apply Submodule.sum_mem
    intro k _
    exact 𝓕.mul_mem (hx k.1) (hy k.2)
  eq_zero := by
    intro x hx
    apply Polynomial.ext
    intro i
    rw [mem_polyF] at hx
    rw [Polynomial.coeff_zero]
    exact 𝓕.eq_zero (hx i)

theorem NilFil.poly_F (𝓕 : NilFil A M) (d : ℕ) : 𝓕.poly.F d = polyF 𝓕 d := rfl

theorem C_mem_polyF (𝓕 : NilFil A M) {d : ℕ} {a : A} (ha : a ∈ 𝓕.F d) : C a ∈ polyF 𝓕 d := by
  rw [mem_polyF]
  intro i
  rw [Polynomial.coeff_C]
  split_ifs
  · exact ha
  · exact Submodule.zero_mem _

theorem C_mul_X_mem_polyF (𝓕 : NilFil A M) {d : ℕ} {a : A} (ha : a ∈ 𝓕.F d) :
    C a * X ∈ polyF 𝓕 d := by
  rw [mem_polyF]
  intro i
  rw [Polynomial.coeff_C_mul_X]
  split_ifs
  · exact ha
  · exact Submodule.zero_mem _

theorem derivative_mem_polyF (𝓕 : NilFil A M) {d : ℕ} {p : Polynomial A} (hp : p ∈ polyF 𝓕 d) :
    derivative p ∈ polyF 𝓕 d := by
  rw [mem_polyF] at hp ⊢
  intro n
  rw [Polynomial.coeff_derivative, ← Nat.cast_add_one, ← nsmul_eq_mul']
  exact nsmul_mem (hp (n + 1)) (n + 1)

end PositiveSplitting.UN
