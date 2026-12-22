/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-!
# Coefficients of a polynomial map from its values at `1, …, D + 1`

If `μ ↦ ∑_{e ≤ D} μ^e c_e` takes values in a subspace `V` at the `D + 1` integers `1, …, D + 1`,
every coefficient `c_e` lies in `V` (the Vandermonde matrix of distinct nodes is invertible).
-/

namespace PositiveSplitting.UN

open Finset

theorem coeff_mem_of_values_mem {E : Type*} [AddCommGroup E] [Module ℂ E] (V : Submodule ℂ E)
    (D : ℕ) (c : ℕ → E)
    (h : ∀ μ : ℕ, 1 ≤ μ → μ ≤ D + 1 → ∑ e ∈ range (D + 1), ((μ : ℂ) ^ e) • c e ∈ V)
    (e : ℕ) (he : e ≤ D) : c e ∈ V := by
  -- the nodes 1, …, D + 1 and their Vandermonde matrix
  let v : Fin (D + 1) → ℂ := fun i => ((i : ℕ) : ℂ) + 1
  have hinj : Function.Injective v := by
    intro i j hij
    have hij' : ((i : ℕ) : ℂ) + 1 = ((j : ℕ) : ℂ) + 1 := hij
    have h1 : ((i : ℕ) : ℂ) = ((j : ℕ) : ℂ) := add_right_cancel hij'
    exact Fin.ext (by exact_mod_cast h1)
  have hdet : IsUnit (Matrix.vandermonde v).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
  have hinv : (Matrix.vandermonde v)⁻¹ * Matrix.vandermonde v = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  -- each row of the matrix is the evaluation at a node 1, …, D + 1
  have hmem : ∀ i : Fin (D + 1),
      ∑ j : Fin (D + 1), (Matrix.vandermonde v i j) • c (j : ℕ) ∈ V := by
    intro i
    have hh := h ((i : ℕ) + 1) (by omega) (by have := i.isLt; omega)
    have hsum : ∑ j : Fin (D + 1), ((((i : ℕ) + 1 : ℕ) : ℂ) ^ (j : ℕ)) • c (j : ℕ)
        = ∑ x ∈ range (D + 1), ((((i : ℕ) + 1 : ℕ) : ℂ) ^ x) • c x :=
      Fin.sum_univ_eq_sum_range (fun x => ((((i : ℕ) + 1 : ℕ) : ℂ) ^ x) • c x) (D + 1)
    have hrow : ∀ j : Fin (D + 1), Matrix.vandermonde v i j = ((((i : ℕ) + 1 : ℕ) : ℂ)) ^ (j : ℕ) := by
      intro j
      rw [Matrix.vandermonde_apply]
      simp [v]
    simp only [hrow]
    rw [hsum]
    exact hh
  -- the coefficient c e is the combination of the rows of the inverse matrix
  obtain ⟨e', rfl⟩ : ∃ e' : Fin (D + 1), (e' : ℕ) = e := ⟨⟨e, by omega⟩, rfl⟩
  have hc : ∀ j : Fin (D + 1),
      ∑ i : Fin (D + 1), (Matrix.vandermonde v)⁻¹ e' i * Matrix.vandermonde v i j
        = if e' = j then 1 else 0 := by
    intro j
    have h2 : ((Matrix.vandermonde v)⁻¹ * Matrix.vandermonde v) e' j
        = (1 : Matrix (Fin (D + 1)) (Fin (D + 1)) ℂ) e' j := by
      rw [hinv]
    rw [Matrix.mul_apply, Matrix.one_apply] at h2
    exact h2
  have hid : ∑ i : Fin (D + 1), ((Matrix.vandermonde v)⁻¹ e' i) •
      (∑ j : Fin (D + 1), (Matrix.vandermonde v i j) • c (j : ℕ)) = c (e' : ℕ) := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hc, ite_smul, zero_smul, one_smul]
    simp
  rw [← hid]
  exact Submodule.sum_mem V (fun i _ => Submodule.smul_mem V _ (hmem i))

end PositiveSplitting.UN
