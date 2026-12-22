/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.Ad
public import PositiveSplitting.Stages.UN.Ident
public import PositiveSplitting.Stages.UN.PolyFil
public import PositiveSplitting.Stages.UN.Reindex

@[expose] public section

/-!
# The derivative of the exponential along a polynomial curve

For `u` in the step `1` of the coefficientwise filtration of `A[t]`,
`(exp u)' = (∑_n (ad u)^n u' / (n+1)!) exp u` (`NilFil.derivative_nexp`), from identity (i)
(`ident_deg_apply`) and the noncommutative derivative of powers (`derivative_pow_nc`).
-/

namespace PositiveSplitting.UN

open Finset Polynomial

variable {A : Type*} [Ring A] [Algebra ℂ A] {M : ℕ}

/-- `Φ(ad u) v = ∑_{n<M} (ad u)^n v / (n+1)!`. -/
noncomputable def dexpOp (M : ℕ) (u v : A) : A :=
  ∑ n ∈ range M, (((n + 1).factorial : ℂ)⁻¹) • (ad u ^ n) v

theorem derivative_nexp (𝓕 : NilFil A M) {u : Polynomial A} (hu : u ∈ polyF 𝓕 1) :
    derivative (nexp M u) = dexpOp M u (derivative u) * nexp M u := by
  have hu' : u ∈ 𝓕.poly.F 1 := hu
  have hdu : derivative u ∈ 𝓕.poly.F 1 := derivative_mem_polyF 𝓕 hu
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp [nexp, dexpOp]
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
  -- the left side as a sum over antidiagonals
  have hL : derivative (nexp (K + 1) u) = ∑ q ∈ range K, ∑ p ∈ antidiagonal q,
      (((p.1 + 1).factorial : ℂ) * (p.2.factorial : ℂ))⁻¹ •
        ((ad u ^ p.1) (derivative u) * u ^ p.2) := by
    rw [nexp, map_sum, sum_range_succ']
    simp only [pow_zero, derivative_smul, derivative_one, smul_zero, add_zero]
    refine sum_congr rfl fun q _ => ?_
    rw [derivative_pow_nc, smul_sum]
    exact ident_deg_apply u (derivative u) q
  -- the right side as a double sum
  have hR : dexpOp (K + 1) u (derivative u) * nexp (K + 1) u = ∑ n ∈ range (K + 1),
      ∑ m ∈ range (K + 1), (((n + 1).factorial : ℂ) * (m.factorial : ℂ))⁻¹ •
        ((ad u ^ n) (derivative u) * u ^ m) := by
    rw [dexpOp, nexp, sum_mul_sum]
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    rw [smul_mul_smul_comm, mul_inv]
  rw [hL, hR]
  refine sum_antidiagonal_eq_sum_range_range
    (fun n m => (((n + 1).factorial : ℂ) * (m.factorial : ℂ))⁻¹ •
      ((ad u ^ n) (derivative u) * u ^ m)) (Nat.le_succ K) fun n m hnm => ?_
  have h1 := 𝓕.poly.ad_pow_mem hu' hdu n
  have h2 := 𝓕.poly.mul_mem h1 (𝓕.poly.pow_mem hu' m)
  rw [𝓕.poly.eq_zero_of_le (by omega) h2, smul_zero]

end PositiveSplitting.UN
