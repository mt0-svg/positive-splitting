/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.Deriv

@[expose] public section

/-!
# Identity (i) summed: the derivative of the exponential as `Φ(ad x)(h) exp x`

For `x, h` in the step `1` of a filtration `𝓕 : NilFil A M`,
`∑_{q < M-1} (1/(q+1)!) ∑_{i+j=q} x^i h x^j = Φ(ad x)(h) · nexp M x`.
-/

namespace PositiveSplitting.UN

open Finset

variable {A : Type*} [Ring A] [Algebra ℂ A] {M : ℕ}

theorem NilFil.sum_antidiag_eq_dexpOp (𝓕 : NilFil A M) {x h : A} (hx : x ∈ 𝓕.F 1)
    (hh : h ∈ 𝓕.F 1) :
    ∑ q ∈ range (M - 1), (((q + 1).factorial : ℂ)⁻¹) • ∑ p ∈ antidiagonal q, x ^ p.1 * h * x ^ p.2 =
      dexpOp M x h * nexp M x := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp [nexp, dexpOp]
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  -- the left side term by term, by identity (i)
  have hL : ∑ q ∈ range K, (((q + 1).factorial : ℂ)⁻¹) • ∑ p ∈ antidiagonal q,
      x ^ p.1 * h * x ^ p.2 = ∑ q ∈ range K, ∑ p ∈ antidiagonal q,
        (((p.1 + 1).factorial : ℂ) * (p.2.factorial : ℂ))⁻¹ • ((ad x ^ p.1) h * x ^ p.2) := by
    refine sum_congr rfl fun q _ => ?_
    rw [smul_sum]
    exact ident_deg_apply x h q
  -- the right side as a double sum
  have hR : dexpOp (K + 1) x h * nexp (K + 1) x = ∑ n ∈ range (K + 1), ∑ m ∈ range (K + 1),
      (((n + 1).factorial : ℂ) * (m.factorial : ℂ))⁻¹ • ((ad x ^ n) h * x ^ m) := by
    rw [dexpOp, nexp, sum_mul_sum]
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    rw [smul_mul_smul_comm, mul_inv]
  rw [hL, hR]
  refine sum_antidiagonal_eq_sum_range_range
    (fun n m => (((n + 1).factorial : ℂ) * (m.factorial : ℂ))⁻¹ •
      ((ad x ^ n) h * x ^ m)) (Nat.le_succ K) fun n m hnm => ?_
  have h1 := 𝓕.ad_pow_mem hx hh n
  have h2 := 𝓕.mul_mem h1 (𝓕.pow_mem hx m)
  rw [𝓕.eq_zero_of_le (by omega) h2, smul_zero]

end PositiveSplitting.UN
