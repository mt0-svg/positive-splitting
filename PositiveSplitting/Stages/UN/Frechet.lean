/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.NilExp
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Normed.Algebra.Basic

@[expose] public section

/-!
# Fréchet derivatives of the truncated exponential and logarithm

In a normed `ℂ`-algebra: the derivative of `nexp M` at `x` is
`h ↦ ∑_{q < M-1} (1/(q+1)!) ∑_{i+j=q} x^i h x^j`, and the derivative of `nlog M` at `1` is the
identity when `M ≥ 2`.
-/

namespace PositiveSplitting.UN

open Finset
open scoped RightActions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

theorem frechet_opId_apply (x y h : 𝔸) :
    (x •> ContinuousLinearMap.id ℂ 𝔸 <• y) h = x * h * y := by
  simp [smul_eq_mul]

theorem frechet_pow_apply (x : 𝔸) (n : ℕ) (h : 𝔸) :
    (∑ i ∈ range n, x ^ (n.pred - i) •> ContinuousLinearMap.id ℂ 𝔸 <• x ^ i) h =
      ∑ i ∈ range n, x ^ (n.pred - i) * h * x ^ i := by
  rw [_root_.sum_apply]
  exact sum_congr rfl fun i _ => frechet_opId_apply _ _ _

omit [NormedAlgebra ℂ 𝔸] in
theorem frechet_sum_range_eq_antidiagonal (x h : 𝔸) (i : ℕ) :
    ∑ j ∈ range (i + 1), x ^ (i - j) * h * x ^ j =
      ∑ p ∈ antidiagonal i, x ^ p.1 * h * x ^ p.2 := by
  refine Eq.trans ?_
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => x ^ a * h * x ^ b) i).symm
  refine Eq.trans ?_ (Finset.sum_range_reflect (fun k => x ^ k * h * x ^ (i - k)) (i + 1))
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self (show j ≤ i by omega)]

theorem hasFDerivAt_nexp (M : ℕ) (x : 𝔸) :
    ∃ L : 𝔸 →L[ℂ] 𝔸, HasFDerivAt (nexp M) L x ∧ ∀ h : 𝔸,
      L h = ∑ q ∈ range (M - 1), (((q + 1).factorial : ℂ)⁻¹) •
        ∑ p ∈ antidiagonal q, x ^ p.1 * h * x ^ p.2 := by
  have hd : HasFDerivAt (fun u : 𝔸 => ∑ n ∈ range M, ((n.factorial : ℂ)⁻¹) • u ^ n)
      (∑ n ∈ range M, ((n.factorial : ℂ)⁻¹) •
        ∑ i ∈ range n, x ^ (n.pred - i) •> ContinuousLinearMap.id ℂ 𝔸 <• x ^ i) x :=
    HasFDerivAt.fun_sum fun n _ =>
      (hasFDerivAt_pow' (𝕜 := ℂ) (x := x) n).fun_const_smul ((n.factorial : ℂ)⁻¹)
  refine ⟨_, hd, fun h => ?_⟩
  rw [_root_.sum_apply]
  simp only [smul_apply, frechet_pow_apply]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
  rw [Finset.sum_range_succ', Nat.add_sub_cancel]
  simp only [Nat.pred_eq_sub_one, Nat.add_sub_cancel, sum_range_zero, smul_zero, add_zero]
  refine sum_congr rfl fun q _ => ?_
  rw [frechet_sum_range_eq_antidiagonal]

theorem frechet_hasFDerivAt_sub_one_pow (n : ℕ) :
    HasFDerivAt (fun g : 𝔸 => (g - 1) ^ n)
      (∑ i ∈ range n, (1 - 1 : 𝔸) ^ (n.pred - i) •> ContinuousLinearMap.id ℂ 𝔸 <• (1 - 1 : 𝔸) ^ i)
      1 := by
  have h1 : HasFDerivAt (fun g : 𝔸 => g - 1) (ContinuousLinearMap.id ℂ 𝔸) 1 :=
    (hasFDerivAt_id (1 : 𝔸)).sub_const 1
  exact h1.fun_pow' n

theorem frechet_pow_sub_one_apply_ne {n : ℕ} (hn : n ≠ 1) (h : 𝔸) :
    (∑ i ∈ range n, (1 - 1 : 𝔸) ^ (n.pred - i) •> ContinuousLinearMap.id ℂ 𝔸 <• (1 - 1 : 𝔸) ^ i)
      h = 0 := by
  rw [frechet_pow_apply, sub_self]
  refine sum_eq_zero fun i hi => ?_
  rw [mem_range] at hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have h1 : n - 1 ≠ 0 := by omega
    simp [Nat.pred_eq_sub_one, zero_pow h1]
  · simp [zero_pow (show i ≠ 0 by omega)]

theorem frechet_pow_sub_one_apply_one (h : 𝔸) :
    (∑ i ∈ range 1, (1 - 1 : 𝔸) ^ ((1 : ℕ).pred - i) •> ContinuousLinearMap.id ℂ 𝔸 <• (1 - 1 : 𝔸) ^ i)
      h = h := by
  simp [Nat.pred_eq_sub_one]

theorem hasFDerivAt_nlog_one {M : ℕ} (hM : 2 ≤ M) :
    HasFDerivAt (nlog M : 𝔸 → 𝔸) (ContinuousLinearMap.id ℂ 𝔸) 1 := by
  have hd : HasFDerivAt
      (fun g : 𝔸 => ∑ n ∈ range M, (PowerSeries.coeff n (PowerSeries.log ℂ)) • (g - 1) ^ n)
      (∑ n ∈ range M, (PowerSeries.coeff n (PowerSeries.log ℂ)) •
        ∑ i ∈ range n, (1 - 1 : 𝔸) ^ (n.pred - i) •> ContinuousLinearMap.id ℂ 𝔸 <• (1 - 1 : 𝔸) ^ i)
      1 :=
    HasFDerivAt.fun_sum fun n _ =>
      (frechet_hasFDerivAt_sub_one_pow n).fun_const_smul (PowerSeries.coeff n (PowerSeries.log ℂ))
  refine hd.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun h => ?_
  rw [_root_.sum_apply, Finset.sum_eq_single 1]
  · rw [smul_apply, frechet_pow_sub_one_apply_one, PowerSeries.coeff_one_log,
      one_smul, ContinuousLinearMap.id_apply]
  · intro b _ hb
    rw [smul_apply, frechet_pow_sub_one_apply_ne hb, smul_zero]
  · intro h1
    exact (h1 (mem_range.2 (by omega))).elim

end PositiveSplitting.UN
