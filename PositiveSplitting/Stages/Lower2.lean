/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Core
public import PositiveSplitting.Stages.Zigzag
public import PositiveSplitting.Stages.Pw
public import PositiveSplitting.Stages.L2Fun
public import PositiveSplitting.Stages.Moments
public import PositiveSplitting.Stages.L2Arith

@[expose] public section

/-!
# Theorem 6.1(ii) in the real coordinates of the staircase

Section 6 of the paper. The staircase of `M = 2 s` segments, `c_m = x_m (1 + i τ_m)`, satisfies
the five order 3 conditions; here they enter as `rh x M = 2`, `dr x M = 0`, `di x τ M = 0`, the real
part of `∫ D^2 dU = 0` (`hQ`, as in `Stages.lower_core`) and the imaginary parts of `∫ D dU = 0`
(`hI`) and `∫ U D dU = 0` (`hJ`), segment by segment.

`lower_two_core`: with `T = ε`, `K = T + √(1 + T^2)`,
`1.29713 (1 - 13.2727 K T - 4.1144 T^2) / (K T) ≤ (M - 1) / 2`.

Proof: `a = √P`, `b = √R` with `P ≤ K^2 R` (`cross_bound`) and `P ≥ 2/(3 (M - 1)^2)` (`zigzag_lower`);
`f = Im D` as a function of `ρ` (`Stages.pw`, slopes `sg m * τ m`), whose integrals `∫ f^2 = R`,
`∫ f = ε0`, `∫ ρ f = ε1` are the segment sums (`integral_pw_mul`); the moment errors are bounded by
`moment0_bound`, `moment1_bound`; `l2_function_bound` (Rayleigh, projection, Minkowski) bounds `b`;
`l2_arith` concludes.
-/

namespace PositiveSplitting.Stages

open Finset Set MeasureTheory intervalIntegral

theorem lower_two_core (M : ℕ) (hM : 2 ≤ M) (x τ : ℕ → ℝ) (T : ℝ) (hT : 0 < T)
    (hx : ∀ m < M, 0 < x m) (hτ : ∀ m < M, |τ m| ≤ T) (hsum : rh x M = 2) (hdr : dr x M = 0)
    (hdi : di x τ M = 0)
    (hQ : ∑ m ∈ range M, (segP x m - segR x τ m - 2 * τ m * segC x τ m) = 0)
    (hI : ∑ m ∈ range M, (segI (x m) (di x τ m) (sg m * τ m) 1 0 +
      τ m * segI (x m) (dr x m) (sg m) 1 0) = 0)
    (hJ : ∑ m ∈ range M, (segI (x m) (rh x m) 1 (di x τ m) (sg m * τ m) +
      (segI (x m) (vi x τ m) (τ m) (dr x m) (sg m) +
        τ m * segI (x m) (rh x m) 1 (dr x m) (sg m) -
        τ m * segI (x m) (vi x τ m) (τ m) (di x τ m) (sg m * τ m))) = 0) :
    129713 / 100000 * (1 - 132727 / 10000 * (T + Real.sqrt (1 + T ^ 2)) * T -
      41144 / 10000 * T ^ 2) / ((T + Real.sqrt (1 + T ^ 2)) * T) ≤ ((M : ℝ) - 1) / 2 := by
  have hK0 : 0 < T + Real.sqrt (1 + T ^ 2) := by positivity
  have hP := zigzag_lower M hM x hx hsum hdr
  have hPR := cross_bound M x τ T hT hx hτ hQ
  set K := T + Real.sqrt (1 + T ^ 2) with hK
  set P := ∑ m ∈ range M, segP x m with hPdef
  set R := ∑ m ∈ range M, segR x τ m with hRdef
  -- `f = Im D` along `ρ`
  obtain ⟨sl, hslm⟩ : ∃ sl : ℕ → ℝ, ∀ m, sl m = sg m * τ m := ⟨fun m => sg m * τ m, fun _ => rfl⟩
  simp only [← hslm] at hI hJ
  have hpwv : ∀ j, pwv x sl j = di x τ j := by
    intro j
    unfold pwv di
    exact sum_congr rfl fun m _ => by rw [hslm]; ring
  have hsl : ∀ m < M, |sl m| ≤ T := by
    intro m hm
    rw [hslm, abs_mul, abs_sg, one_mul]
    exact hτ m hm
  have hfd : ∀ ρ ∈ Ioo (0 : ℝ) 2, HasDerivWithinAt (pw x sl M) (pwd x sl M ρ) (Ioi ρ) ρ :=
    fun ρ _ => hasDerivWithinAt_pw x sl M hx ρ
  have hf0 : pw x sl M 0 = 0 := pw_zero x sl M hx
  have hf2 : pw x sl M 2 = 0 := by rw [← hsum, pw_end x sl M hx, hpwv, hdi]
  -- the integrals of `f` as segment sums
  have I0 : ∫ ρ in (0 : ℝ)..2, pw x sl M ρ =
      ∑ j ∈ range M, segI (x j) (di x τ j) (sl j) 1 0 := by
    have h := integral_pw_mul x sl M hx (fun _ => 1) continuous_const (fun _ => 1) (fun _ => 0)
      (fun j _ ρ _ => by ring)
    simp only [mul_one, hsum, hpwv] at h
    exact h
  have I1 : ∫ ρ in (0 : ℝ)..2, ρ * pw x sl M ρ =
      ∑ j ∈ range M, segI (x j) (rh x j) 1 (di x τ j) (sl j) := by
    have h := integral_pw_mul x sl M hx (fun ρ => ρ) continuous_id (fun j => rh x j) (fun _ => 1)
      (fun j _ ρ _ => by ring)
    rw [hsum] at h
    rw [show (∫ ρ in (0 : ℝ)..2, ρ * pw x sl M ρ) = ∫ ρ in (0 : ℝ)..2, pw x sl M ρ * ρ from
      integral_congr fun ρ _ => by ring, h]
    exact sum_congr rfl fun j _ => by rw [hpwv]; unfold segI; ring
  have I2 : ∫ ρ in (0 : ℝ)..2, pw x sl M ρ ^ 2 = R := by
    have h := integral_pw_mul x sl M hx (pw x sl M) (continuous_pw x sl M) (fun j => di x τ j) sl
      (fun j hj ρ hρ => by rw [pw_on_seg x sl M hx j hj ρ hρ, hpwv])
    rw [hsum] at h
    rw [show (∫ ρ in (0 : ℝ)..2, pw x sl M ρ ^ 2) = ∫ ρ in (0 : ℝ)..2, pw x sl M ρ * pw x sl M ρ
      from integral_congr fun ρ _ => by ring, h, hRdef]
    exact sum_congr rfl fun j _ => by rw [hpwv, segR_eq_segI, hslm]
  -- the moment errors
  set ε0 := ∫ ρ in (0 : ℝ)..2, pw x sl M ρ with hε0
  set ε1 := ∫ ρ in (0 : ℝ)..2, ρ * pw x sl M ρ with hε1
  have he0 : |ε0| ≤ T * Real.sqrt 2 * Real.sqrt P := by
    have h := moment0_bound M x τ T hT.le hx hτ hsum
    rw [sum_add_distrib, add_eq_zero_iff_eq_neg] at hI
    rw [I0, hI, abs_neg]
    exact h
  have he1 : |ε1| ≤ Real.sqrt (8 / 3) * T * (2 * Real.sqrt P + T * Real.sqrt R) := by
    have h := moment1_bound M x τ T hT.le hx hτ hsum
    rw [sum_add_distrib, add_eq_zero_iff_eq_neg] at hJ
    rw [I1, hJ, abs_neg]
    simpa only [← hslm] using h
  -- the bound on `b = ||f||`
  have hF := l2_function_bound (pw x sl M) (pwd x sl M) T hT.le (continuous_pw x sl M) hfd
    (measurable_pwd x sl M) (abs_pwd_le x sl M hx T hT.le hsl) hf0 hf2 ε0 ε1 rfl rfl
  rw [I2, show yR = 4493392 / 1000000 from rfl] at hF
  have hα : |3 / 4 * ε0| = 3 / 4 * |ε0| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  have hβ : |15 / 4 * (ε1 - ε0)| ≤ 15 / 4 * (|ε1| + |ε0|) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4)]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
  rw [hα] at hF
  have k1 := mul_le_mul_of_nonneg_right hβ (Real.sqrt_nonneg (8 / 5))
  have k2 := mul_le_mul_of_nonneg_right hβ (Real.sqrt_nonneg (16 / 105))
  have hmain : Real.sqrt R ≤ (Real.sqrt 2 * T + 3 / 4 * |ε0| * Real.sqrt (8 / 3) +
      15 / 4 * (|ε1| + |ε0|) * Real.sqrt (8 / 5)) / (4493392 / 1000000) +
      3 / 4 * |ε0| * Real.sqrt (16 / 15) + 15 / 4 * (|ε1| + |ε0|) * Real.sqrt (16 / 105) := by
    have k3 : (Real.sqrt 2 * T + 3 / 4 * |ε0| * Real.sqrt (8 / 3) +
        |15 / 4 * (ε1 - ε0)| * Real.sqrt (8 / 5)) / (4493392 / 1000000) ≤
        (Real.sqrt 2 * T + 3 / 4 * |ε0| * Real.sqrt (8 / 3) +
        15 / 4 * (|ε1| + |ε0|) * Real.sqrt (8 / 5)) / (4493392 / 1000000) :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    linarith
  -- `a = √P`, `b = √R`
  have hR0 : 0 ≤ R := sum_nonneg fun m hm => by
    rw [segR_eq_segI]; exact segI_self_nonneg _ _ _ (hx m (mem_range.1 hm)).le
  have hz : 2 / (3 * ((M : ℝ) - 1) ^ 2) ≤ Real.sqrt P ^ 2 := by
    rw [Real.sq_sqrt (le_trans (by positivity) hP)]
    exact hP
  have hab : Real.sqrt P ≤ K * Real.sqrt R := by
    calc Real.sqrt P ≤ Real.sqrt (K ^ 2 * R) := Real.sqrt_le_sqrt hPR
      _ = K * Real.sqrt R := by rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK0.le]
  have hM1 : (1 : ℝ) < M := by exact_mod_cast hM
  exact l2_arith M T K (Real.sqrt P) (Real.sqrt R) |ε0| |ε1| hM1 hT hK0 (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (abs_nonneg _) (abs_nonneg _) hz hab he0 he1 hmain

end PositiveSplitting.Stages
