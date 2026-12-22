/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Seg
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Steps (i) and (iii) of Theorem 6.1

Section 6 of the paper, in the closed forms of `Stages.Seg` (no integral).

* `seg_gram`: `u^2 P_m + 2 u v C_m + v^2 R_m = ∫ (u Re D + v Im D)^2 ≥ 0` on each segment.
* `cross_bound` (step (i)): if `Re Q = ∑ (P_m - R_m - 2 τ_m C_m) = 0` and `|τ_m| ≤ T`, then
  `P ≤ K^2 R` with `K = T + √(1 + T^2)` (Cauchy-Schwarz written as `2 K |C_m| ≤ P_m + K^2 R_m`).
* `excursion_upper` (step (iii)): `R ≤ (2/3) T^2`, since `Im D` vanishes at both ends of `[0, 2]`
  and has slope at most `T`: on each segment `|Im D| ≤ T min(ρ, 2 - ρ)` at the nodes, and
  `R_m ≤ T^2 (F(ρ_{m+1}) - F(ρ_m))` with `F` a primitive of `min(ρ, 2 - ρ)^2`.
-/

namespace PositiveSplitting.Stages

open Finset

noncomputable section

/-! ### Step (i) -/

theorem seg_gram (x τ : ℕ → ℝ) (m : ℕ) (u v : ℝ) (hx : 0 ≤ x m) :
    0 ≤ u ^ 2 * segP x m + 2 * u * v * segC x τ m + v ^ 2 * segR x τ m := by
  have h : u ^ 2 * segP x m + 2 * u * v * segC x τ m + v ^ 2 * segR x τ m =
      x m * (u * dr x m + v * di x τ m + sg m * (u + v * τ m) * x m / 2) ^ 2 +
        (u + v * τ m) ^ 2 * x m ^ 3 / 12 := by
    simp only [segP, segR, segC]
    linear_combination (-((u + v * τ m) ^ 2 * x m ^ 3 / 4)) * sg_sq m
  rw [h]
  positivity

theorem two_mul_abs_segC_le (x τ : ℕ → ℝ) (m : ℕ) (K : ℝ) (hx : 0 ≤ x m) :
    2 * K * |segC x τ m| ≤ segP x m + K ^ 2 * segR x τ m := by
  have h1 := seg_gram x τ m 1 K hx
  have h2 := seg_gram x τ m 1 (-K) hx
  rcases abs_cases (segC x τ m) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

theorem cross_bound (M : ℕ) (x τ : ℕ → ℝ) (T : ℝ) (hT : 0 < T) (hx : ∀ m < M, 0 < x m)
    (hτ : ∀ m < M, |τ m| ≤ T)
    (hQ : ∑ m ∈ range M, (segP x m - segR x τ m - 2 * τ m * segC x τ m) = 0) :
    ∑ m ∈ range M, segP x m ≤ (T + Real.sqrt (1 + T ^ 2)) ^ 2 * ∑ m ∈ range M, segR x τ m := by
  set K := T + Real.sqrt (1 + T ^ 2) with hKdef
  have hs : Real.sqrt (1 + T ^ 2) ^ 2 = 1 + T ^ 2 := Real.sq_sqrt (by positivity)
  have hspos : 0 < Real.sqrt (1 + T ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hK : 0 < K := by positivity
  have hK2 : K ^ 2 = 1 + 2 * T * K := by rw [hKdef]; nlinarith
  -- each cross term: `K * 2 τ C ≤ T (P + K^2 R)`
  have hterm : ∀ m ∈ range M,
      K * (2 * τ m * segC x τ m) ≤ T * (segP x m + K ^ 2 * segR x τ m) := by
    intro m hm
    have hm' := mem_range.1 hm
    have hb := two_mul_abs_segC_le x τ m K (hx m hm').le
    have hτm := hτ m hm'
    have h1 : τ m * segC x τ m ≤ T * |segC x τ m| := by
      calc τ m * segC x τ m ≤ |τ m * segC x τ m| := le_abs_self _
        _ = |τ m| * |segC x τ m| := abs_mul _ _
        _ ≤ T * |segC x τ m| := mul_le_mul_of_nonneg_right hτm (abs_nonneg _)
    nlinarith [abs_nonneg (segC x τ m)]
  have hsum := sum_le_sum hterm
  rw [← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum] at hsum
  rw [sum_sub_distrib, sum_sub_distrib] at hQ
  set P := ∑ m ∈ range M, segP x m
  set R := ∑ m ∈ range M, segR x τ m
  set C := ∑ m ∈ range M, 2 * τ m * segC x τ m
  have hKT : 0 < K - T := by rw [hKdef]; linarith
  have hC : C = P - R := by linarith
  rw [hC] at hsum
  -- `K (P - R) ≤ T (P + K^2 R)` and `K + T K^2 = K^2 (K - T)`
  have h5 : P * (K - T) ≤ R * (K + T * K ^ 2) := by linarith
  have e : K + T * K ^ 2 = K ^ 2 * (K - T) := by linear_combination (-K) * hK2
  rw [e, ← mul_assoc, mul_comm R] at h5
  exact le_of_mul_le_mul_right h5 hKT

/-! ### Step (iii) -/

/-- A primitive of `min(ρ, 2 - ρ)^2`, with `F 0 = 0`, `F 2 = 2/3`. -/
def Fex (t : ℝ) : ℝ := if t ≤ 1 then t ^ 3 / 3 else 2 / 3 - (2 - t) ^ 3 / 3

theorem Fex_of_le {t : ℝ} (h : t ≤ 1) : Fex t = t ^ 3 / 3 := by simp [Fex, h]

theorem Fex_of_ge {t : ℝ} (h : 1 ≤ t) : Fex t = 2 / 3 - (2 - t) ^ 3 / 3 := by
  rcases eq_or_lt_of_le h with rfl | h'
  · norm_num [Fex]
  · simp [Fex, not_le.2 h']

/-- The square of a linear function on a piece of length `len`, against its bound. -/
theorem piece_le (len u v U V : ℝ) (hl : 0 ≤ len) (hu : |u| ≤ U) (hv : |v| ≤ V) :
    len * (u ^ 2 + u * v + v ^ 2) ≤ len * (U ^ 2 + U * V + V ^ 2) := by
  apply mul_le_mul_of_nonneg_left _ hl
  have hU : 0 ≤ U := (abs_nonneg u).trans hu
  have hV : 0 ≤ V := (abs_nonneg v).trans hv
  have h1 : u ^ 2 ≤ U ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have h2 : v ^ 2 ≤ V ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg v) hv 2
  have h3 : u * v ≤ U * V :=
    calc u * v ≤ |u * v| := le_abs_self _
      _ = |u| * |v| := abs_mul _ _
      _ ≤ U * V := mul_le_mul hu hv (abs_nonneg _) hU
  linarith

theorem segR_eq (x τ : ℕ → ℝ) (m : ℕ) :
    segR x τ m = x m * (di x τ m ^ 2 + di x τ m * di x τ (m + 1) + di x τ (m + 1) ^ 2) / 3 := by
  rw [di_succ, segR]
  linear_combination (-(τ m ^ 2 * x m ^ 3 / 3)) * sg_sq m

/-- The increments of `Im D` are bounded by `T` times those of `Re U`. -/
theorem abs_di_sub_le (M : ℕ) (x τ : ℕ → ℝ) (T : ℝ) (hx : ∀ m < M, 0 < x m)
    (hτ : ∀ m < M, |τ m| ≤ T) {k n : ℕ} (hkn : k ≤ n) (hn : n ≤ M) :
    |di x τ n - di x τ k| ≤ T * (rh x n - rh x k) := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    have hnM : n < M := by omega
    rw [di_succ, rh_succ]
    have h1 := ih (by omega)
    have h2 : |sg n * (x n * τ n)| ≤ x n * T := by
      rw [abs_mul, abs_sg, one_mul, abs_mul, abs_of_pos (hx n hnM)]
      exact mul_le_mul_of_nonneg_left (hτ n hnM) (hx n hnM).le
    calc |di x τ n + sg n * (x n * τ n) - di x τ k|
        = |(di x τ n - di x τ k) + sg n * (x n * τ n)| := by ring_nf
      _ ≤ |di x τ n - di x τ k| + |sg n * (x n * τ n)| := abs_add_le _ _
      _ ≤ T * (rh x n - rh x k) + x n * T := add_le_add h1 h2
      _ = T * (rh x n + x n - rh x k) := by ring

theorem segR_le (M : ℕ) (x τ : ℕ → ℝ) (T : ℝ) (hx : ∀ m < M, 0 < x m)
    (hτ : ∀ m < M, |τ m| ≤ T) (hsum : rh x M = 2) (hdi : di x τ M = 0) {m : ℕ} (hm : m < M) :
    segR x τ m ≤ T ^ 2 * (Fex (rh x (m + 1)) - Fex (rh x m)) := by
  have hb0 : ∀ n ≤ M, |di x τ n| ≤ T * rh x n := by
    intro n hn
    have := abs_di_sub_le M x τ T hx hτ (Nat.zero_le n) hn
    rwa [di_zero, rh_zero, sub_zero, sub_zero] at this
  have hb2 : ∀ n ≤ M, |di x τ n| ≤ T * (2 - rh x n) := by
    intro n hn
    have := abs_di_sub_le M x τ T hx hτ hn le_rfl
    rwa [hdi, hsum, zero_sub, abs_neg] at this
  have hxm := hx m hm
  have hτm := hτ m hm
  set a := rh x m with ha
  set β := di x τ m with hβ
  have hb : rh x (m + 1) = a + x m := rh_succ x m
  have hβ' : di x τ (m + 1) = β + sg m * (x m * τ m) := di_succ x τ m
  rw [segR_eq, hb]
  set b := a + x m with hbdef
  set β' := di x τ (m + 1) with hβ'def
  have e1 := hb0 m hm.le
  have e2 := hb2 m hm.le
  have e3 := hb0 (m + 1) hm
  have e4 := hb2 (m + 1) hm
  rw [hb] at e3 e4
  rcases le_or_gt b 1 with hb1 | hb1
  · -- the segment lies in `[0, 1]`
    rw [Fex_of_le hb1, Fex_of_le (by linarith)]
    have := piece_le (x m) β β' (T * a) (T * b) hxm.le e1 e3
    have hxb : x m = b - a := by rw [hbdef]; ring
    rw [hxb] at this ⊢
    nlinarith
  rcases le_or_gt 1 a with ha1 | ha1
  · -- the segment lies in `[1, 2]`
    rw [Fex_of_ge hb1.le, Fex_of_ge ha1]
    have := piece_le (x m) β β' (T * (2 - a)) (T * (2 - b)) hxm.le e2 e4
    have hxb : x m = (2 - a) - (2 - b) := by rw [hbdef]; ring
    rw [hxb] at this ⊢
    nlinarith
  · -- the segment contains `ρ = 1`: split it there
    rw [Fex_of_ge hb1.le, Fex_of_le ha1.le]
    set γ := β + sg m * τ m * (1 - a) with hγ
    have hγb : |γ| ≤ T := by
      have h1 : |sg m * τ m * (1 - a)| ≤ T * (1 - a) := by
        rw [abs_mul, abs_mul, abs_sg, one_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 - a)]
        exact mul_le_mul_of_nonneg_right hτm (by linarith)
      calc |γ| ≤ |β| + |sg m * τ m * (1 - a)| := abs_add_le _ _
        _ ≤ T * a + T * (1 - a) := add_le_add e1 h1
        _ = T := by ring
    have hsplit : x m * (β ^ 2 + β * β' + β' ^ 2) / 3 =
        (1 - a) * (β ^ 2 + β * γ + γ ^ 2) / 3 + (b - 1) * (γ ^ 2 + γ * β' + β' ^ 2) / 3 := by
      rw [hβ', hγ, hbdef]
      ring
    rw [hsplit]
    have p1 := piece_le (1 - a) β γ (T * a) T (by linarith) e1 hγb
    have p2 := piece_le (b - 1) γ β' T (T * (2 - b)) (by linarith) hγb e4
    nlinarith

theorem excursion_upper (M : ℕ) (x τ : ℕ → ℝ) (T : ℝ) (hx : ∀ m < M, 0 < x m)
    (hτ : ∀ m < M, |τ m| ≤ T) (hsum : rh x M = 2) (hdi : di x τ M = 0) :
    ∑ m ∈ range M, segR x τ m ≤ 2 / 3 * T ^ 2 := by
  calc ∑ m ∈ range M, segR x τ m
      ≤ ∑ m ∈ range M, T ^ 2 * (Fex (rh x (m + 1)) - Fex (rh x m)) :=
        sum_le_sum fun m hm => segR_le M x τ T hx hτ hsum hdi (mem_range.1 hm)
    _ = T ^ 2 * (Fex (rh x M) - Fex (rh x 0)) := by
        rw [← mul_sum, sum_range_sub (fun n => Fex (rh x n))]
    _ = 2 / 3 * T ^ 2 := by
        rw [hsum, rh_zero, Fex_of_ge (by norm_num), Fex_of_le (by norm_num)]
        ring

end

end PositiveSplitting.Stages
