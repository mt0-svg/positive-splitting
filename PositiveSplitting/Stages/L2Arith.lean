/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The arithmetic of Theorem 6.1(ii)

Section 6 of the paper, end of the proof of Theorem 6.1, with `y = 4.493392` (`Stages.yR`) and the
constants of `stages_lower_two`: `k = 1.29713`, `Ca = 13.2727`, `Cb = 4.1144`.
`a = √P`, `b = √R`, `e0 = |ε0|`, `e1 = |ε1|`, `M = 2 s` the number of segments, `K = T + √(1 + T^2)`.
Numerically (Ca = 13.2726413,
Cb = 4.1143145, y^2 - 12 k^2 = 1.7e-5).
-/

namespace PositiveSplitting.Stages

/-- A rational upper bound for a square root. -/
theorem l2a_sqrt_le (v q : ℝ) (hq : 0 ≤ q) (h : v ≤ q ^ 2) : Real.sqrt v ≤ q :=
  (Real.sqrt_le_left hq).mpr h

theorem l2_arith (M T K a b e0 e1 : ℝ) (hM : 1 < M) (hT : 0 < T) (hK : 0 < K) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (he0 : 0 ≤ e0) (he1 : 0 ≤ e1)
    (hz : 2 / (3 * (M - 1) ^ 2) ≤ a ^ 2) (hab : a ≤ K * b)
    (h0 : e0 ≤ T * Real.sqrt 2 * a)
    (h1 : e1 ≤ Real.sqrt (8 / 3) * T * (2 * a + T * b))
    (hmain : b ≤ (Real.sqrt 2 * T + 3 / 4 * e0 * Real.sqrt (8 / 3) +
        15 / 4 * (e1 + e0) * Real.sqrt (8 / 5)) / (4493392 / 1000000) +
      3 / 4 * e0 * Real.sqrt (16 / 15) + 15 / 4 * (e1 + e0) * Real.sqrt (16 / 105)) :
    129713 / 100000 * (1 - 132727 / 10000 * K * T - 41144 / 10000 * T ^ 2) / (K * T) ≤
      (M - 1) / 2 := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 129713 / 100000 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 4493392 / 1000000 := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 1 - 132727 / 10000 * K * T - 41144 / 10000 * T ^ 2 :=
    ⟨_, rfl⟩
  rw [← hk, ← hBdef]
  rw [← hy] at hmain
  have hy0 : 0 < y := by rw [hy]; norm_num
  have hk0 : 0 ≤ k := by rw [hk]; norm_num
  have hm : 0 < M - 1 := by linarith only [hM]
  have hKT : 0 < K * T := mul_pos hK hT
  have hTa : 0 ≤ T * a := mul_nonneg hT.le ha
  have hTTb : 0 ≤ T ^ 2 * b := mul_nonneg (sq_nonneg T) hb
  have hE1 : 0 ≤ e1 + e0 := add_nonneg he1 he0
  have hTKa : T * a ≤ T * (K * b) := mul_le_mul_of_nonneg_left hab hT.le
  -- rational upper bounds for the square roots
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2c : Real.sqrt 2 ≤ 1767767 / 1250000 :=
    l2a_sqrt_le _ _ (by norm_num) (by norm_num)
  have h83c : Real.sqrt (8 / 3) ≤ 4082483 / 2500000 :=
    l2a_sqrt_le _ _ (by norm_num) (by norm_num)
  have h1615c : Real.sqrt (16 / 15) ≤ 2581989 / 2500000 :=
    l2a_sqrt_le _ _ (by norm_num) (by norm_num)
  have h16105c : Real.sqrt (16 / 105) ≤ 3903601 / 10000000 :=
    l2a_sqrt_le _ _ (by norm_num) (by norm_num)
  have h85c : Real.sqrt (8 / 5) ≤ 1581139 / 1250000 :=
    l2a_sqrt_le _ _ (by norm_num) (by norm_num)
  -- the error terms in the variables T a and T^2 b
  have h0c : e0 ≤ 1767767 / 1250000 * (T * a) := by
    linarith only [h0, mul_le_mul_of_nonneg_right hs2c hTa]
  have hX : 0 ≤ 2 * (T * a) + T ^ 2 * b := add_nonneg (mul_nonneg (by norm_num) hTa) hTTb
  have h1c : e1 ≤ 4082483 / 2500000 * (2 * (T * a) + T ^ 2 * b) := by
    linarith only [h1, mul_le_mul_of_nonneg_right h83c hX]
  -- the square roots of hmain replaced by their rational bounds
  have hp1 : e0 * Real.sqrt (8 / 3) ≤ e0 * (4082483 / 2500000) :=
    mul_le_mul_of_nonneg_left h83c he0
  have hp2 : y * (e0 * Real.sqrt (16 / 15)) ≤ y * (e0 * (2581989 / 2500000)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1615c he0) hy0.le
  have hp3 : (e1 + e0) * Real.sqrt (8 / 5) ≤ (e1 + e0) * (1581139 / 1250000) :=
    mul_le_mul_of_nonneg_left h85c hE1
  have hp4 : y * ((e1 + e0) * Real.sqrt (16 / 105)) ≤
      y * ((e1 + e0) * (3903601 / 10000000)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h16105c hE1) hy0.le
  have hq0 : y * e0 ≤ y * (1767767 / 1250000 * (T * a)) :=
    mul_le_mul_of_nonneg_left h0c hy0.le
  have hq1 : y * e1 ≤ y * (4082483 / 2500000 * (2 * (T * a) + T ^ 2 * b)) :=
    mul_le_mul_of_nonneg_left h1c hy0.le
  -- clearing the denominator y of hmain
  have key : ∀ N R : ℝ, b ≤ N / y + R -> b * y ≤ N + y * R := by
    intro N R h
    have h3 : b - R ≤ N / y := sub_le_iff_le_add.mpr h
    have h4 : (b - R) * y ≤ N := (le_div_iff₀ hy0).mp h3
    linarith only [h4]
  have hY := key _ _ (hmain.trans_eq (add_assoc _ _ _))
  -- the coefficients of T a and T^2 b, with y, below 13.2727 and 4.1144
  have hC1 : (3 / 4 * (4082483 / 2500000) * (1767767 / 1250000) +
      15 / 4 * (1581139 / 1250000) * (2 * (4082483 / 2500000) + 1767767 / 1250000)) +
      (3 / 4 * (2581989 / 2500000) * (1767767 / 1250000) +
        15 / 4 * (3903601 / 10000000) * (2 * (4082483 / 2500000) + 1767767 / 1250000)) * y ≤
      132727 / 10000 * y := by
    rw [hy]; norm_num
  have hC2 : 15 / 4 * (1581139 / 1250000) * (4082483 / 2500000) +
      15 / 4 * (3903601 / 10000000) * (4082483 / 2500000) * y ≤ 41144 / 10000 * y := by
    rw [hy]; norm_num
  have hlinY : b * y ≤ Real.sqrt 2 * T +
      y * (132727 / 10000 * (T * a) + 41144 / 10000 * (T ^ 2 * b)) := by
    linarith only [hY, hp1, hp2, hp3, hp4, h0c, h1c, hq0, hq1,
      mul_nonneg (sub_nonneg.mpr hC1) hTa, mul_nonneg (sub_nonneg.mpr hC2) hTTb]
  by_cases hBle : B ≤ 0
  · have hkB : k * B ≤ 0 := by linarith only [mul_nonneg hk0 (neg_nonneg.mpr hBle)]
    exact (div_nonpos_iff.mpr (Or.inr ⟨hkB, hKT.le⟩)).trans (by linarith only [hm])
  · have hB : 0 < B := not_le.mp hBle
    rw [div_le_iff₀ hKT]
    have hbBy : b * B * y ≤ Real.sqrt 2 * T := by
      have hk1 : y * (132727 / 10000) * (T * a) ≤ y * (132727 / 10000) * (T * (K * b)) :=
        mul_le_mul_of_nonneg_left hTKa (mul_nonneg hy0.le (by norm_num))
      rw [hBdef]
      linarith only [hlinY, hk1]
    have hA1 : a * B * y ≤ K * b * B * y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hB.le) hy0.le
    have hA2 : K * (b * B * y) ≤ K * (Real.sqrt 2 * T) :=
      mul_le_mul_of_nonneg_left hbBy hK.le
    have hA : a * B * y ≤ K * (Real.sqrt 2 * T) := by linarith only [hA1, hA2]
    have hU : 0 ≤ a * B * y := mul_nonneg (mul_nonneg ha hB.le) hy0.le
    have hV : K * (Real.sqrt 2 * T) * (K * (Real.sqrt 2 * T)) = 2 * (K ^ 2 * T ^ 2) := by
      linear_combination (K ^ 2 * T ^ 2) * hs2
    have hsq : (a * B * y) * (a * B * y) ≤ 2 * (K ^ 2 * T ^ 2) :=
      (mul_self_le_mul_self hU hA).trans_eq hV
    have hpos3 : 0 < 3 * (M - 1) ^ 2 := mul_pos (by norm_num) (pow_pos hm 2)
    have hz' : 2 ≤ a ^ 2 * (3 * (M - 1) ^ 2) := (div_le_iff₀ hpos3).mp hz
    have hF1 : 2 * (B * y) ^ 2 ≤ a ^ 2 * (3 * (M - 1) ^ 2) * (B * y) ^ 2 :=
      mul_le_mul_of_nonneg_right hz' (sq_nonneg _)
    have hF2 : 3 * (M - 1) ^ 2 * ((a * B * y) * (a * B * y)) ≤
        3 * (M - 1) ^ 2 * (2 * (K ^ 2 * T ^ 2)) :=
      mul_le_mul_of_nonneg_left hsq hpos3.le
    have hBY2 : (B * y) ^ 2 ≤ 3 * (M - 1) ^ 2 * (K ^ 2 * T ^ 2) := by
      linarith only [hF1, hF2]
    have hYk : 12 * k ^ 2 ≤ y ^ 2 := by rw [hk, hy]; norm_num
    have hF3 : 12 * k ^ 2 * B ^ 2 ≤ y ^ 2 * B ^ 2 :=
      mul_le_mul_of_nonneg_right hYk (sq_nonneg _)
    have hF4 : 4 * k ^ 2 * B ^ 2 ≤ ((M - 1) * K * T) ^ 2 := by
      linarith only [hF3, hBY2]
    have hZ : 0 ≤ (M - 1) * K * T := mul_nonneg (mul_nonneg hm.le hK.le) hT.le
    have h2kB : 0 ≤ 2 * k * B := mul_nonneg (mul_nonneg (by norm_num) hk0) hB.le
    have hX2 : 2 * k * B ≤ (M - 1) * K * T :=
      (mul_self_le_mul_self_iff h2kB hZ).mpr (by linarith only [hF4])
    linarith only [hX2]

end PositiveSplitting.Stages
