/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Lower2Main
public import PositiveSplitting.Stages.M1.L2mFun
public import PositiveSplitting.Stages.M1.Defs

@[expose] public section

/-!
# Theorem 6.7: the sharp liminf constant, from Lemma 6.6

The proof of Theorem 6.1(ii) (`Stages.lower_two_core`,
`Stages.stages_lower_two_aux`, copied here without change up to the bound on `b = ||Im D||`)
with the Rayleigh bound replaced by Lemma 6.6 (`l2m_function_bound`, the hypothesis `hM1` is
Lemma 6.6 itself). With `c = √(8 M1val) = √(√2 - 4/3)` and `κ = 1/√(6√2 - 8)`, `6 c² κ² = 1`:

* `l2m_arith`: `b ≤ c T + 19 T a + 6 T² b` (the constants 18.5326 and 5.8736 of the proof of Theorem 6.7,
  rounded up to 19 and 6, which leaves the liminf unchanged), then
  `κ (1 - 19 K T - 6 T²)/(K T) ≤ (M - 1)/2`;
* `stages_lower_m_aux`: `s ≥ 1/2 + κ (1 - 19 K ε - 6 ε²)/(K ε)`, `K = ε + √(1 + ε²)`;
* `stages_liminf_kappa_aux`: `(κ - δ)/ε ≤ s` for `ε < min 1 (δ/100)`.
-/

namespace PositiveSplitting.M1

open Finset Set MeasureTheory intervalIntegral PositiveSplitting.Stages

/-- `κ = 1/√(6√2 - 8)`, the constant of Theorem 6.7. -/
noncomputable def kappa : ℝ := 1 / Real.sqrt (6 * Real.sqrt 2 - 8)

/-- `c = √(8 M1val)`, the constant of Lemma 6.6 in `||h|| ≤ c ||h'||_∞` on `[0, 2]`. -/
noncomputable def cM1 : ℝ := Real.sqrt (8 * M1val)

theorem sqrt_two_gt : (1414 : ℝ) / 1000 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt_two_lt : Real.sqrt 2 < 1415 / 1000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem eight_M1val : 8 * M1val = Real.sqrt 2 - 4 / 3 := by unfold M1val; ring

theorem cM1_sq : cM1 ^ 2 = Real.sqrt 2 - 4 / 3 := by
  rw [cM1, Real.sq_sqrt (by rw [eight_M1val]; linarith [sqrt_two_gt]), eight_M1val]

theorem cM1_nonneg : 0 ≤ cM1 := Real.sqrt_nonneg _

theorem sqrt_two_lt' : Real.sqrt 2 < 14143 / 10000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem cM1_le : cM1 ≤ 2 / 7 := by
  rw [cM1, Real.sqrt_le_left (by norm_num), eight_M1val]
  linarith [sqrt_two_lt']

theorem kappa_pos : 0 < kappa := by
  unfold kappa
  have : 0 < 6 * Real.sqrt 2 - 8 := by linarith [sqrt_two_gt]
  positivity

theorem kappa_sq : kappa ^ 2 = 1 / (6 * Real.sqrt 2 - 8) := by
  have : 0 < 6 * Real.sqrt 2 - 8 := by linarith [sqrt_two_gt]
  rw [kappa, div_pow, one_pow, Real.sq_sqrt this.le]

theorem six_c_kappa : 6 * cM1 ^ 2 * kappa ^ 2 = 1 := by
  have : 0 < 6 * Real.sqrt 2 - 8 := by linarith [sqrt_two_gt]
  rw [cM1_sq, kappa_sq]
  field_simp
  ring

theorem kappa_le : kappa ≤ 3 / 2 := by
  have hk := kappa_sq
  have h0 := kappa_pos
  have : 0 < 6 * Real.sqrt 2 - 8 := by linarith [sqrt_two_gt]
  have h1 : kappa ^ 2 ≤ (3 / 2) ^ 2 := by
    rw [hk, div_le_iff₀ this]
    linarith [sqrt_two_gt]
  nlinarith

theorem l2m_arith (M T K a b e0 e1 c κ : ℝ) (hM : 1 < M) (hT : 0 < T) (hK : 0 < K) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (he0 : 0 ≤ e0) (he1 : 0 ≤ e1) (hc0 : 0 ≤ c) (hc1 : c ≤ 2 / 7) (hκ : 0 ≤ κ)
    (hκc : 6 * c ^ 2 * κ ^ 2 = 1)
    (hz : 2 / (3 * (M - 1) ^ 2) ≤ a ^ 2) (hab : a ≤ K * b)
    (h0 : e0 ≤ T * Real.sqrt 2 * a)
    (h1 : e1 ≤ Real.sqrt (8 / 3) * T * (2 * a + T * b))
    (hmain : b ≤ c * (T + 2 * (3 / 4 * e0) + 2 * (15 / 4 * (e1 + e0))) +
      3 / 4 * e0 * Real.sqrt (16 / 15) + 15 / 4 * (e1 + e0) * Real.sqrt (16 / 105)) :
    κ * (1 - 19 * K * T - 6 * T ^ 2) / (K * T) ≤ (M - 1) / 2 := by
  have hm : 0 < M - 1 := by linarith
  have hKT : 0 < K * T := mul_pos hK hT
  have hTa : 0 ≤ T * a := mul_nonneg hT.le ha
  have hTTb : 0 ≤ T ^ 2 * b := mul_nonneg (sq_nonneg T) hb
  -- rational upper bounds for the square roots
  have hs2c : Real.sqrt 2 ≤ 1415 / 1000 := sqrt_two_lt.le
  have h83c : Real.sqrt (8 / 3) ≤ 1633 / 1000 := l2a_sqrt_le _ _ (by norm_num) (by norm_num)
  have h1615c : Real.sqrt (16 / 15) ≤ 10328 / 10000 := l2a_sqrt_le _ _ (by norm_num) (by norm_num)
  have h16105c : Real.sqrt (16 / 105) ≤ 3904 / 10000 :=
    l2a_sqrt_le _ _ (by norm_num) (by norm_num)
  -- the coefficients of `e0` and `e1 + e0`
  have hA0 : 3 / 2 * c + 3 / 4 * Real.sqrt (16 / 15) ≤ 121 / 100 := by linarith
  have hA1 : 15 / 2 * c + 15 / 4 * Real.sqrt (16 / 105) ≤ 361 / 100 := by linarith
  have hE : 0 ≤ e1 + e0 := add_nonneg he1 he0
  have hb1 : b ≤ c * T + (3 / 2 * c + 3 / 4 * Real.sqrt (16 / 15)) * e0 +
      (15 / 2 * c + 15 / 4 * Real.sqrt (16 / 105)) * (e1 + e0) := by linarith
  have hb2 : b ≤ c * T + 121 / 100 * e0 + 361 / 100 * (e1 + e0) := by
    linarith [mul_le_mul_of_nonneg_right hA0 he0, mul_le_mul_of_nonneg_right hA1 hE]
  have h0c : e0 ≤ 1415 / 1000 * (T * a) := by
    have := mul_le_mul_of_nonneg_right hs2c hTa
    have e : T * Real.sqrt 2 * a = Real.sqrt 2 * (T * a) := by ring
    linarith
  have hX : 0 ≤ 2 * (T * a) + T ^ 2 * b := add_nonneg (mul_nonneg (by norm_num) hTa) hTTb
  have h1c : e1 ≤ 1633 / 1000 * (2 * (T * a) + T ^ 2 * b) := by
    have := mul_le_mul_of_nonneg_right h83c hX
    have e : Real.sqrt (8 / 3) * T * (2 * a + T * b) =
        Real.sqrt (8 / 3) * (2 * (T * a) + T ^ 2 * b) := by ring
    linarith
  have hlin : b ≤ c * T + 19 * (T * a) + 6 * (T ^ 2 * b) := by linarith
  set B := 1 - 19 * K * T - 6 * T ^ 2 with hBdef
  by_cases hBle : B ≤ 0
  · have : κ * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ hBle
    exact (div_nonpos_of_nonpos_of_nonneg this hKT.le).trans (by linarith)
  · have hB : 0 < B := not_le.mp hBle
    rw [div_le_iff₀ hKT]
    have hTKa : T * a ≤ T * (K * b) := mul_le_mul_of_nonneg_left hab hT.le
    have hbB : b * B ≤ c * T := by
      have e : b * B = b - 19 * (T * (K * b)) - 6 * (T ^ 2 * b) := by rw [hBdef]; ring
      rw [e]; linarith
    have hA1' : a * B ≤ K * b * B := mul_le_mul_of_nonneg_right hab hB.le
    have hA2 : K * (b * B) ≤ K * (c * T) := mul_le_mul_of_nonneg_left hbB hK.le
    have hA : a * B ≤ K * (c * T) := by
      calc a * B ≤ K * b * B := hA1'
        _ = K * (b * B) := by ring
        _ ≤ K * (c * T) := hA2
    have hU : 0 ≤ a * B := mul_nonneg ha hB.le
    have hsq : (a * B) * (a * B) ≤ (K * (c * T)) * (K * (c * T)) := mul_self_le_mul_self hU hA
    have hpos3 : 0 < 3 * (M - 1) ^ 2 := mul_pos (by norm_num) (pow_pos hm 2)
    have hz' : 2 ≤ a ^ 2 * (3 * (M - 1) ^ 2) := (div_le_iff₀ hpos3).mp hz
    have hF1 : 2 * B ^ 2 ≤ a ^ 2 * (3 * (M - 1) ^ 2) * B ^ 2 :=
      mul_le_mul_of_nonneg_right hz' (sq_nonneg _)
    have hF2 : 3 * (M - 1) ^ 2 * ((a * B) * (a * B)) ≤
        3 * (M - 1) ^ 2 * ((K * (c * T)) * (K * (c * T))) :=
      mul_le_mul_of_nonneg_left hsq hpos3.le
    have hBY : 2 * B ^ 2 ≤ 3 * (M - 1) ^ 2 * (K ^ 2 * c ^ 2 * T ^ 2) := by
      have e1 : a ^ 2 * (3 * (M - 1) ^ 2) * B ^ 2 = 3 * (M - 1) ^ 2 * ((a * B) * (a * B)) := by
        ring
      have e2 : 3 * (M - 1) ^ 2 * ((K * (c * T)) * (K * (c * T))) =
          3 * (M - 1) ^ 2 * (K ^ 2 * c ^ 2 * T ^ 2) := by ring
      linarith
    have hF3 : 2 * B ^ 2 * κ ^ 2 ≤ 3 * (M - 1) ^ 2 * (K ^ 2 * c ^ 2 * T ^ 2) * κ ^ 2 :=
      mul_le_mul_of_nonneg_right hBY (sq_nonneg _)
    have hF4 : (2 * κ * B) ^ 2 ≤ ((M - 1) * K * T) ^ 2 := by
      have e : 3 * (M - 1) ^ 2 * (K ^ 2 * c ^ 2 * T ^ 2) * κ ^ 2 =
          ((M - 1) * K * T) ^ 2 * (6 * c ^ 2 * κ ^ 2) / 2 := by ring
      rw [e, hκc] at hF3
      have e2 : (2 * κ * B) ^ 2 = 2 * (2 * B ^ 2 * κ ^ 2) := by ring
      linarith
    have hZ : 0 ≤ (M - 1) * K * T := by positivity
    have h2kB : 0 ≤ 2 * κ * B := by positivity
    have hX2 : 2 * κ * B ≤ (M - 1) * K * T :=
      (mul_self_le_mul_self_iff h2kB hZ).mpr (by rw [← sq, ← sq]; exact hF4)
    linarith

theorem lower_m_core (M : ℕ) (hM : 2 ≤ M) (x τ : ℕ → ℝ) (T : ℝ) (hT : 0 < T)
    (hx : ∀ m < M, 0 < x m) (hτ : ∀ m < M, |τ m| ≤ T) (hsum : rh x M = 2) (hdr : dr x M = 0)
    (hdi : di x τ M = 0)
    (hQ : ∑ m ∈ range M, (segP x m - segR x τ m - 2 * τ m * segC x τ m) = 0)
    (hI : ∑ m ∈ range M, (segI (x m) (di x τ m) (sg m * τ m) 1 0 +
      τ m * segI (x m) (dr x m) (sg m) 1 0) = 0)
    (hJ : ∑ m ∈ range M, (segI (x m) (rh x m) 1 (di x τ m) (sg m * τ m) +
      (segI (x m) (vi x τ m) (τ m) (dr x m) (sg m) +
        τ m * segI (x m) (rh x m) 1 (dr x m) (sg m) -
        τ m * segI (x m) (vi x τ m) (τ m) (di x τ m) (sg m * τ m))) = 0)
    (hM1 : ∀ g : ℝ → ℝ, LipschitzWith 1 g → g 0 = 0 → g 1 = 0 →
      ∫ t in (0 : ℝ)..1, g t = 0 → ∫ t in (0 : ℝ)..1, t * g t = 0 →
      ∫ t in (0 : ℝ)..1, g t ^ 2 ≤ M1val) :
    kappa * (1 - 19 * (T + Real.sqrt (1 + T ^ 2)) * T - 6 * T ^ 2) /
      ((T + Real.sqrt (1 + T ^ 2)) * T) ≤ ((M : ℝ) - 1) / 2 := by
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
  -- the bound on `b = ||f||`, by Lemma 6.6
  have hF := l2m_function_bound (pw x sl M) (pwd x sl M) T hT (continuous_pw x sl M)
    (fun ρ => hasDerivWithinAt_pw x sl M hx ρ) (measurable_pwd x sl M)
    (abs_pwd_le x sl M hx T hT.le hsl) hf0 hf2 ε0 ε1 rfl rfl M1val hM1
  rw [I2, show Real.sqrt (8 * M1val) = cM1 from rfl] at hF
  have hα : |3 / 4 * ε0| = 3 / 4 * |ε0| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  have hβ : |15 / 4 * (ε1 - ε0)| ≤ 15 / 4 * (|ε1| + |ε0|) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4)]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
  rw [hα] at hF
  have hc0 := cM1_nonneg
  have k1 := mul_le_mul_of_nonneg_left hβ hc0
  have k2 := mul_le_mul_of_nonneg_right hβ (Real.sqrt_nonneg (16 / 105))
  have hmain : Real.sqrt R ≤ cM1 * (T + 2 * (3 / 4 * |ε0|) + 2 * (15 / 4 * (|ε1| + |ε0|))) +
      3 / 4 * |ε0| * Real.sqrt (16 / 15) + 15 / 4 * (|ε1| + |ε0|) * Real.sqrt (16 / 105) := by
    nlinarith
  -- `a = √P`, `b = √R`
  have hR0 : 0 ≤ R := sum_nonneg fun m hm => by
    rw [segR_eq_segI]; exact segI_self_nonneg _ _ _ (hx m (Finset.mem_range.1 hm)).le
  have hz : 2 / (3 * ((M : ℝ) - 1) ^ 2) ≤ Real.sqrt P ^ 2 := by
    rw [Real.sq_sqrt (le_trans (by positivity) hP)]
    exact hP
  have hab : Real.sqrt P ≤ K * Real.sqrt R := by
    calc Real.sqrt P ≤ Real.sqrt (K ^ 2 * R) := Real.sqrt_le_sqrt hPR
      _ = K * Real.sqrt R := by rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK0.le]
  have hM1' : (1 : ℝ) < M := by exact_mod_cast hM
  exact l2m_arith M T K (Real.sqrt P) (Real.sqrt R) |ε0| |ε1| cM1 kappa hM1' hT hK0
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (abs_nonneg _) (abs_nonneg _) hc0 cM1_le
    kappa_pos.le six_c_kappa hz hab he0 he1 hmain

theorem stages_lower_m_aux
    (hM1 : ∀ g : ℝ → ℝ, LipschitzWith 1 g → g 0 = 0 → g 1 = 0 →
      ∫ t in (0 : ℝ)..1, g t = 0 → ∫ t in (0 : ℝ)..1, t * g t = 0 →
      ∫ t in (0 : ℝ)..1, g t ^ 2 ≤ M1val)
    (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (ε : ℝ) (hε : 0 < ε) (s : ℕ)
    (a : Fin s → Fin k → ℂ) (ha : ∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re)
    (horder : (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N) :
    1 / 2 + kappa * (1 - 19 * (ε + Real.sqrt (1 + ε ^ 2)) * ε - 6 * ε ^ 2) /
      ((ε + Real.sqrt (1 + ε ^ 2)) * ε) ≤ s := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  obtain ⟨f₀, f₁, hf⟩ : ∃ f₀ f₁ : ℕ → ℂ, ∀ i : Fin s, f₀ i = a i 0 ∧ f₁ i = a i 1 :=
    ⟨fun m => if h : m < s then a ⟨m, h⟩ 0 else 0, fun m => if h : m < s then a ⟨m, h⟩ 1 else 0,
      fun i => by simp⟩
  have hJc := jc_zero_of_order hN s a f₀ f₁ hf horder
  have hrep := rep_ghighDeg hN horder
  rw [map_sub, sub_eq_zero, map_list_prod, List.map_ofFn, rep_gexpTrunc_sum hN] at hrep
  have hfun : (⇑(rep (k' + 2)) ∘ fun i => block N (a i)) =
      fun i : Fin s => ex (f₀ i) 1 * ex (f₁ i) (-1) := by
    funext i
    rw [Function.comp_apply, rep_block hN, (hf i).1, (hf i).2]
  rw [hfun, prod_ex] at hrep
  set c := cseq f₀ f₁ with hcdef
  have hD : dc c (2 * s) = 0 := by
    have h := congrFun (congrFun hrep 0) 1
    simpa [st] using h
  have hU : uc c (2 * s) = 2 := by
    have h := congrFun (congrFun hrep 2) 3
    simpa [st] using h
  have hQ : qc c (2 * s) = 0 := by
    have h := congrFun (congrFun hrep 0) 3
    simpa [st] using h
  have hIc : ic c (2 * s) = 0 := by
    have h := congrFun (congrFun hrep 1) 3
    simpa [st] using h
  have hsec : ∀ m < 2 * s, 0 < (c m).re ∧ |(c m).im| ≤ ε * (c m).re := by
    intro m hm
    have hi : m / 2 < s := by omega
    rw [hcdef, cseq]
    split_ifs
    · rw [(hf ⟨m / 2, hi⟩).1]; exact ha _ _
    · rw [(hf ⟨m / 2, hi⟩).2]; exact ha _ _
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · simp [uc] at hU
    · exact h
  set x : ℕ → ℝ := fun m => (c m).re with hxdef
  set τ : ℕ → ℝ := fun m => (c m).im / (c m).re with hτdef
  have hx : ∀ m < 2 * s, 0 < x m := fun m hm => (hsec m hm).1
  have hτ : ∀ m < 2 * s, |τ m| ≤ ε := by
    intro m hm
    obtain ⟨h1, h2⟩ := hsec m hm
    simp only [hτdef]
    rw [abs_div, abs_of_pos h1, div_le_iff₀ h1]
    exact h2
  have him : ∀ m < 2 * s, (c m).im = (c m).re * τ m := by
    intro m hm
    simp only [hτdef]
    field_simp [(hsec m hm).1.ne']
  have hsgc : ∀ m, sgc m = ((sg m : ℝ) : ℂ) := by
    intro m
    simp [sgc, sg]
  have hdr_eq : ∀ n, dr x n = (dc c n).re := by
    intro n
    simp only [dr, dc, Complex.re_sum, hsgc, Complex.re_ofReal_mul, hxdef]
  have hdi_eq : ∀ n ≤ 2 * s, di x τ n = (dc c n).im := by
    intro n hn
    simp only [di, dc, Complex.im_sum, hsgc, Complex.im_ofReal_mul]
    refine sum_congr rfl fun m hm => ?_
    rw [him m (by have := mem_range.1 hm; omega)]
  have hrh_eq : ∀ n, rh x n = (uc c n).re := by
    intro n
    simp only [rh, uc, Complex.re_sum, hxdef]
  have hvi_eq : ∀ n ≤ 2 * s, vi x τ n = (uc c n).im := by
    intro n hn
    simp only [vi, uc, Complex.im_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [him m (by have := mem_range.1 hm; omega)]
  have hQ' : ∑ m ∈ range (2 * s), (segP x m - segR x τ m - 2 * τ m * segC x τ m) = 0 := by
    have h := congrArg Complex.re hQ
    rw [qc, Complex.re_sum, Complex.zero_re] at h
    rw [← h]
    refine sum_congr rfl fun m hm => ?_
    have hm' := mem_range.1 hm
    rw [hsgc m, re_qc_term (c m) (dc c m) (sg m) (τ m) (him m hm'), segP, segR, segC, hdr_eq m,
      hdi_eq m hm'.le]
  have hI' : ∑ m ∈ range (2 * s), (segI (x m) (di x τ m) (sg m * τ m) 1 0 +
      τ m * segI (x m) (dr x m) (sg m) 1 0) = 0 := by
    have h := congrArg Complex.im hIc
    rw [ic, Complex.im_sum, Complex.zero_im] at h
    refine Eq.trans ?_ h
    refine sum_congr rfl fun m hm => ?_
    have hm' := mem_range.1 hm
    rw [hsgc m, im_ic_term (c m) (dc c m) (sg m) (τ m) (him m hm'), hdr_eq m, hdi_eq m hm'.le]
  have hJ' : ∑ m ∈ range (2 * s), (segI (x m) (rh x m) 1 (di x τ m) (sg m * τ m) +
      (segI (x m) (vi x τ m) (τ m) (dr x m) (sg m) +
        τ m * segI (x m) (rh x m) 1 (dr x m) (sg m) -
        τ m * segI (x m) (vi x τ m) (τ m) (di x τ m) (sg m * τ m))) = 0 := by
    have h := congrArg Complex.im hJc
    rw [jc, Complex.im_sum, Complex.zero_im] at h
    refine Eq.trans ?_ h
    refine sum_congr rfl fun m hm => ?_
    have hm' := mem_range.1 hm
    have e : c m * (uc c m * dc c m + (uc c m * sgc m * c m + c m * dc c m) / 2 +
        sgc m * c m ^ 2 / 3) = c m * (uc c m * dc c m + (uc c m * ((sg m : ℝ) : ℂ) * c m +
        c m * dc c m) / 2 + ((sg m : ℝ) : ℂ) * c m ^ 2 / 3) := by rw [hsgc m]
    rw [e, im_jc_term (c m) (uc c m) (dc c m) (sg m) (τ m) (him m hm'), hdr_eq m,
      hdi_eq m hm'.le, hrh_eq m, hvi_eq m hm'.le]
  have hcore := lower_two_core (2 * s) (by omega) x τ ε hε hx hτ
    (by rw [hrh_eq, hU]; rfl) (by rw [hdr_eq, hD]; rfl) (by rw [hdi_eq _ le_rfl, hD]; rfl) hQ' hI' hJ'
  have hcore := lower_m_core (2 * s) (by omega) x τ ε hε hx hτ
    (by rw [hrh_eq, hU]; rfl) (by rw [hdr_eq, hD]; rfl) (by rw [hdi_eq _ le_rfl, hD]; rfl) hQ' hI' hJ'
    hM1
  push_cast at hcore
  linarith

/-- `liminf ε s ≥ κ` in elementary form: `ε₀ = min 1 (δ/100)`, since `K = ε + √(1 + ε²) ≤ 1 + 2ε`,
`1 - 19 K ε - 6 ε² ≥ 1 - 63 ε` for `ε < 1` and `κ ≤ 3/2`. -/
theorem stages_liminf_kappa_aux
    (hM1 : ∀ g : ℝ → ℝ, LipschitzWith 1 g → g 0 = 0 → g 1 = 0 →
      ∫ t in (0 : ℝ)..1, g t = 0 → ∫ t in (0 : ℝ)..1, t * g t = 0 →
      ∫ t in (0 : ℝ)..1, g t ^ 2 ≤ M1val)
    (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) →
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N →
      (1 / Real.sqrt (6 * Real.sqrt 2 - 8) - δ) / ε ≤ s := by
  refine ⟨min 1 (δ / 100), by positivity, ?_⟩
  intro ε hε hε0 s a ha horder
  rw [show 1 / Real.sqrt (6 * Real.sqrt 2 - 8) = kappa from rfl]
  have h := stages_lower_m_aux hM1 k N hk hN ε hε s a ha horder
  have hε1 : ε < 1 := lt_of_lt_of_le hε0 (min_le_left _ _)
  have hεδ : ε < δ / 100 := lt_of_lt_of_le hε0 (min_le_right _ _)
  set K := ε + Real.sqrt (1 + ε ^ 2) with hK
  have hs1 : 1 ≤ Real.sqrt (1 + ε ^ 2) := by
    have h1 := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + ε ^ 2 by nlinarith)
    rwa [Real.sqrt_one] at h1
  have hs2 : Real.sqrt (1 + ε ^ 2) ≤ 1 + ε :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hK2 : K ≤ 1 + 2 * ε := by rw [hK]; linarith
  have hKε : 0 < K * ε := by positivity
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hκ0 := kappa_pos
  have hκ1 := kappa_le
  by_cases hkd : kappa - δ ≤ 0
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg hkd hε.le) hs0
  push Not at hkd
  have hB : (kappa - δ) * K ≤ kappa * (1 - 19 * K * ε - 6 * ε ^ 2) := by
    have h1 : (kappa - δ) * K ≤ (kappa - δ) * (1 + 2 * ε) :=
      mul_le_mul_of_nonneg_left hK2 hkd.le
    have h2 : 19 * K * ε ≤ 19 * (1 + 2 * ε) * ε := by nlinarith
    have h3 : ε ^ 2 ≤ ε := by nlinarith
    have e1 : kappa * (19 * K * ε) ≤ kappa * (19 * (1 + 2 * ε) * ε) :=
      mul_le_mul_of_nonneg_left h2 hκ0.le
    have e2 : kappa * ε ^ 2 ≤ kappa * ε := mul_le_mul_of_nonneg_left h3 hκ0.le
    have e3 : kappa * ε ≤ 3 / 2 * ε := mul_le_mul_of_nonneg_right hκ1 hε.le
    have e4 : 0 ≤ δ * ε := by positivity
    nlinarith
  have hfrac : (kappa - δ) / ε ≤
      kappa * (1 - 19 * K * ε - 6 * ε ^ 2) / (K * ε) := by
    rw [div_le_div_iff₀ hε hKε]
    have := mul_le_mul_of_nonneg_right hB hε.le
    linarith
  linarith

end PositiveSplitting.M1
