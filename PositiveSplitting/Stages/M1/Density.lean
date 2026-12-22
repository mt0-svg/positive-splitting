/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.M1.DzigA
public import PositiveSplitting.Stages.M1.DzigB
public import PositiveSplitting.Stages.M1.DSteps
public import PositiveSplitting.Stages.M1.Max

@[expose] public section

/-!
# Lemma 6.6, part (a) of the proof: density, and Lemma 6.6

`m1_bound`: `∫₀¹ g² ≤ (3√2 - 4)/24` for every 1-Lipschitz `g` with `g 0 = g 1 = 0`,
`∫₀¹ g = ∫₀¹ t g = 0`.

For `N = 4K` cells of length `1/N`, the slopes `σ k = N (g((k+1)/N) - g(k/N))` lie in `[-1, 1]`.
The zigzag of `σ` (`zsf N σ`) takes the values of `g` at the grid points (`prof_zsf_grid`), so
it is within `2/N` of `g` (`grid_close`), and its constraints `Dc p N σ` (`Fc_zsf`) are within
`2/N` of those of `g`, which vanish. The corrected slopes
`σ' = (σ + β sig1 + γ sig2)/(1 + |β| + |γ|)`, `β = -4 Dc 1`, `γ = 32 Dc 2 - 16 Dc 1`, have
`Dc p N σ' = 0` (`Dc_sig1`, `Dc_sig2`) and lie in `[-1, 1]`: the zigzag of `σ'` is a feasible
bang-bang profile, so `Jf ≤ M1val` (`bb_bound`), and it is within `210/N` of `g`, so
`∫ g² ≤ M1val + 420/N`.
-/

namespace PositiveSplitting.M1

open MeasureTheory Set Finset

theorem Dc_comb (p : Fin 3) (N : ℕ) (σ σ1 σ2 : ℕ → ℝ) (β γ c : ℝ) :
    Dc p N (fun k => (σ k + β * σ1 k + γ * σ2 k) / c) =
      (Dc p N σ + β * Dc p N σ1 + γ * Dc p N σ2) / c := by
  unfold Dc
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, sum_div]
  exact sum_congr rfl fun k _ => by ring

theorem abs_sub_le_of_lipschitz (f : ℝ → ℝ) (hf : LipschitzWith 1 f) (x y : ℝ) :
    |f x - f y| ≤ |x - y| := by
  have h := hf.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
  exact h

/-- Two 1-Lipschitz functions within `e` at the grid points are within `e + 2/N` on `[0, 1]`. -/
theorem grid_close (N : ℕ) (hN : 0 < N) (f1 f2 : ℝ → ℝ) (h1 : LipschitzWith 1 f1)
    (h2 : LipschitzWith 1 f2) (e : ℝ) (he : ∀ k ≤ N, |f1 ((k : ℝ) / N) - f2 ((k : ℝ) / N)| ≤ e)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |f1 t - f2 t| ≤ e + 2 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set k := ⌊t * N⌋₊ with hk
  have hk1 : (k : ℝ) ≤ t * N := Nat.floor_le (by nlinarith [ht.1])
  have hk2 : t * N < k + 1 := Nat.lt_floor_add_one _
  have hkN : k ≤ N := by
    have : (k : ℝ) ≤ N := hk1.trans (by nlinarith [ht.2])
    exact_mod_cast this
  have hd1 : (k : ℝ) / N ≤ t := by rw [div_le_iff₀ hN']; exact hk1
  have hd2 : t ≤ (k : ℝ) / N + 1 / N := by
    rw [← add_div, le_div_iff₀ hN']; linarith
  have hd : |t - k / N| ≤ 1 / N := by
    have : (0 : ℝ) ≤ 1 / N := by positivity
    rw [abs_le]; constructor <;> linarith
  have a1 := abs_sub_le_of_lipschitz f1 h1 t (k / N)
  have a2 := abs_sub_le_of_lipschitz f2 h2 (k / N) t
  rw [abs_sub_comm (k / N : ℝ) t] at a2
  have := he k hkN
  calc |f1 t - f2 t| = |(f1 t - f1 (k / N)) + (f1 (k / N) - f2 (k / N)) + (f2 (k / N) - f2 t)| := by
        ring_nf
    _ ≤ |f1 t - f1 (k / N)| + |f1 (k / N) - f2 (k / N)| + |f2 (k / N) - f2 t| :=
        abs_add_three _ _ _
    _ ≤ 1 / N + e + 1 / N := by linarith
    _ = e + 2 / N := by ring

theorem abs_le_one_of_lipschitz (f : ℝ → ℝ) (hf : LipschitzWith 1 f) (h0 : f 0 = 0) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) : |f t| ≤ 1 := by
  have := abs_sub_le_of_lipschitz f hf t 0
  rw [h0, sub_zero, sub_zero, abs_of_nonneg ht.1] at this
  exact this.trans ht.2

/-- A bound on `|∫₀¹ f|` from a pointwise bound on `[0, 1]`. -/
theorem abs_integral_le (f : ℝ → ℝ) (C : ℝ) (hC : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ C) :
    |∫ t in (0 : ℝ)..1, f t| ≤ C := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := f)
    (C := C) fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      exact hC t ⟨ht.1.le, ht.2⟩
  simpa using h

/-- The partial sums of the slopes of `g` are its values at the grid points. -/
theorem sum_slopes (g : ℝ → ℝ) (h0 : g 0 = 0) (N : ℕ) (hN : (0 : ℝ) < N) (k : ℕ) :
    (∑ j ∈ range k, N * (g (((j : ℝ) + 1) / N) - g ((j : ℝ) / N))) / N = g ((k : ℝ) / N) := by
  have e : ∀ j ∈ range k, N * (g (((j : ℝ) + 1) / N) - g ((j : ℝ) / N)) / N =
      g (((j + 1 : ℕ) : ℝ) / N) - g ((j : ℝ) / N) := by
    intro j _; push_cast; field_simp
  rw [sum_div, sum_congr rfl e, sum_range_sub (fun i : ℕ => g ((i : ℝ) / N)) k]
  simp [h0]

theorem m1_bound_N (g : ℝ → ℝ) (hg : LipschitzWith 1 g) (h0 : g 0 = 0) (h1 : g 1 = 0)
    (hm0 : ∫ t in (0 : ℝ)..1, g t = 0) (hm1 : ∫ t in (0 : ℝ)..1, t * g t = 0) (K : ℕ)
    (hK : 0 < K) : ∫ t in (0 : ℝ)..1, g t ^ 2 ≤ M1val + 420 / (4 * K) := by
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = 4 * K := ⟨_, rfl⟩
  have hN : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNK : (N : ℝ) = 4 * K := by rw [hNdef]; push_cast; ring
  have hgc : Continuous g := hg.continuous
  -- the slopes of `g`
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℕ → ℝ, σ = fun k : ℕ => N * (g (((k : ℝ) + 1) / N) - g ((k : ℝ) / N)) :=
    ⟨_, rfl⟩
  have hσ : ∀ k < N, |σ k| ≤ 1 := by
    intro k _
    have := abs_sub_le_of_lipschitz g hg (((k : ℝ) + 1) / N) ((k : ℝ) / N)
    rw [hσdef, abs_mul, abs_of_pos hN']
    calc (N : ℝ) * |g (((k : ℝ) + 1) / N) - g ((k : ℝ) / N)|
        ≤ N * |((k : ℝ) + 1) / N - (k : ℝ) / N| := mul_le_mul_of_nonneg_left this hN'.le
      _ = 1 := by
        rw [div_sub_div_same, add_sub_cancel_left, abs_of_pos (by positivity)]
        field_simp
  have hsumσ : ∀ k, (∑ j ∈ range k, σ j) / N = g ((k : ℝ) / N) := by
    intro k; rw [hσdef]; exact sum_slopes g h0 N hN' k
  -- the uncorrected zigzag, within `2/N` of `g`
  have hz0L : LipschitzWith 1 (prof (zsf N σ)) := lipschitz_prof _ (zsf_monotone N σ hσ)
  have hz0g : ∀ t ∈ Icc (0 : ℝ) 1, |prof (zsf N σ) t - g t| ≤ 2 / N := by
    intro t ht
    have := grid_close N hN (prof (zsf N σ)) g hz0L hg 0 (fun k hk => by
      rw [prof_zsf_grid N hN σ hσ k hk, hsumσ k, sub_self, abs_zero]) t ht
    linarith
  have hmem := zsf_mem N hN σ hσ
  have hD0 : Dc 0 N σ = 0 := by
    rw [← Fc_zsf N hN σ hσ 0]
    show F0 (zsf N σ) = 0
    rw [← prof_one _ fun i => (hmem i).2]
    have := prof_zsf_grid N hN σ hσ N le_rfl
    rw [div_self hN'.ne'] at this
    rw [this, hsumσ N, div_self hN'.ne', h1]
  have hD1 : |Dc 1 N σ| ≤ 2 / N := by
    have e : ∫ t in (0 : ℝ)..1, (prof (zsf N σ) t - g t) = Dc 1 N σ := by
      rw [intervalIntegral.integral_sub ((continuous_prof _).intervalIntegrable _ _)
        (hgc.intervalIntegrable _ _), hm0, sub_zero, integral_prof _ hmem,
        ← Fc_zsf N hN σ hσ 1]
      rfl
    rw [← e]
    exact abs_integral_le _ _ hz0g
  have hD2 : |Dc 2 N σ| ≤ 2 / N := by
    have e : ∫ t in (0 : ℝ)..1, (t * prof (zsf N σ) t - t * g t) = Dc 2 N σ := by
      have i3 : IntervalIntegrable (fun t => t * prof (zsf N σ) t) volume 0 1 :=
        (continuous_id.mul (continuous_prof _)).intervalIntegrable _ _
      have i4 : IntervalIntegrable (fun t => t * g t) volume 0 1 :=
        (continuous_id.mul hgc).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub i3 i4, hm1, sub_zero, integral_mul_prof _ hmem,
        ← Fc_zsf N hN σ hσ 2]
      rfl
    rw [← e]
    refine abs_integral_le _ _ fun t ht => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg ht.1]
    calc t * |prof (zsf N σ) t - g t| ≤ 1 * (2 / N) :=
          mul_le_mul ht.2 (hz0g t ht) (abs_nonneg _) zero_le_one
      _ = 2 / N := one_mul _
  -- the correction
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = -4 * Dc 1 N σ := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 32 * Dc 2 N σ - 16 * Dc 1 N σ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 + |β| + |γ| := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by rw [hc]; linarith [abs_nonneg β, abs_nonneg γ]
  have hc0 : 0 < c := by linarith
  have hβb : |β| ≤ 8 / N := by
    rw [hβ, abs_mul, show |(-4 : ℝ)| = 4 by norm_num]
    calc 4 * |Dc 1 N σ| ≤ 4 * (2 / N) := mul_le_mul_of_nonneg_left hD1 (by norm_num)
      _ = 8 / N := by ring
  have hγb : |γ| ≤ 96 / N := by
    rw [hγ]
    calc |32 * Dc 2 N σ - 16 * Dc 1 N σ| ≤ |32 * Dc 2 N σ| + |16 * Dc 1 N σ| := abs_sub _ _
      _ = 32 * |Dc 2 N σ| + 16 * |Dc 1 N σ| := by rw [abs_mul, abs_mul]; norm_num
      _ ≤ 32 * (2 / N) + 16 * (2 / N) :=
          add_le_add (mul_le_mul_of_nonneg_left hD2 (by norm_num))
            (mul_le_mul_of_nonneg_left hD1 (by norm_num))
      _ = 96 / N := by ring
  obtain ⟨σ', hσ'def⟩ : ∃ σ' : ℕ → ℝ, σ' = fun k => (σ k + β * sig1 K k + γ * sig2 K k) / c :=
    ⟨_, rfl⟩
  have hσ' : ∀ k < N, |σ' k| ≤ 1 := by
    intro k hk
    rw [hσ'def]
    simp only
    rw [abs_div, abs_of_pos hc0, div_le_one hc0]
    have a1 := hσ k hk
    have a2 := mul_le_mul_of_nonneg_left (abs_sig1_le K k) (abs_nonneg β)
    have a3 := mul_le_mul_of_nonneg_left (abs_sig2_le K k) (abs_nonneg γ)
    calc |σ k + β * sig1 K k + γ * sig2 K k| ≤ |σ k| + |β * sig1 K k| + |γ * sig2 K k| :=
          abs_add_three _ _ _
      _ = |σ k| + |β| * |sig1 K k| + |γ| * |sig2 K k| := by rw [abs_mul, abs_mul]
      _ ≤ 1 + |β| * 1 + |γ| * 1 := by linarith
      _ = c := by rw [hc]; ring
  have hfeas : ∀ p, Fc p (zsf N σ') = 0 := by
    intro p
    rw [Fc_zsf N hN σ' hσ', hσ'def, Dc_comb]
    obtain ⟨a0, a1, a2⟩ := Dc_sig1 K hK
    obtain ⟨b0, b1, b2⟩ := Dc_sig2 K hK
    rw [← hNdef] at a0 a1 a2 b0 b1 b2
    fin_cases p
    · show (Dc 0 N σ + β * Dc 0 N (sig1 K) + γ * Dc 0 N (sig2 K)) / c = 0
      rw [hD0, a0, b0]; simp
    · show (Dc 1 N σ + β * Dc 1 N (sig1 K) + γ * Dc 1 N (sig2 K)) / c = 0
      rw [a1, b1, hβ]; ring
    · show (Dc 2 N σ + β * Dc 2 N (sig1 K) + γ * Dc 2 N (sig2 K)) / c = 0
      rw [a2, b2, hγ, hβ]; ring
  -- the feasible zigzag
  have hJ := bb_bound (4 * N) (zsf N σ') (zsf_monotone N σ' hσ') (zsf_mem N hN σ' hσ') hfeas
  have hzL : LipschitzWith 1 (prof (zsf N σ')) := lipschitz_prof _ (zsf_monotone N σ' hσ')
  have hz00 : prof (zsf N σ') 0 = 0 := prof_zero _ fun i => (zsf_mem N hN σ' hσ' i).1
  have hlin : ∀ k, ∑ j ∈ range k, σ' j = (∑ j ∈ range k, σ j + β * ∑ j ∈ range k, sig1 K j +
      γ * ∑ j ∈ range k, sig2 K j) / c := by
    intro k
    rw [hσ'def, ← sum_div, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  have hgrid : ∀ k ≤ N, |prof (zsf N σ') ((k : ℝ) / N) - g ((k : ℝ) / N)| ≤ 2 * (|β| + |γ|) := by
    intro k hk
    obtain ⟨Y1, hY1d⟩ : ∃ Y1 : ℝ, Y1 = (∑ j ∈ range k, sig1 K j) / N := ⟨_, rfl⟩
    obtain ⟨Y2, hY2d⟩ : ∃ Y2 : ℝ, Y2 = (∑ j ∈ range k, sig2 K j) / N := ⟨_, rfl⟩
    have hY1 : |Y1| ≤ 1 := by
      rw [hY1d, abs_div, abs_of_pos hN', div_le_one hN']
      calc |∑ j ∈ range k, sig1 K j| ≤ ∑ j ∈ range k, |sig1 K j| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ range k, (1 : ℝ) := sum_le_sum fun j _ => abs_sig1_le K j
        _ ≤ N := by simp; exact_mod_cast hk
    have hY2 : |Y2| ≤ 1 := by
      rw [hY2d, abs_div, abs_of_pos hN', div_le_one hN']
      calc |∑ j ∈ range k, sig2 K j| ≤ ∑ j ∈ range k, |sig2 K j| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ range k, (1 : ℝ) := sum_le_sum fun j _ => abs_sig2_le K j
        _ ≤ N := by simp; exact_mod_cast hk
    obtain ⟨y, hyd⟩ : ∃ y : ℝ, y = g ((k : ℝ) / N) := ⟨_, rfl⟩
    have hgk : |y| ≤ 1 := by
      rw [hyd]
      exact abs_le_one_of_lipschitz g hg h0 ((k : ℝ) / N)
        ⟨by positivity, by rw [div_le_one hN']; exact_mod_cast hk⟩
    have hzk : prof (zsf N σ') ((k : ℝ) / N) = (y + β * Y1 + γ * Y2) / c := by
      rw [prof_zsf_grid N hN σ' hσ' k hk, hlin k, hyd, ← hsumσ k, hY1d, hY2d]
      field_simp
    rw [hzk, ← hyd, div_sub' hc0.ne', abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
    have e : y + β * Y1 + γ * Y2 - c * y = β * Y1 + γ * Y2 - (|β| + |γ|) * y := by rw [hc]; ring
    rw [e]
    have b1 : |β * Y1| ≤ |β| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg β) hY1
    have b2 : |γ * Y2| ≤ |γ| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg γ) hY2
    have b3 : |(|β| + |γ|) * y| ≤ |β| + |γ| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |β| + |γ|)]
      exact mul_le_of_le_one_right (by positivity) hgk
    have tri := abs_add_three (β * Y1) (γ * Y2) (-((|β| + |γ|) * y))
    rw [abs_neg, ← sub_eq_add_neg] at tri
    have hs : 0 ≤ |β| + |γ| := by positivity
    nlinarith
  have hzg : ∀ t ∈ Icc (0 : ℝ) 1, |prof (zsf N σ') t - g t| ≤ 210 / N := by
    intro t ht
    have h := grid_close N hN (prof (zsf N σ')) g hzL hg _ hgrid t ht
    have : 2 * (|β| + |γ|) ≤ 208 / N := by
      calc 2 * (|β| + |γ|) ≤ 2 * (8 / N + 96 / N) := by linarith
        _ = 208 / N := by ring
    calc |prof (zsf N σ') t - g t| ≤ 2 * (|β| + |γ|) + 2 / N := h
      _ ≤ 208 / N + 2 / N := by linarith
      _ = 210 / N := by ring
  -- `∫ g² ≤ Jf + 420/N`
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, g t ^ 2 - prof (zsf N σ') t * prof (zsf N σ') t ≤ 420 / N := by
    intro t ht
    have hzt := abs_le_one_of_lipschitz _ hzL hz00 t ht
    have hgt := abs_le_one_of_lipschitz g hg h0 t ht
    have hd := hzg t ht
    have e : g t ^ 2 - prof (zsf N σ') t * prof (zsf N σ') t =
        (g t - prof (zsf N σ') t) * (g t + prof (zsf N σ') t) := by ring
    rw [e]
    have hs : |g t + prof (zsf N σ') t| ≤ 2 := by
      calc |g t + prof (zsf N σ') t| ≤ |g t| + |prof (zsf N σ') t| := abs_add_le _ _
        _ ≤ 2 := by linarith
    calc (g t - prof (zsf N σ') t) * (g t + prof (zsf N σ') t)
        ≤ |(g t - prof (zsf N σ') t) * (g t + prof (zsf N σ') t)| := le_abs_self _
      _ = |prof (zsf N σ') t - g t| * |g t + prof (zsf N σ') t| := by rw [abs_mul, abs_sub_comm]
      _ ≤ (210 / N) * 2 := mul_le_mul hd hs (abs_nonneg _) (by positivity)
      _ = 420 / N := by ring
  have i1 : IntervalIntegrable (fun t => g t ^ 2) volume 0 1 := (hgc.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => prof (zsf N σ') t * prof (zsf N σ') t) volume 0 1 :=
    ((continuous_prof _).mul (continuous_prof _)).intervalIntegrable _ _
  have hint : (∫ t in (0 : ℝ)..1, g t ^ 2) - Jf (zsf N σ') ≤ 420 / N := by
    unfold Jf
    rw [← intervalIntegral.integral_sub i1 i2]
    have := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one (i1.sub i2)
      (intervalIntegrable_const (c := 420 / (N : ℝ))) hpt
    simpa using this
  rw [hNK] at hint
  linarith

theorem m1_bound (g : ℝ → ℝ) (hg : LipschitzWith 1 g) (h0 : g 0 = 0) (h1 : g 1 = 0)
    (hm0 : ∫ t in (0 : ℝ)..1, g t = 0) (hm1 : ∫ t in (0 : ℝ)..1, t * g t = 0) :
    ∫ t in (0 : ℝ)..1, g t ^ 2 ≤ (3 * Real.sqrt 2 - 4) / 24 := by
  show _ ≤ M1val
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (105 / ε)
  have hK0 : 0 < K := by
    have : (0 : ℝ) < K := (div_pos (by norm_num) hε).trans hK
    exact_mod_cast this
  have h := m1_bound_N g hg h0 h1 hm0 hm1 K hK0
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK0
  have : 420 / (4 * (K : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hK
    linarith
  linarith

end PositiveSplitting.M1
