/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

/-!
# The arguments of the members (Proposition 9.4 step (3))

Step (3) of the proof of Proposition 9.4 of the paper. A coefficient of the normalised member `n` is
`z = λ (1 + ζ_n / n) / κ_n` with `λ > 0`, `κ_n = q n - 1/2 + V_n / (2 n)` (the coefficient sum),
`ζ_n = u Y_n + φ W_n` and `V_n = 3 Y_n - W_n` convergent. With `w = (1 + ζ_n/n) / (1 + ξ_n)`,
`ξ_n = V_n / (2 n (q n - 1/2))`, one has `z = (λ / (q n - 1/2)) w` and `n (w - 1) → ζ_0`, so
`q n |Im w| → q |Im ζ_0|` and `Re w → 1`: if `q |Im ζ_0| < c`, then eventually `0 < Re z` and
`|Im z| ≤ c / (q n) Re z`.
-/

namespace PositiveSplitting.K3

open Filter Topology

theorem sector_nxi_tendsto (q : ℝ) (hq : 0 < q) (V : ℕ → ℂ) (V0 : ℂ)
    (hV : Tendsto V atTop (𝓝 V0)) :
    Tendsto (fun n : ℕ => (n : ℂ) * (V n / (2 * n * ((q * n - 1 / 2 : ℝ) : ℂ)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => q * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hq
  have h2 : Tendsto (fun n : ℕ => q * (n : ℝ) - 1 / 2) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-(1 / 2 : ℝ)) h1
  have h3 : Tendsto (fun n : ℕ => 2 * (q * (n : ℝ) - 1 / 2)) atTop atTop :=
    h2.const_mul_atTop (by norm_num)
  have h4 : Tendsto (fun n : ℕ => (2 * (q * (n : ℝ) - 1 / 2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h3
  have h5 : Tendsto (fun n : ℕ => (((2 * (q * (n : ℝ) - 1 / 2))⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp h4
    rwa [Complex.ofReal_zero] at this
  have h6 := hV.mul h5
  rw [mul_zero] at h6
  refine h6.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  push_cast
  field_simp

theorem sector_xi_tendsto (q : ℝ) (hq : 0 < q) (V : ℕ → ℂ) (V0 : ℂ)
    (hV : Tendsto V atTop (𝓝 V0)) :
    Tendsto (fun n : ℕ => V n / (2 * n * ((q * n - 1 / 2 : ℝ) : ℂ))) atTop (𝓝 0) := by
  have h1 := sector_nxi_tendsto q hq V V0 hV
  have h2 : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h3 := h2.mul h1
  rw [zero_mul] at h3
  refine h3.congr (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp

theorem sector_T_tendsto (ζ ξ : ℕ → ℂ) (ζ0 : ℂ) (hζ : Tendsto ζ atTop (𝓝 ζ0))
    (hξ : Tendsto ξ atTop (𝓝 0)) (hnξ : Tendsto (fun n : ℕ => (n : ℂ) * ξ n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (ζ n - n * ξ n) / (1 + ξ n)) atTop (𝓝 ζ0) := by
  have h1 : Tendsto (fun n : ℕ => ζ n - n * ξ n) atTop (𝓝 (ζ0 - 0)) := hζ.sub hnξ
  have h2 : Tendsto (fun n : ℕ => 1 + ξ n) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hξ
  have h3 := h1.div h2 (by norm_num)
  rwa [sub_zero, add_zero, div_one] at h3

theorem sector_key (lam R N ζ V ξ : ℂ) (hN : N ≠ 0) (hR : R ≠ 0)
    (hξ : ξ = V / (2 * N * R)) (h1 : 1 + ξ ≠ 0) :
    lam * (1 + ζ / N) / (R + V / (2 * N)) = lam / R * (1 + (ζ - N * ξ) / (1 + ξ) / N) := by
  have hD : R + V / (2 * N) = R * (1 + ξ) := by
    rw [hξ]
    field_simp
  rw [hD]
  field_simp
  ring

theorem sector_of_tendsto (q c : ℝ) (hq : 0 < q) (ζ V : ℕ → ℂ) (ζ0 V0 : ℂ)
    (hζ : Tendsto ζ atTop (𝓝 ζ0)) (hV : Tendsto V atTop (𝓝 V0)) (hc : q * |ζ0.im| < c) :
    ∀ᶠ n : ℕ in atTop, ∀ lam : ℝ, 0 < lam →
      0 < ((lam : ℂ) * (1 + ζ n / n) / ((q : ℂ) * n - 1 / 2 + V n / (2 * n))).re ∧
      |((lam : ℂ) * (1 + ζ n / n) / ((q : ℂ) * n - 1 / 2 + V n / (2 * n))).im| ≤
        c / (q * n) * ((lam : ℂ) * (1 + ζ n / n) / ((q : ℂ) * n - 1 / 2 + V n / (2 * n))).re := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℕ → ℂ, ∀ n, ξ n = V n / (2 * n * ((q * n - 1 / 2 : ℝ) : ℂ)) :=
    ⟨fun n => V n / (2 * n * ((q * n - 1 / 2 : ℝ) : ℂ)), fun n => rfl⟩
  have hξ0 : Tendsto ξ atTop (𝓝 0) :=
    (sector_xi_tendsto q hq V V0 hV).congr (fun n => (hξ n).symm)
  have hnξ : Tendsto (fun n : ℕ => (n : ℂ) * ξ n) atTop (𝓝 0) :=
    (sector_nxi_tendsto q hq V V0 hV).congr (fun n => by simp only [hξ n])
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℂ, ∀ n, T n = (ζ n - n * ξ n) / (1 + ξ n) :=
    ⟨fun n => (ζ n - n * ξ n) / (1 + ξ n), fun n => rfl⟩
  have hTlim : Tendsto T atTop (𝓝 ζ0) :=
    (sector_T_tendsto ζ ξ ζ0 hζ hξ0 hnξ).congr (fun n => (hT n).symm)
  have e1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have e2 : ∀ᶠ n : ℕ in atTop, 1 < q * (n : ℝ) := by
    have h : Tendsto (fun n : ℕ => q * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hq
    exact h.eventually_gt_atTop 1
  have e3 : ∀ᶠ n : ℕ in atTop, 1 + ξ n ≠ 0 := by
    have h : Tendsto (fun n : ℕ => 1 + ξ n) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hξ0
    exact h.eventually_ne (by norm_num)
  have hTre : Tendsto (fun n : ℕ => (T n).re / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (T n).re) atTop (𝓝 ζ0.re) :=
      (Complex.continuous_re.tendsto ζ0).comp hTlim
    have h2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have h3 := h1.mul h2
    rw [mul_zero] at h3
    simpa only [div_eq_mul_inv] using h3
  have hImT : Tendsto (fun n : ℕ => (T n).im) atTop (𝓝 ζ0.im) :=
    (Complex.continuous_im.tendsto ζ0).comp hTlim
  have e4 : ∀ᶠ n : ℕ in atTop, 0 < 1 + (T n).re / (n : ℝ) := by
    have h : Tendsto (fun n : ℕ => 1 + (T n).re / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hTre
    exact h.eventually (lt_mem_nhds (by norm_num))
  have e5 : ∀ᶠ n : ℕ in atTop, q * |(T n).im| < c * (1 + (T n).re / (n : ℝ)) := by
    have hA : Tendsto (fun n : ℕ => q * |(T n).im|) atTop (𝓝 (q * |ζ0.im|)) :=
      Tendsto.const_mul q ((continuous_abs.tendsto ζ0.im).comp hImT)
    have hB : Tendsto (fun n : ℕ => c * (1 + (T n).re / (n : ℝ))) atTop (𝓝 (c * (1 + 0))) :=
      Tendsto.const_mul c (tendsto_const_nhds.add hTre)
    rw [add_zero, mul_one] at hB
    exact hA.eventually_lt hB hc
  filter_upwards [e1, e2, e3, e4, e5] with n hn1 hn2 hn3 hn4 hn5
  intro lam hlam
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hRpos : 0 < q * (n : ℝ) - 1 / 2 := by linarith
  have hRC : ((q * (n : ℝ) - 1 / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hRpos.ne'
  have hkey : (lam : ℂ) * (1 + ζ n / n) / ((q : ℂ) * n - 1 / 2 + V n / (2 * n))
      = ((lam / (q * (n : ℝ) - 1 / 2) : ℝ) : ℂ) * (1 + T n / n) := by
    have hD : (q : ℂ) * n - 1 / 2 + V n / (2 * n)
        = ((q * (n : ℝ) - 1 / 2 : ℝ) : ℂ) + V n / (2 * n) := by
      push_cast
      try ring
    rw [hD, Complex.ofReal_div, hT n]
    exact sector_key (lam : ℂ) ((q * (n : ℝ) - 1 / 2 : ℝ) : ℂ) (n : ℂ) (ζ n) (V n) (ξ n)
      hn0 hRC (hξ n) hn3
  have hk_pos : 0 < lam / (q * (n : ℝ) - 1 / 2) := div_pos hlam hRpos
  have hre : (1 + T n / (n : ℂ)).re = 1 + (T n).re / (n : ℝ) := by simp
  have him : (1 + T n / (n : ℂ)).im = (T n).im / (n : ℝ) := by simp
  have hfin : |(T n).im| / (n : ℝ) ≤ c * (1 + (T n).re / (n : ℝ)) / (q * (n : ℝ)) := by
    rw [div_le_div_iff₀ hnR (mul_pos hq hnR)]
    nlinarith [mul_lt_mul_of_pos_right hn5 hnR]
  rw [hkey, Complex.re_ofReal_mul, Complex.im_ofReal_mul, hre, him]
  generalize lam / (q * (n : ℝ) - 1 / 2) = k at hk_pos ⊢
  refine ⟨mul_pos hk_pos hn4, ?_⟩
  rw [abs_mul, abs_of_pos hk_pos, abs_div, abs_of_pos hnR]
  have h := mul_le_mul_of_nonneg_left hfin hk_pos.le
  have e : c / (q * (n : ℝ)) * (k * (1 + (T n).re / (n : ℝ)))
      = k * (c * (1 + (T n).re / (n : ℝ)) / (q * (n : ℝ))) := by ring
  rw [e]
  exact h

end PositiveSplitting.K3
