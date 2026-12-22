/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# The angle forms of the slope statements

Each lemma takes a slope statement of `PositiveSplitting.ChallengeStages` as a hypothesis, for an
arbitrary property `P s a` of the coefficients in place of the order condition, and gives its
angle form: the sector `|Im a| ≤ ε Re a` with `ε = tan θ` is `a ≠ 0, |arg a| ≤ θ`
(`sector_iff_arg_aux`), and `θ ≤ tan θ ≤ θ / (1 - θ^2/2)` compares `1/θ` with `1/tan θ`.

* `liminf_arg_of`: from `(K - δ)/ε ≤ s` for small slopes to `(K - δ)/θ ≤ s` for small angles
  (`stages_liminf_two_arg`).
* `upper_every_arg_of`: from `s ≤ C (1 + 1/ε)` for every slope to `s ≤ |C| (π/2 + 1)/θ` for
  every angle in `(0, π/2)` (`stages_upper_every_arg`); the intermediate bound
  `s ≤ |C| (1 + 1/tan θ)` is `upper_every_cot`.
* `upper_lim_arg_of`: from `s ≤ (L + δ)/ε` for small slopes to `s ≤ (L + δ)/θ` for small angles
  (`stages_upper_lim_arg`).
-/

namespace PositiveSplitting.Stages

/-- `tan θ (1 - θ^2/2) ≤ θ` on `[0, π/2)`. -/
theorem tan_mul_one_sub_le (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < Real.pi / 2) :
    Real.tan θ * (1 - θ ^ 2 / 2) ≤ θ := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have ht : 0 ≤ Real.tan θ := h0.trans (Real.le_tan h0 h1)
  calc Real.tan θ * (1 - θ ^ 2 / 2) ≤ Real.tan θ * Real.cos θ :=
        mul_le_mul_of_nonneg_left Real.one_sub_sq_div_two_le_cos ht
    _ = Real.sin θ := by rw [Real.tan_eq_sin_div_cos]; field_simp
    _ ≤ θ := Real.sin_le h0

/-- `tan θ ≤ 2 θ` on `[0, 1)`. -/
theorem tan_le_two_mul (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) : Real.tan θ ≤ 2 * θ := by
  have hpi : θ < Real.pi / 2 := lt_of_lt_of_le h1 Real.one_le_pi_div_two
  have ht : 0 ≤ Real.tan θ := h0.trans (Real.le_tan h0 hpi)
  have hm := tan_mul_one_sub_le θ h0 hpi
  have hh : Real.tan θ * (1 / 2) ≤ Real.tan θ * (1 - θ ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) ht
  linarith

theorem liminf_arg_of {k : ℕ} (P : (s : ℕ) → (Fin s → Fin k → ℂ) → Prop) (K : ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) → P s a → (K - δ) / ε ≤ s)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ θ₀ > 0, ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∀ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) → P s a → (K - δ) / θ ≤ s := by
  obtain ⟨ε₀, hε₀, hε⟩ := h (δ / 2) (by positivity)
  by_cases hK : K - δ ≤ 0
  · refine ⟨1, one_pos, fun θ hθ _ s a _ _ => ?_⟩
    exact (div_nonpos_of_nonpos_of_nonneg hK hθ.le).trans (Nat.cast_nonneg s)
  replace hK : 0 < K - δ := not_le.mp hK
  have hB : 0 < K - δ / 2 := by linarith
  refine ⟨min 1 (min (ε₀ / 2) (δ / (2 * (K - δ / 2)))),
    lt_min one_pos (lt_min (by linarith) (div_pos hδ (by linarith))), ?_⟩
  intro θ hθ hθ0 s a ha hP
  have hθ1 : θ < 1 := lt_of_lt_of_le hθ0 (min_le_left _ _)
  have hθe : θ < ε₀ / 2 := lt_of_lt_of_le hθ0 ((min_le_right _ _).trans (min_le_left _ _))
  have hθd : θ < δ / (2 * (K - δ / 2)) :=
    lt_of_lt_of_le hθ0 ((min_le_right _ _).trans (min_le_right _ _))
  have hpi : θ < Real.pi / 2 := lt_of_lt_of_le hθ1 Real.one_le_pi_div_two
  have ht : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ hpi
  have hte : Real.tan θ < ε₀ := by linarith [tan_le_two_mul θ hθ.le hθ1]
  have hs := hε (Real.tan θ) ht hte s a
    (fun i j => (sector_iff_arg_aux θ hθ.le hpi (a i j)).1 (ha i j)) hP
  refine le_trans ?_ hs
  have hm := tan_mul_one_sub_le θ hθ.le hpi
  have h1 : (K - δ / 2) * θ ^ 2 ≤ δ := by
    have hsq : θ ^ 2 ≤ θ := by nlinarith
    have hd : θ * (2 * (K - δ / 2)) < δ := (lt_div_iff₀ (by linarith)).1 hθd
    nlinarith
  have h2 : K - δ ≤ (K - δ / 2) * (1 - θ ^ 2 / 2) := by nlinarith
  have h3 : (K - δ) * Real.tan θ ≤ (K - δ / 2) * θ :=
    calc (K - δ) * Real.tan θ ≤ (K - δ / 2) * (1 - θ ^ 2 / 2) * Real.tan θ :=
          mul_le_mul_of_nonneg_right h2 ht.le
      _ = (K - δ / 2) * (Real.tan θ * (1 - θ ^ 2 / 2)) := by ring
      _ ≤ (K - δ / 2) * θ := mul_le_mul_of_nonneg_left hm hB.le
  rw [div_le_div_iff₀ hθ ht]
  exact h3

/-- `s ≤ C (1 + 1/tan θ)` for every angle in `(0, π/2)`, from the slope form at `ε = tan θ`. -/
theorem upper_every_cot {k : ℕ} (P : (s : ℕ) → (Fin s → Fin k → ℂ) → Prop) (C : ℝ)
    (hC : ∀ ε : ℝ, 0 < ε → ∃ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (s : ℝ) ≤ C * (1 + 1 / ε) ∧ (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧
        P s a)
    (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < Real.pi / 2) :
    ∃ (s : ℕ) (a : Fin s → Fin k → ℂ), (s : ℝ) ≤ C * (1 + 1 / Real.tan θ) ∧
      (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) ∧ P s a := by
  have ht : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ hθ'
  obtain ⟨s, a, hs, ha, hP⟩ := hC (Real.tan θ) ht
  exact ⟨s, a, hs, fun i j => (sector_iff_arg_aux θ hθ.le hθ' (a i j)).2 (ha i j), hP⟩

theorem upper_every_arg_of {k : ℕ} (P : (s : ℕ) → (Fin s → Fin k → ℂ) → Prop)
    (h : ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∃ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (s : ℝ) ≤ C * (1 + 1 / ε) ∧ (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧
        P s a) :
    ∃ C : ℝ, ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 → ∃ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (s : ℝ) ≤ C / θ ∧ (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) ∧ P s a := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C| * (Real.pi / 2 + 1), fun θ hθ hθ' => ?_⟩
  obtain ⟨s, a, hs, ha, hP⟩ := upper_every_cot P C hC θ hθ hθ'
  refine ⟨s, a, ?_, ha, hP⟩
  have ht : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ hθ'
  have h1 : 1 / Real.tan θ ≤ 1 / θ := one_div_le_one_div_of_le hθ (Real.le_tan hθ.le hθ')
  have h2 : 1 ≤ (Real.pi / 2) / θ := by rw [le_div_iff₀ hθ]; linarith
  calc (s : ℝ) ≤ C * (1 + 1 / Real.tan θ) := hs
    _ ≤ |C| * (1 + 1 / Real.tan θ) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * ((Real.pi / 2) / θ + 1 / θ) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    _ = |C| * (Real.pi / 2 + 1) / θ := by ring

theorem upper_lim_arg_of {k : ℕ} (P : (s : ℕ) → (Fin s → Fin k → ℂ) → Prop) (L : ℝ)
    (hL : 0 ≤ L)
    (h : ∀ δ : ℝ, 0 < δ → ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (s : ℝ) ≤ (L + δ) / ε ∧ (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧ P s a)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ θ₀ > 0, ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (s : ℝ) ≤ (L + δ) / θ ∧ (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) ∧ P s a := by
  obtain ⟨ε₀, hε₀, hε⟩ := h δ hδ
  refine ⟨min 1 (ε₀ / 2), lt_min one_pos (by linarith), fun θ hθ hθ0 => ?_⟩
  have hθ1 : θ < 1 := lt_of_lt_of_le hθ0 (min_le_left _ _)
  have hθe : θ < ε₀ / 2 := lt_of_lt_of_le hθ0 (min_le_right _ _)
  have hpi : θ < Real.pi / 2 := lt_of_lt_of_le hθ1 Real.one_le_pi_div_two
  have ht : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ hpi
  have hte : Real.tan θ < ε₀ := by linarith [tan_le_two_mul θ hθ.le hθ1]
  obtain ⟨s, a, hs, ha, hP⟩ := hε (Real.tan θ) ht hte
  refine ⟨s, a, hs.trans ?_, fun i j => (sector_iff_arg_aux θ hθ.le hpi (a i j)).2 (ha i j), hP⟩
  exact div_le_div_of_nonneg_left (by linarith) hθ (Real.le_tan hθ.le hpi)

end PositiveSplitting.Stages
