/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
# From the members of one design to every small slope

The step from one design to every small slope in the proof of Theorem 9.1 of the paper: if every `n ≥ n0` has a method with `q n` stages and
every coefficient in the sector of slope `L / (q n)`, then for every `δ > 0` and every small
`ε > 0` some method has at most `(L + δ)/ε` stages and every coefficient in the sector of slope
`ε` (take `n = ⌈L / (q ε)⌉`; then `L / (q n) ≤ ε` and `q n < L/ε + q ≤ (L + δ)/ε` once
`ε ≤ δ / q`). The property `P` stands for the order condition.
-/

namespace PositiveSplitting.K3

theorem lemmaT_eps_pos (q : ℕ) (hq : 0 < q) (L δ : ℝ) (hL : 0 < L) (hδ : 0 < δ) (n0 : ℕ) :
    0 < min (δ / q) (L / ((q : ℝ) * ((n0 : ℝ) + 1))) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  refine lt_min (div_pos hδ hqR) (div_pos hL (mul_pos hqR ?_))
  positivity

theorem upper_of_family (P : (s : ℕ) → (Fin s → Fin 2 → ℂ) → Prop) (q : ℕ) (hq : 0 < q)
    (L : ℝ) (hL : 0 < L) (n0 : ℕ)
    (hfam : ∀ n : ℕ, n0 ≤ n → ∃ a : Fin (q * n) → Fin 2 → ℂ,
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ L / ((q : ℝ) * n) * (a i j).re) ∧ P (q * n) a)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ (s : ℕ) (a : Fin s → Fin 2 → ℂ),
      (s : ℝ) ≤ (L + δ) / ε ∧
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧ P s a := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨min (δ / q) (L / ((q : ℝ) * ((n0 : ℝ) + 1))),
    lemmaT_eps_pos q hq L δ hL hδ n0, ?_⟩
  intro ε hε hε0
  have hεq : ε < δ / q := lt_of_lt_of_le hε0 (min_le_left _ _)
  have hεL : ε < L / ((q : ℝ) * ((n0 : ℝ) + 1)) := lt_of_lt_of_le hε0 (min_le_right _ _)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = L / ((q : ℝ) * ε) := ⟨_, rfl⟩
  have hqε : (0 : ℝ) < (q : ℝ) * ε := mul_pos hqR hε
  have hxpos : 0 < x := by rw [hx]; exact div_pos hL hqε
  have hqεx : (q : ℝ) * ε * x = L := by
    rw [hx]
    field_simp
  have hc : (0 : ℝ) < (q : ℝ) * ((n0 : ℝ) + 1) := mul_pos hqR (by positivity)
  have hx0 : (n0 : ℝ) + 1 < x := by
    have h1 : ε * ((q : ℝ) * ((n0 : ℝ) + 1)) < L := (lt_div_iff₀ hc).1 hεL
    rw [hx, lt_div_iff₀ hqε]
    nlinarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈x⌉₊ := ⟨_, rfl⟩
  have hxn : x ≤ (n : ℝ) := by
    rw [hn]
    exact Nat.le_ceil x
  have hnx : (n : ℝ) < x + 1 := by
    rw [hn]
    exact Nat.ceil_lt_add_one hxpos.le
  have hn0R : (n0 : ℝ) ≤ n := by linarith
  have hn0 : n0 ≤ n := by exact_mod_cast hn0R
  have hnpos : (0 : ℝ) < n := by
    have h0 : (0 : ℝ) ≤ n0 := Nat.cast_nonneg n0
    linarith
  obtain ⟨a, ha, hP⟩ := hfam n hn0
  refine ⟨q * n, a, ?_, ?_, hP⟩
  · have hqδ : (q : ℝ) * ε ≤ δ := by
      have h2 : ε * (q : ℝ) < δ := (lt_div_iff₀ hqR).1 hεq
      nlinarith
    have h1 : (q : ℝ) * ε * n ≤ (q : ℝ) * ε * (x + 1) :=
      mul_le_mul_of_nonneg_left hnx.le hqε.le
    push_cast
    rw [le_div_iff₀ hε]
    nlinarith
  · intro i j
    obtain ⟨h0, h1⟩ := ha i j
    refine ⟨h0, h1.trans (mul_le_mul_of_nonneg_right ?_ h0.le)⟩
    have h3 : (q : ℝ) * ε * x ≤ (q : ℝ) * ε * n :=
      mul_le_mul_of_nonneg_left hxn hqε.le
    rw [div_le_iff₀ (mul_pos hqR hnpos)]
    nlinarith

end PositiveSplitting.K3
