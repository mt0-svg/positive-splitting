/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Upper
public import PositiveSplitting.Stages.TbGen

@[expose] public section

/-!
# The upper constant for small angles

Section 7 of the paper at `n1 = 10^8`: for `0 ≤ e ≤ 1/10^8` the root of the contraction of
`Stages.Root` lies within `rad8 = 1.638e-11` of the centre (`exists_root_near`, `const_bound8`: the
constant terms are at most `rad8 / 2` there), and with this radius `82 n Tb(n) ≤ 82 n1 Tb(n1) ≤
1.436745` for `n ≥ n1` (`tb_mono_gen`, `tb8`). The numbers were computed with PARI/GP
(`82 n1 Tb(n1) = 1.43674497375`; `n1 = 10^7` gives `1.43674500029`, above `1.436745`).

* `stages_upper_lim_aux`: for `n ≥ 10^8`, `82 n` stages and slope `1.436745 / (82 n)`.
* `stages_upper_lim_main`: `ε₀ = min (δ/82) (1/(82 · 10^8))`, `n = ⌈1.436745 / (82 ε)⌉`.
-/

namespace PositiveSplitting.Stages

open Complex Finset Cert

noncomputable section

/-- The radius at `n1 = 10^8`, `up(2 max_i Σ_j cu i 0 j 10^(-8 j), 15)`. -/
def rad8 : ℚ := 819 / 50000000000000

theorem const_bound8 : ∀ i, ∑ j : Fin 5, cu i 0 j * (1 / 10 ^ 8) ^ (j : ℕ) ≤ rad8 / 2 := by
  decide +kernel

theorem tb8 : xf (KG rad8) (10 ^ 8) < 1 ∧
    t1f (2 * rad8) (ibG rad8) (10 ^ 8) * t2f (KG rad8) (10 ^ 8) < 1 ∧
    82 * 10 ^ 8 * tbf (2 * rad8) (ibG rad8) (KG rad8) (10 ^ 8) ≤ 1436745 / 1000000 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold xf KG rad8 yh wh
    push_cast
    norm_num
  · unfold t1f t2f xf KG ibG rad8 yh wh
    push_cast
    norm_num
  · unfold tbf t1f t2f xf KG ibG rad8 yh wh
    push_cast
    norm_num

theorem stages_upper_lim_aux (n : ℕ) (hn : 10 ^ 8 ≤ n) :
    ∃ a : Fin (82 * n) → Fin 2 → ℂ,
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ 1436745 / 1000000 / (82 * n) * (a i j).re) ∧
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 := by
  have hn8 : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn3 : 3 ≤ n := le_trans (by norm_num) hn
  have hr : (0 : ℝ) ≤ (rad8 : ℝ) := by unfold rad8; norm_num
  have hr3 : 2 * (rad8 : ℝ) < 3 := by unfold rad8; norm_num
  obtain ⟨hx1, h12, h8⟩ := tb8
  have hib : 0 ≤ ibG rad8 := by unfold ibG; linarith [yh_pos, wh_pos]
  have hK : 0 ≤ KG rad8 := by unfold KG; linarith [yh_pos, wh_pos]
  obtain ⟨h1, h2, h3, h4, h5⟩ := tb_mono_gen (2 * rad8) (ibG rad8) (KG rad8) n (10 ^ 8)
    (by linarith) hib hK (by norm_num) hn8 hr3 hx1 h12
  have htb : tbf (2 * rad8) (ibG rad8) (KG rad8) n ≤ 1436745 / 1000000 / (82 * n) := by
    rw [le_div_iff₀ (by positivity), show tbf (2 * rad8) (ibG rad8) (KG rad8) n * (82 * n) =
      82 * n * tbf (2 * rad8) (ibG rad8) (KG rad8) n by ring]
    exact h5.trans h8
  have hnpos : (0 : ℝ) < n := by linarith
  have he : (0 : ℝ) ≤ 1 / n := by positivity
  have he8 : 1 / (n : ℝ) ≤ 1 / 10 ^ 8 := one_div_le_one_div_of_le (by norm_num) hn8
  obtain ⟨Y, W, -, -, hnear, hG2, hG3⟩ :=
    exists_root_near (1 / n) he (he8.trans (by norm_num))
  have hc : ∀ i : Fin 2, ‖hc i 0 (1 / n : ℝ)‖ ≤ (rad8 : ℝ) / 2 := by
    intro i
    refine (norm_hc_le_gen i 0 (1 / n) (1 / 10 ^ 8) he he8).trans ?_
    have h := (Rat.cast_le (K := ℝ)).2 (const_bound8 i)
    push_cast at h ⊢
    exact h
  obtain ⟨hY, hW⟩ := hnear rad8 (hc 0) (hc 1)
  exact stages_upper_gen rad8 (1436745 / 1000000) hr hr3 n hn3 ⟨h1, h2, h3, h4, htb⟩
    ⟨Y, W, hY, hW, hG2, hG3⟩

theorem stages_upper_lim_main (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ (s : ℕ) (a : Fin s → Fin 2 → ℂ),
      (s : ℝ) ≤ (1436745 / 1000000 + δ) / ε ∧
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 := by
  refine ⟨min (δ / 82) (1 / (82 * 10 ^ 8)), by positivity, ?_⟩
  intro ε hε hε0
  have hεδ : ε < δ / 82 := lt_of_lt_of_le hε0 (min_le_left _ _)
  have hε8 : ε < 1 / (82 * 10 ^ 8) := lt_of_lt_of_le hε0 (min_le_right _ _)
  set L : ℝ := 1436745 / 1000000 with hL
  set x : ℝ := L / (82 * ε) with hx
  set n : ℕ := ⌈x⌉₊ with hn_def
  have hxn : x ≤ n := Nat.le_ceil x
  have hx8 : (10 ^ 8 : ℝ) < x := by
    rw [hx, lt_div_iff₀ (by positivity)]
    have : 82 * ε * 10 ^ 8 < 1 := by
      have := mul_lt_mul_of_pos_right hε8 (show (0 : ℝ) < 82 * 10 ^ 8 by norm_num)
      rw [div_mul_cancel₀ _ (by norm_num)] at this
      linarith
    rw [hL]; nlinarith
  have hn8 : 10 ^ 8 ≤ n := by
    have : (10 ^ 8 : ℝ) < n := lt_of_lt_of_le hx8 hxn
    exact_mod_cast this.le
  have hnx : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hnpos : (0 : ℝ) < n := by linarith
  obtain ⟨a, ha, horder⟩ := stages_upper_lim_aux n hn8
  refine ⟨82 * n, a, ?_, ?_, horder⟩
  · have hxe : 82 * x = L / ε := by rw [hx]; field_simp
    have h82 : 82 ≤ δ / ε := by rw [le_div_iff₀ hε]; linarith
    rw [add_div]
    push_cast
    linarith
  · intro i j
    obtain ⟨h0, h1⟩ := ha i j
    refine ⟨h0, h1.trans (mul_le_mul_of_nonneg_right ?_ h0.le)⟩
    rw [div_le_iff₀ (by positivity)]
    have hLx : 82 * ε * x = L := by rw [hx]; field_simp
    calc (1436745 / 1000000 : ℝ) = L := hL.symm
      _ = 82 * ε * x := hLx.symm
      _ ≤ 82 * ε * n := mul_le_mul_of_nonneg_left hxn (by positivity)
      _ = ε * (82 * n) := by ring

end

end PositiveSplitting.Stages
