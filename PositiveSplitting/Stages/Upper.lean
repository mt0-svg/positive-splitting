/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Root
public import PositiveSplitting.Stages.SectorAlg
public import PositiveSplitting.Stages.Tb

@[expose] public section

/-!
# Theorem 7.1 (Section 7 of the paper)

`stages_upper_aux`: for every `n ≥ 3` the family with `s = 82 n` stages at the root `(Y, W)` of
`exists_root` (`e = 1/n`, `y = e Y`, `w = e W`), normalised by `κ = Σ a`, has order 3
(`fam_st5`, `famI_scaled`, `famQ_scaled`, `order3_of_conds`) and every coefficient in the sector of
slope `1.536129812 / (82 n)` (step 5: `sec_one_add` gives `t1`, `sec_near_real` gives `t2` for
`κ = (82 n - 1/2)(1 + ξ)`, `sec_div` gives `Tb = (t1 + t2)/(1 - t1 t2)`, and `tb_mono` with the
exact value at `n = 3` gives `82 n Tb(n) ≤ 246 Tb(3) ≤ 1.536129812`).
-/

namespace PositiveSplitting.Stages

open Complex Finset Cert

noncomputable section

/-- `rb = |Re Yh| + |Re Wh| + 2 rad`. -/
def rbU : ℝ := 2 * (rad : ℝ)

/-- `ib = |Im Yh| + |Im Wh| + 2 rad`. -/
def ibU : ℝ := (yh : ℝ) + (wh : ℝ) + 2 * (rad : ℝ)

/-- `3 (|Yh| + rad) + |Wh| + rad`. -/
def KU : ℝ := 3 * ((yh : ℝ) + (rad : ℝ)) + (wh : ℝ) + (rad : ℝ)

/-- `ib` for a radius `r`: `|Im Yh| + |Im Wh| + 2 r`. -/
def ibG (r : ℝ) : ℝ := (yh : ℝ) + (wh : ℝ) + 2 * r

/-- `3 (|Yh| + r) + |Wh| + r`. -/
def KG (r : ℝ) : ℝ := 3 * ((yh : ℝ) + r) + (wh : ℝ) + r

theorem yh_pos : (0 : ℝ) < (yh : ℝ) := by
  have : (0 : ℚ) < yh := by rw [yh]; norm_num
  exact_mod_cast this

theorem wh_pos : (0 : ℝ) < (wh : ℝ) := by
  have : (0 : ℚ) < wh := by rw [wh]; norm_num
  exact_mod_cast this

theorem rad_pos : (0 : ℝ) < (rad : ℝ) := by
  have : (0 : ℚ) < rad := by rw [rad]; norm_num
  exact_mod_cast this

theorem rbU_lt : rbU < 3 := by
  unfold rbU rad
  push_cast
  norm_num

theorem xf3_lt : xf KU 3 < 1 := by
  unfold xf KU yh wh rad
  push_cast
  norm_num

theorem t12_3_lt : t1f rbU ibU 3 * t2f KU 3 < 1 := by
  unfold t1f t2f xf rbU ibU KU yh wh rad
  push_cast
  norm_num

/-- The exact value at `n = 3`: `246 Tb(3) ≤ 1.536129812`. -/
theorem tb3_le : 246 * tbf rbU ibU KU 3 ≤ 1536129812 / 10 ^ 9 := by
  unfold tbf t1f t2f xf rbU ibU KU yh wh rad
  push_cast
  norm_num

theorem tbU_le (n : ℕ) (hn : 3 ≤ n) :
    xf KU n < 1 ∧ 0 ≤ t1f rbU ibU n ∧ 0 ≤ t2f KU n ∧ t1f rbU ibU n * t2f KU n < 1 ∧
      tbf rbU ibU KU n ≤ 1536129812 / 10 ^ 9 / (82 * n) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hrb : 0 ≤ rbU := by unfold rbU; linarith [rad_pos]
  have hib : 0 ≤ ibU := by unfold ibU; linarith [rad_pos, yh_pos, wh_pos]
  have hK : 0 ≤ KU := by unfold KU; linarith [rad_pos, yh_pos, wh_pos]
  obtain ⟨h1, h2, h3, h4, h5⟩ := tb_mono rbU ibU KU n hrb hib hK hn' rbU_lt xf3_lt t12_3_lt
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  nlinarith [tb3_le]

/-- The real and imaginary parts of `Y`, `W` on the polydisc. -/
theorem re_im_bounds (Y : ℂ) (q r : ℝ) (hq : 0 ≤ q) (hY : ‖Y - I * (q : ℂ)‖ ≤ r) :
    |Y.re| ≤ r ∧ |Y.im| ≤ q + r ∧ ‖Y‖ ≤ q + r := by
  have hre : Y.re = (Y - I * (q : ℂ)).re := by simp
  have him : Y.im = (Y - I * (q : ℂ)).im + q := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hre]; exact (abs_re_le_norm _).trans hY
  · rw [him]
    calc |(Y - I * (q : ℂ)).im + q| ≤ |(Y - I * (q : ℂ)).im| + |q| := abs_add_le _ _
      _ ≤ r + q := add_le_add ((abs_im_le_norm _).trans hY) (le_of_eq (abs_of_nonneg hq))
      _ = q + r := by ring
  · calc ‖Y‖ = ‖(Y - I * (q : ℂ)) + I * (q : ℂ)‖ := by ring_nf
      _ ≤ ‖Y - I * (q : ℂ)‖ + ‖I * (q : ℂ)‖ := norm_add_le _ _
      _ ≤ r + q := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hq]
          linarith
      _ = q + r := by ring

/-- One normalised coefficient `λ (1 + e ζ) / κ` of the family is in the sector. -/
theorem coef_sector_gen (r L : ℝ) (hr : 0 ≤ r) (hr3 : 2 * r < 3) (n : ℕ) (hn : 3 ≤ n)
    (htb : xf (KG r) n < 1 ∧ 0 ≤ t1f (2 * r) (ibG r) n ∧ 0 ≤ t2f (KG r) n ∧
      t1f (2 * r) (ibG r) n * t2f (KG r) n < 1 ∧ tbf (2 * r) (ibG r) (KG r) n ≤ L / (82 * n))
    (Y W : ℂ) (hY : ‖Y - I * (yh : ℂ)‖ ≤ r)
    (hW : ‖W - I * (wh : ℂ)‖ ≤ r) (ζ : ℂ) (hre : |ζ.re| ≤ (2 * r)) (him : |ζ.im| ≤ (ibG r))
    (lam : ℝ) (hlam : 0 < lam) :
    0 < ((lam : ℂ) * (1 + ((1 / n : ℝ) : ℂ) * ζ) / famK n (Y / n) (W / n)).re ∧
      |((lam : ℂ) * (1 + ((1 / n : ℝ) : ℂ) * ζ) / famK n (Y / n) (W / n)).im| ≤
        L / (82 * n) *
          ((lam : ℂ) * (1 + ((1 / n : ℝ) : ℂ) * ζ) / famK n (Y / n) (W / n)).re := by
  obtain ⟨hx, ht1, ht2, h12, htb⟩ := htb
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set e : ℝ := 1 / n with he_def
  have he : 0 ≤ e := by positivity
  have he3 : e ≤ 1 / 3 := by rw [he_def]; exact one_div_le_one_div_of_le (by norm_num) hn'
  have hrb3 : e * (2 * r) < 1 := by
    have : 2 * r < 3 := hr3
    have : 0 ≤ 2 * r := by linarith
    nlinarith
  -- the factor `1 + e ζ`
  obtain ⟨hz0, hz1⟩ := sec_one_add e (2 * r) (ibG r) ζ he hrb3 hre him
  have ht1eq : e * (ibG r) / (1 - e * (2 * r)) = t1f (2 * r) (ibG r) n := by
    rw [t1f, he_def]
    field_simp
  rw [ht1eq] at hz1
  -- the normalisation `κ = R (1 + ξ)`
  set R : ℝ := 82 * n - 1 / 2 with hR
  have hRpos : 0 < R := by rw [hR]; linarith
  set ξ : ℂ := (e : ℂ) * (3 * Y - W) / (2 * (R : ℂ)) with hξ
  have hκ : famK n (Y / n) (W / n) = (R : ℂ) * (1 + ξ) := by
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
    have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hRpos.ne'
    have hRc : (R : ℂ) = 82 * n - 1 / 2 := by rw [hR]; push_cast; ring
    have hec : (e : ℂ) = 1 / n := by rw [he_def]; push_cast; ring
    have hmid : (R : ℂ) * (1 / n * (3 * Y - W) / (2 * R)) = (3 * Y - W) / (2 * n) := by
      field_simp
    rw [famK, hξ, hec, mul_add, mul_one, hmid, hRc]
    ring
  obtain ⟨_, _, hYn⟩ := re_im_bounds Y yh r yh_pos.le hY
  obtain ⟨_, _, hWn⟩ := re_im_bounds W wh r wh_pos.le hW
  have hξb : ‖ξ‖ ≤ xf (KG r) n := by
    have h3 : ‖3 * Y - W‖ ≤ (KG r) := by
      calc ‖3 * Y - W‖ ≤ ‖3 * Y‖ + ‖W‖ := norm_sub_le _ _
        _ = 3 * ‖Y‖ + ‖W‖ := by rw [norm_mul]; norm_num
        _ ≤ 3 * ((yh : ℝ) + r) + ((wh : ℝ) + r) := by linarith
        _ = (KG r) := by rw [KG]; ring
    rw [hξ, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg he, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hRpos.le, show ‖(2 : ℂ)‖ = 2 by norm_num, xf,
      he_def, div_le_div_iff₀ (by positivity) (by positivity)]
    have hK : 0 ≤ (KG r) := by unfold KG; linarith [yh_pos, wh_pos]
    rw [hR]
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (1 / (n : ℝ)) by positivity)
    have h82 : 0 < 82 * (n : ℝ) - 1 / 2 := by linarith
    calc 1 / (n : ℝ) * ‖3 * Y - W‖ * (2 * (n : ℝ) * (82 * n - 1 / 2))
        = ‖3 * Y - W‖ * (2 * (82 * n - 1 / 2)) := by field_simp
      _ ≤ (KG r) * (2 * (82 * n - 1 / 2)) := by
          exact mul_le_mul_of_nonneg_right h3 (by positivity)
  obtain ⟨hc0, hc1⟩ := sec_near_real R (xf (KG r) n) ξ hRpos hx hξb
  rw [← hκ] at hc0 hc1
  -- the quotient
  obtain ⟨hd0, hd1⟩ := sec_div (1 + (e : ℂ) * ζ) (famK n (Y / n) (W / n)) (t1f (2 * r) (ibG r) n)
    (t2f (KG r) n) ht1 ht2 h12 hz0 hc0 hz1 hc1
  rw [mul_div_assoc, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos hlam]
  refine ⟨mul_pos hlam hd0, ?_⟩
  have htb' : tbf (2 * r) (ibG r) (KG r) n * ((1 + (e : ℂ) * ζ) / famK n (Y / n) (W / n)).re ≤
      L / (82 * n) * ((1 + (e : ℂ) * ζ) / famK n (Y / n) (W / n)).re :=
    mul_le_mul_of_nonneg_right htb hd0.le
  have hd1' : |((1 + (e : ℂ) * ζ) / famK n (Y / n) (W / n)).im| ≤
      tbf (2 * r) (ibG r) (KG r) n * ((1 + (e : ℂ) * ζ) / famK n (Y / n) (W / n)).re := hd1
  nlinarith

/-- `κ = Σ a` has a positive real part. -/
theorem famK_re_pos_gen (r L : ℝ) (hr : 0 ≤ r) (hr3 : 2 * r < 3) (n : ℕ) (hn : 3 ≤ n)
    (htb : xf (KG r) n < 1 ∧ 0 ≤ t1f (2 * r) (ibG r) n ∧ 0 ≤ t2f (KG r) n ∧
      t1f (2 * r) (ibG r) n * t2f (KG r) n < 1 ∧ tbf (2 * r) (ibG r) (KG r) n ≤ L / (82 * n))
    (Y W : ℂ) (hY : ‖Y - I * (yh : ℂ)‖ ≤ r)
    (hW : ‖W - I * (wh : ℂ)‖ ≤ r) : famK n (Y / n) (W / n) ≠ 0 := by
  have hre : |(0 : ℂ).re| ≤ 2 * r := by simp [hr]
  have him : |(0 : ℂ).im| ≤ (ibG r) := by
    simp only [Complex.zero_im, abs_zero, ibG]; linarith [yh_pos, wh_pos]
  obtain ⟨h0, _⟩ := coef_sector_gen r L hr hr3 n hn htb Y W hY hW 0 hre him 1 one_pos
  intro h
  rw [h, div_zero, Complex.zero_re] at h0
  exact lt_irrefl _ h0

/-- Every value of the family is `λ (1 + e ζ)` with `ζ = ±(Y + W)` or `±(Y - W)`. -/
theorem fam_form (n : ℕ) (Y W : ℂ) (v : ℂ)
    (hv : v = (1 + Y / n + W / n) / 2 ∨ v = 1 + Y / n + W / n ∨ v = 1 - Y / n + W / n ∨
      v = 1 + Y / n - W / n ∨ v = 1 - Y / n - W / n) :
    ∃ (lam : ℝ) (ζ : ℂ), 0 < lam ∧
      (ζ = Y + W ∨ ζ = -(Y + W) ∨ ζ = Y - W ∨ ζ = -(Y - W)) ∧
      v = (lam : ℂ) * (1 + ((1 / n : ℝ) : ℂ) * ζ) := by
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1 / 2, Y + W, by norm_num, Or.inl rfl, by push_cast; ring⟩
  · exact ⟨1, Y + W, one_pos, Or.inl rfl, by push_cast; ring⟩
  · exact ⟨1, -(Y - W), one_pos, Or.inr (Or.inr (Or.inr rfl)), by push_cast; ring⟩
  · exact ⟨1, Y - W, one_pos, Or.inr (Or.inr (Or.inl rfl)), by push_cast; ring⟩
  · exact ⟨1, -(Y + W), one_pos, Or.inr (Or.inl rfl), by push_cast; ring⟩

theorem zeta_bounds_gen (r : ℝ) (Y W : ℂ) (hY : ‖Y - I * (yh : ℂ)‖ ≤ r)
    (hW : ‖W - I * (wh : ℂ)‖ ≤ r)
    (ζ : ℂ) (hζ : ζ = Y + W ∨ ζ = -(Y + W) ∨ ζ = Y - W ∨ ζ = -(Y - W)) :
    |ζ.re| ≤ (2 * r) ∧ |ζ.im| ≤ (ibG r) := by
  obtain ⟨hY1, hY2, _⟩ := re_im_bounds Y yh r yh_pos.le hY
  obtain ⟨hW1, hW2, _⟩ := re_im_bounds W wh r wh_pos.le hW
  have hp : |(Y + W).re| ≤ (2 * r) ∧ |(Y + W).im| ≤ (ibG r) := by
    rw [Complex.add_re, Complex.add_im, ibG]
    exact ⟨(abs_add_le _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith)⟩
  have hm : |(Y - W).re| ≤ (2 * r) ∧ |(Y - W).im| ≤ (ibG r) := by
    rw [Complex.sub_re, Complex.sub_im, ibG]
    exact ⟨(abs_sub _ _).trans (by linarith), (abs_sub _ _).trans (by linarith)⟩
  rcases hζ with rfl | rfl | rfl | rfl
  · exact hp
  · rw [Complex.neg_re, Complex.neg_im, abs_neg, abs_neg]; exact hp
  · exact hm
  · rw [Complex.neg_re, Complex.neg_im, abs_neg, abs_neg]; exact hm

theorem famA_cases (n : ℕ) (y w : ℂ) (i : ℕ) :
    famA n y w i = (1 + y + w) / 2 ∨ famA n y w i = 1 + y + w ∨ famA n y w i = 1 - y + w ∨
      famA n y w i = 1 + y - w ∨ famA n y w i = 1 - y - w := by
  unfold famA
  split_ifs <;> simp

theorem famB_cases (n : ℕ) (y w : ℂ) (i : ℕ) :
    famB n y w i = (1 + y + w) / 2 ∨ famB n y w i = 1 + y + w ∨ famB n y w i = 1 - y + w ∨
      famB n y w i = 1 + y - w ∨ famB n y w i = 1 - y - w := by
  unfold famB
  split_ifs <;> simp

theorem stages_upper_gen (r L : ℝ) (hr : 0 ≤ r) (hr3 : 2 * r < 3) (n : ℕ) (hn : 3 ≤ n)
    (htb : xf (KG r) n < 1 ∧ 0 ≤ t1f (2 * r) (ibG r) n ∧ 0 ≤ t2f (KG r) n ∧
      t1f (2 * r) (ibG r) n * t2f (KG r) n < 1 ∧ tbf (2 * r) (ibG r) (KG r) n ≤ L / (82 * n))
    (hroot : ∃ Y W : ℂ, ‖Y - I * (yh : ℂ)‖ ≤ r ∧ ‖W - I * (wh : ℂ)‖ ≤ r ∧
      G2 Y W ((1 / n : ℝ) : ℂ) = 0 ∧ G3 Y W ((1 / n : ℝ) : ℂ) = 0) :
    ∃ a : Fin (82 * n) → Fin 2 → ℂ,
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ L / (82 * n) * (a i j).re) ∧
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  obtain ⟨Y, W, hY, hW, hG2, hG3⟩ := hroot
  set κ := famK n (Y / n) (W / n) with hκ
  have hκ0 : κ ≠ 0 := famK_re_pos_gen r L hr hr3 n hn htb Y W hY hW
  set f₀ : ℕ → ℂ := fun i => famA n (Y / n) (W / n) i / κ with hf₀
  set f₁ : ℕ → ℂ := fun i => famB n (Y / n) (W / n) i / κ with hf₁
  refine ⟨fun i => ![f₀ i, f₁ i], ?_, ?_⟩
  · -- the sector
    have key : ∀ v : ℂ, (v = (1 + Y / n + W / n) / 2 ∨ v = 1 + Y / n + W / n ∨
        v = 1 - Y / n + W / n ∨ v = 1 + Y / n - W / n ∨ v = 1 - Y / n - W / n) →
        0 < (v / κ).re ∧ |(v / κ).im| ≤ L / (82 * n) * (v / κ).re := by
      intro v hv
      obtain ⟨lam, ζ, hlam, hζ, rfl⟩ := fam_form n Y W v hv
      obtain ⟨hre, him⟩ := zeta_bounds_gen r Y W hY hW ζ hζ
      exact coef_sector_gen r L hr hr3 n hn htb Y W hY hW ζ hre him lam hlam
    intro i j
    fin_cases j
    · exact key _ (famA_cases n (Y / n) (W / n) i)
    · exact key _ (famB_cases n (Y / n) (W / n) i)
  · -- order 3
    have hscale : st5 (cseq f₀ f₁) (2 * (82 * n)) = ⟨2, 0, 0, 0, 0⟩ := by
      have hc : cseq f₀ f₁ = fun m => cseq (famA n (Y / n) (W / n)) (famB n (Y / n) (W / n)) m * κ⁻¹ := by
        rw [← cseq_scale]
        simp only [hf₀, hf₁, div_eq_mul_inv]
      rw [hc, st5_scale, fam_st5 n (by omega)]
      have hI : famI n (Y / n) (W / n) = 0 := by
        rw [famI_scaled n (by omega)]
        have : G2 Y W (1 / n) = 0 := by
          have h := hG2
          push_cast at h
          exact h
        rw [this, mul_zero]
      have hQ : famQ n (Y / n) (W / n) = 0 := by
        rw [famQ_scaled n (by omega)]
        have : G3 Y W (1 / n) = 0 := by
          have h := hG3
          push_cast at h
          exact h
        rw [this, mul_zero]
      simp only [scale5, hI, hQ, ← hκ, Q5.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · field_simp
      · ring
      · ring
      · ring
      · ring
    exact order3_of_conds (82 * n) (fun i => ![f₀ i, f₁ i]) f₀ f₁ (fun i => ⟨rfl, rfl⟩)
      (congrArg Q5.u hscale) (congrArg Q5.d hscale) (congrArg Q5.i hscale)
      (congrArg Q5.k hscale) (congrArg Q5.q hscale)

theorem stages_upper_aux (n : ℕ) (hn : 3 ≤ n) :
    ∃ a : Fin (82 * n) → Fin 2 → ℂ,
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ 1536129812 / 10 ^ 9 / (82 * n) * (a i j).re) ∧
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 :=
  stages_upper_gen rad (1536129812 / 10 ^ 9) rad_pos.le rbU_lt n hn (tbU_le n hn)
    (exists_root (1 / n) (by positivity)
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)))

end

end PositiveSplitting.Stages
