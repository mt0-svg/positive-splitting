/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.K3.Root
public import PositiveSplitting.Stages.K3.Sector
public import PositiveSplitting.Stages.K3.Design
public import PositiveSplitting.Stages.K3.LemmaT

@[expose] public section

/-!
# Theorem 9.1 of the paper, slope form

* `propD` (Proposition 9.4): for a design `(r, m)`, `q = 2 (r + m)`, and `c > c(r/q)`, every large
  `n` has an order 3 method with `q n` stages and every coefficient in the sector of slope
  `c / (q n)`. The members are the family of `K3.Family` at the root curve of `K3.Root` at
  `e = 1/n`, normalised by the coefficient sum `κ`; order 3 by `fam_st5`, `famI_scaled`,
  `famQ_scaled` and `order3_of_conds`; the sector by `sector_of_tendsto` for the four sign
  classes `ζ = ±(Y + W), ±(Y - W)`, whose limits have `q |Im ζ0| ≤ q η (1 + |p|) = c(r/q)`
  (`cfun_eq`).
* `stages_upper_kappa_main`: the statement `stages_upper_kappa`, from a design with
  `c(r/q) < κ + δ/2` (`exists_design`), Proposition 9.4 with `c = κ + δ/2` and `upper_of_family` with `δ/2`.
-/

namespace PositiveSplitting.K3

open Filter Topology Complex PositiveSplitting.Stages

noncomputable section

theorem famA_cases (J M : ℕ) (y w : ℂ) (i : ℕ) :
    famA J M y w i = (1 + y + w) / 2 ∨ famA J M y w i = 1 + y + w ∨ famA J M y w i = 1 - y + w ∨
      famA J M y w i = 1 + y - w ∨ famA J M y w i = 1 - y - w := by
  unfold famA
  split_ifs <;> simp

theorem famB_cases (J M : ℕ) (y w : ℂ) (i : ℕ) :
    famB J M y w i = (1 + y + w) / 2 ∨ famB J M y w i = 1 + y + w ∨ famB J M y w i = 1 - y + w ∨
      famB J M y w i = 1 + y - w ∨ famB J M y w i = 1 - y - w := by
  unfold famB
  split_ifs <;> simp

/-- Every value of the family is `λ (1 + ζ / n)` with `ζ = ±(Y + W)` or `±(Y - W)`. -/
theorem fam_form_n (n : ℕ) (Y W v : ℂ)
    (hv : v = (1 + Y / n + W / n) / 2 ∨ v = 1 + Y / n + W / n ∨ v = 1 - Y / n + W / n ∨
      v = 1 + Y / n - W / n ∨ v = 1 - Y / n - W / n) :
    ∃ (lam : ℝ) (ζ : ℂ), 0 < lam ∧
      (ζ = Y + W ∨ ζ = -(Y + W) ∨ ζ = Y - W ∨ ζ = -(Y - W)) ∧
      v = (lam : ℂ) * (1 + ζ / n) := by
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1 / 2, Y + W, by norm_num, Or.inl rfl, by push_cast; ring⟩
  · exact ⟨1, Y + W, one_pos, Or.inl rfl, by push_cast; ring⟩
  · exact ⟨1, -(Y - W), one_pos, Or.inr (Or.inr (Or.inr rfl)), by push_cast; ring⟩
  · exact ⟨1, Y - W, one_pos, Or.inr (Or.inr (Or.inl rfl)), by push_cast; ring⟩
  · exact ⟨1, -(Y + W), one_pos, Or.inr (Or.inl rfl), by push_cast; ring⟩

theorem abs_add_mul_le (η p : ℝ) (hη : 0 < η) : |η + p * η| ≤ η * (1 + |p|) := by
  rw [abs_le]
  constructor <;> nlinarith [abs_nonneg p, le_abs_self p, neg_abs_le p]

theorem abs_sub_mul_le (η p : ℝ) (hη : 0 < η) : |η - p * η| ≤ η * (1 + |p|) := by
  rw [abs_le]
  constructor <;> nlinarith [abs_nonneg p, le_abs_self p, neg_abs_le p]

/-- Proposition 9.4. -/
theorem propD (r m : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m) (c : ℝ)
    (hc : cfun ((r : ℝ) / (2 * ((r : ℝ) + (m : ℝ)))) < c) :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∃ a : Fin (2 * (r + m) * n) → Fin 2 → ℂ,
      (∀ i j, 0 < (a i j).re ∧
        |(a i j).im| ≤ c / (((2 * (r + m) : ℕ) : ℝ) * n) * (a i j).re) ∧
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 := by
  set qR : ℝ := 2 * ((r : ℝ) + (m : ℝ)) with hqR
  set rR : ℝ := (r : ℝ) with hrR
  have hr0 : 0 < rR := by rw [hrR]; exact_mod_cast hr
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq0 : 2 * rR < qR := by rw [hqR, hrR]; linarith
  have hqpos : 0 < qR := by linarith
  obtain ⟨X, hX, hXe⟩ := exists_root_curve hr0 hq0
  have he : Tendsto (fun n : ℕ => (1 : ℂ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hXn := hX.comp he
  set Yn : ℕ → ℂ := fun n => (X (1 / n)).1 with hYn
  set Wn : ℕ → ℂ := fun n => (X (1 / n)).2 with hWn
  have hY : Tendsto Yn atTop (𝓝 (Y0 qR rR)) := (continuous_fst.tendsto _).comp hXn
  have hW : Tendsto Wn atTop (𝓝 (W0 qR rR)) := (continuous_snd.tendsto _).comp hXn
  have hG := he.eventually hXe
  -- the limit constant
  have hη := eta_pos hr0 hq0
  have hcf : qR * (eta qR rR * (1 + |pp qR rR|)) < c := by
    have h := cfun_eq qR rR hr0 hq0
    have e1 : qR * (eta qR rR * (1 + |pp qR rR|)) = cfun (rR / qR) := by
      rw [← h, eta, k2, pp]; ring
    rw [e1]
    exact hc
  have hYim : (Y0 qR rR).im = eta qR rR := by simp [Y0]
  have hWim : (W0 qR rR).im = pp qR rR * eta qR rR := by simp [W0]
  have hbP : qR * |(Y0 qR rR + W0 qR rR).im| < c := by
    rw [Complex.add_im, hYim, hWim]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_add_mul_le _ _ hη) hqpos.le) hcf
  have hbM : qR * |(Y0 qR rR - W0 qR rR).im| < c := by
    rw [Complex.sub_im, hYim, hWim]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_sub_mul_le _ _ hη) hqpos.le) hcf
  have hbP' : qR * |(-(Y0 qR rR + W0 qR rR)).im| < c := by rw [Complex.neg_im, abs_neg]; exact hbP
  have hbM' : qR * |(-(Y0 qR rR - W0 qR rR)).im| < c := by rw [Complex.neg_im, abs_neg]; exact hbM
  have hV : Tendsto (fun n => 3 * Yn n - Wn n) atTop (𝓝 (3 * Y0 qR rR - W0 qR rR)) :=
    (hY.const_mul 3).sub hW
  have s1 := sector_of_tendsto qR c hqpos (fun n => Yn n + Wn n) (fun n => 3 * Yn n - Wn n) _ _
    (hY.add hW) hV hbP
  have s2 := sector_of_tendsto qR c hqpos (fun n => -(Yn n + Wn n)) (fun n => 3 * Yn n - Wn n) _ _
    (hY.add hW).neg hV hbP'
  have s3 := sector_of_tendsto qR c hqpos (fun n => Yn n - Wn n) (fun n => 3 * Yn n - Wn n) _ _
    (hY.sub hW) hV hbM
  have s4 := sector_of_tendsto qR c hqpos (fun n => -(Yn n - Wn n)) (fun n => 3 * Yn n - Wn n) _ _
    (hY.sub hW).neg hV hbM'
  obtain ⟨n0, hn0⟩ := eventually_atTop.1
    (s1.and (s2.and (s3.and (s4.and (hG.and (eventually_ge_atTop 2))))))
  refine ⟨n0, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3, h4, ⟨hg2, hg3⟩, hn2⟩ := hn0 n hn
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnR : (0 : ℝ) < n := by linarith
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnR.ne'
  have hJ : 2 ≤ r * n := by nlinarith
  have hM : 1 ≤ m * n := by nlinarith
  set Y := Yn n with hY'
  set W := Wn n with hW'
  set κ := famK (r * n) (m * n) (Y / n) (W / n) with hκ
  have hκeq : κ = (qR : ℂ) * n - 1 / 2 + (3 * Y - W) / (2 * n) := by
    rw [hκ, famK, hqR, hrR]
    push_cast
    field_simp
    ring
  -- the sector, value by value
  have key : ∀ v : ℂ, (v = (1 + Y / n + W / n) / 2 ∨ v = 1 + Y / n + W / n ∨
      v = 1 - Y / n + W / n ∨ v = 1 + Y / n - W / n ∨ v = 1 - Y / n - W / n) →
      0 < (v / κ).re ∧ |(v / κ).im| ≤ c / (qR * n) * (v / κ).re := by
    intro v hv
    obtain ⟨lam, ζ, hlam, hζ, rfl⟩ := fam_form_n n Y W v hv
    rw [hκeq]
    rcases hζ with rfl | rfl | rfl | rfl
    · exact h1 lam hlam
    · exact h2 lam hlam
    · exact h3 lam hlam
    · exact h4 lam hlam
  have hκ0 : κ ≠ 0 := by
    intro h0
    have := (key _ (Or.inl rfl)).1
    rw [h0, div_zero, Complex.zero_re] at this
    exact lt_irrefl _ this
  set f₀ : ℕ → ℂ := fun i => famA (r * n) (m * n) (Y / n) (W / n) i / κ with hf₀
  set f₁ : ℕ → ℂ := fun i => famB (r * n) (m * n) (Y / n) (W / n) i / κ with hf₁
  refine ⟨fun i => ![f₀ i, f₁ i], ?_, ?_⟩
  · have hcast : (((2 * (r + m) : ℕ) : ℝ) * n) = qR * n := by rw [hqR]; push_cast; ring
    intro i j
    rw [hcast]
    fin_cases j
    · exact key _ (famA_cases (r * n) (m * n) (Y / n) (W / n) i)
    · exact key _ (famB_cases (r * n) (m * n) (Y / n) (W / n) i)
  · have hs : 2 * (r + m) * n = 2 * (r * n) + 2 * (m * n) := by ring
    have hscale : st5 (cseq f₀ f₁) (2 * (2 * (r + m) * n)) = ⟨2, 0, 0, 0, 0⟩ := by
      have hc' : cseq f₀ f₁ = fun k =>
          cseq (famA (r * n) (m * n) (Y / n) (W / n)) (famB (r * n) (m * n) (Y / n) (W / n)) k *
            κ⁻¹ := by
        rw [← cseq_scale]
        simp only [hf₀, hf₁, div_eq_mul_inv]
      rw [hc', st5_scale, hs, fam_st5 (r * n) (m * n) hJ hM]
      have hI : famI ((r * n : ℕ) : ℂ) ((m * n : ℕ) : ℂ) (Y / n) (W / n) = 0 := by
        push_cast
        rw [famI_scaled (r : ℂ) (m : ℂ) (n : ℂ) hnC Y W]
        have h := hg2
        rw [hqR, hrR] at h
        push_cast at h
        simp only [hY', hW', hYn, hWn] at h ⊢
        rw [h, mul_zero]
      have hQ : famQ ((r * n : ℕ) : ℂ) ((m * n : ℕ) : ℂ) (Y / n) (W / n) = 0 := by
        push_cast
        rw [famQ_scaled (r : ℂ) (m : ℂ) (n : ℂ) hnC Y W]
        have h := hg3
        rw [hqR, hrR] at h
        push_cast at h
        simp only [hY', hW', hYn, hWn] at h ⊢
        rw [h, mul_zero]
      simp only [scale5, hI, hQ, ← hκ, Q5.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · field_simp
      · ring
      · ring
      · ring
      · ring
    exact order3_of_conds (2 * (r + m) * n) (fun i => ![f₀ i, f₁ i]) f₀ f₁ (fun i => ⟨rfl, rfl⟩)
      (congrArg Q5.u hscale) (congrArg Q5.d hscale) (congrArg Q5.i hscale)
      (congrArg Q5.k hscale) (congrArg Q5.q hscale)

/-- The statement `stages_upper_kappa`. -/
theorem stages_upper_kappa_main (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ (s : ℕ) (a : Fin s → Fin 2 → ℂ),
      (s : ℝ) ≤ (1 / Real.sqrt (6 * Real.sqrt 2 - 8) + δ) / ε ∧
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 := by
  obtain ⟨r, m, hr, hm, hc⟩ := exists_design (δ / 2) (by positivity)
  obtain ⟨n0, hfam⟩ := propD r m hr hm _ hc
  have hpos : 0 < 1 / Real.sqrt (6 * Real.sqrt 2 - 8) + δ / 2 := by positivity
  obtain ⟨ε₀, hε₀, h⟩ := upper_of_family
    (fun s (a : Fin s → Fin 2 → ℂ) =>
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3)
    (2 * (r + m)) (by omega) _ hpos n0 hfam (δ / 2) (by positivity)
  refine ⟨ε₀, hε₀, fun ε hε hε0 => ?_⟩
  obtain ⟨s, a, hs, ha, hP⟩ := h ε hε hε0
  refine ⟨s, a, ?_, ha, hP⟩
  convert hs using 2
  ring

end

end PositiveSplitting.K3
