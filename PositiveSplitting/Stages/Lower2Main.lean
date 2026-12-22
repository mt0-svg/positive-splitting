/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Lower2
public import PositiveSplitting.Stages.ChainK
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section

/-!
# Theorem 6.1(ii) for `k ≥ 2` letters and order `N ≥ 3`

Theorem 6.1 of the paper, for any number of letters. As in the proof of `stages_lower` (`Stages.Main`): the
representation `Stages.rep` gives `D(end) = 0`, `U(end) = 2`, `∫ D^2 dU = 0`, `∫ D dU = 0` for the
staircase of the coefficients of `gen 0`, `gen 1`; the chain representations of `Stages.ChainK` give
`∫ U D dU = 0`. In the real coordinates `c_m = x_m (1 + i τ_m)` the real part of `∫ D^2 dU` and the
imaginary parts of `∫ D dU`, `∫ U D dU` are the segment sums of `Stages.lower_two_core`
(`re_qc_term`, `im_ic_term`, `im_jc_term`).
-/

namespace PositiveSplitting.Stages

open Finset

/-- The real part of one term of `Q = ∫ D^2 dU`, with `c = x (1 + i τ)` and `D = α + i β`. -/
theorem re_qc_term (c d : ℂ) (σ τ : ℝ) (hc : c.im = c.re * τ) :
    (c * (d ^ 2 + (σ : ℂ) * c * d + c ^ 2 / 3)).re =
      (c.re * d.re ^ 2 + σ * d.re * c.re ^ 2 + c.re ^ 3 / 3) -
        (c.re * d.im ^ 2 + σ * τ * d.im * c.re ^ 2 + τ ^ 2 * c.re ^ 3 / 3) -
        2 * τ * (c.re * d.re * d.im + σ * (d.re * τ + d.im) * c.re ^ 2 / 2 + τ * c.re ^ 3 / 3) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, sq,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, hc]
  ring

/-- The imaginary part of one term of `∫ D dU`. -/
theorem im_ic_term (c d : ℂ) (σ τ : ℝ) (hc : c.im = c.re * τ) :
    (c * (d + (σ : ℂ) * c / 2)).im =
      segI c.re d.im (σ * τ) 1 0 + τ * segI c.re d.re σ 1 0 := by
  simp only [segI, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, hc]
  ring

/-- The imaginary part of one term of `∫ U D dU`. -/
theorem im_jc_term (c u d : ℂ) (σ τ : ℝ) (hc : c.im = c.re * τ) :
    (c * (u * d + (u * (σ : ℂ) * c + c * d) / 2 + (σ : ℂ) * c ^ 2 / 3)).im =
      segI c.re u.re 1 d.im (σ * τ) +
        (segI c.re u.im τ d.re σ + τ * segI c.re u.re 1 d.re σ - τ * segI c.re u.im τ d.im (σ * τ)) := by
  simp only [segI, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, sq,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, hc]
  ring

theorem stages_lower_two_aux (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (ε : ℝ) (hε : 0 < ε) (s : ℕ)
    (a : Fin s → Fin k → ℂ) (ha : ∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re)
    (horder : (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N) :
    1 / 2 + 129713 / 100000 * (1 - 132727 / 10000 * (ε + Real.sqrt (1 + ε ^ 2)) * ε
      - 41144 / 10000 * ε ^ 2) / ((ε + Real.sqrt (1 + ε ^ 2)) * ε) ≤ s := by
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
  push_cast at hcore
  linarith

/-- `liminf ε s ≥ 1.29713` in elementary form: `ε₀ = min 1 (δ/100)`, since
`K = ε + √(1 + ε^2) ≤ 1 + 2 ε` and `1 - 13.2727 K ε - 4.1144 ε^2 ≥ 1 - 43.93 ε` for `ε < 1`. -/
theorem stages_liminf_two_aux (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) →
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N →
      (129713 / 100000 - δ) / ε ≤ s := by
  refine ⟨min 1 (δ / 100), by positivity, ?_⟩
  intro ε hε hε0 s a ha horder
  have h := stages_lower_two_aux k N hk hN ε hε s a ha horder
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
  by_cases hkd : 129713 / 100000 - δ ≤ 0
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg hkd hε.le) hs0
  push_neg at hkd
  have hB : (129713 / 100000 - δ) * K ≤
      129713 / 100000 * (1 - 132727 / 10000 * K * ε - 41144 / 10000 * ε ^ 2) := by
    have h1 : (129713 / 100000 - δ) * K ≤ (129713 / 100000 - δ) * (1 + 2 * ε) :=
      mul_le_mul_of_nonneg_left hK2 hkd.le
    have h2 : 132727 / 10000 * K * ε ≤ 132727 / 10000 * (1 + 2 * ε) * ε := by
      have := mul_le_mul_of_nonneg_right hK2 hε.le
      nlinarith
    have h3 : ε ^ 2 ≤ ε := by nlinarith
    nlinarith [mul_pos hδ hε, h1, h2, h3, hεδ]
  have hfrac : (129713 / 100000 - δ) / ε ≤
      129713 / 100000 * (1 - 132727 / 10000 * K * ε - 41144 / 10000 * ε ^ 2) / (K * ε) := by
    rw [div_le_div_iff₀ hε hKε]
    have := mul_le_mul_of_nonneg_right hB hε.le
    linarith
  linarith

end PositiveSplitting.Stages
