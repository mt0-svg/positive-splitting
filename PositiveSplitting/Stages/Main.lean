/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Lower
public import PositiveSplitting.Stages.Rep
public import PositiveSplitting.Stages.Arg
public import PositiveSplitting.Stages.Upper
public import PositiveSplitting.Stages.UN.Final
public import PositiveSplitting.Stages.Lower2Main
public import PositiveSplitting.Stages.UpperLim
public import PositiveSplitting.Stages.AngleForms
public import PositiveSplitting.Stages.M1.Main
public import PositiveSplitting.Stages.K3.Upper
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section

/-!
# The theorems on the number of stages

The statements of `PositiveSplitting.ChallengeStages`, with the
definitions of `PositiveSplitting.Part1.Defs` (copied verbatim from the statement file).

* `sector_iff_arg`: `Stages.sector_iff_arg_aux`.
* `stages_lower`: the representation `Stages.rep` turns the order condition into
  `D(end) = 0`, `U(end) = 2`, `Q = 0` for the staircase of the coefficients of `gen 0`, `gen 1`
  (`Stages.prod_ex`); the real part of `Q` is `∑ (P_m - R_m - 2 τ_m C_m)` (`Stages.re_term`), and
  `Stages.lower_core` gives `√(1 + ε^2) / ε ≤ 2 s`.
* `stages_lower_arg`: `stages_lower` at `ε = tan θ` through `sector_iff_arg`.
* `stages_upper`: `Stages.stages_upper_aux` (family, certificate, contraction, sector).
* `stages_upper_eps`: `stages_upper` at `n = max 3 ⌈1.536129812 / (82 ε)⌉`.
* `stages_upper_every`: `UN.upper_every` (null cell, Proposition 8.6, the implicit function step,
  the staircase `M_n(w)` and the sector count; modules `Stages/UN/`).
* `stages_lower_two`: `Stages.stages_lower_two_aux` (the constrained Rayleigh bound
  `Stages.rayleigh`, the projection on `ψ0`, `ψ1`, the moment errors, `Stages.lower_two_core`).
* `stages_liminf_two` (L2e, limit form): `Stages.stages_liminf_two_aux`, with `ε₀ = min 1 (δ/100)`.
* `stages_upper_lim`: `Stages.stages_upper_lim_main` (the certificate of `stages_upper` with the radius
  of `n1 = 10^8`, `82 n Tb(n) ≤ 1.436745` for `n ≥ 10^8`, `n = ⌈1.436745 / (82 ε)⌉`).
* `stages_liminf_two_arg`, `stages_upper_every_arg`, `stages_upper_lim_arg`: the angle
  forms of `stages_liminf_two`, `stages_upper_every`, `stages_upper_lim` through
  `Stages.liminf_arg_of`, `Stages.upper_every_arg_of` (constant `|C| (π/2 + 1)`),
  `Stages.upper_lim_arg_of` (module `Stages/AngleForms`: `sector_iff_arg_aux` at `ε = tan θ`,
  `θ ≤ tan θ ≤ θ / (1 - θ^2/2)`).
* `integral_sq_le_of_moments` (Lemma 6.6): `M1.m1_bound` (modules `Stages/M1/`).
* `integral_sq_attained`: `M1.m1_attained`, the three-switch profile.
* `stages_liminf_kappa`: `M1.stages_liminf_kappa_main`, the proof of `stages_liminf_two`
  with Lemma 6.6 in place of the Rayleigh bound.
* `stages_liminf_kappa_arg`: `stages_liminf_kappa` through
  `Stages.liminf_arg_of`, as `stages_liminf_two_arg`.
* `stages_upper_kappa`: `K3.stages_upper_kappa_main` (modules `Stages/K3/`: the family of a
  general design, the root curve of the implicit function theorem, the limit of the arguments,
  `c(α)` and the choice of the design).
* `stages_upper_kappa_arg`: `stages_upper_kappa` through
  `Stages.upper_lim_arg_of`, as `stages_upper_lim_arg`.
* `stages_kappa_arg`: `stages_upper_kappa_arg` and `stages_liminf_kappa_arg` at
  `k = 2`, `N = 3`, with the smaller threshold.
-/

namespace PositiveSplitting

open Finset Stages

/-- The real part of one term of `Q`, with `c = x (1 + i τ)` and `D = α + i β`. -/
theorem Stages.re_term (c d : ℂ) (σ τ : ℝ) (hc : c.im = c.re * τ) :
    (c * (d ^ 2 + (σ : ℂ) * c * d + c ^ 2 / 3)).re =
      (c.re * d.re ^ 2 + σ * d.re * c.re ^ 2 + c.re ^ 3 / 3) -
        (c.re * d.im ^ 2 + σ * τ * d.im * c.re ^ 2 + τ ^ 2 * c.re ^ 3 / 3) -
        2 * τ * (c.re * d.re * d.im + σ * (d.re * τ + d.im) * c.re ^ 2 / 2 + τ * c.re ^ 3 / 3) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, sq,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, hc]
  ring

theorem sector_iff_arg (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ < Real.pi / 2) (z : ℂ) :
    (z ≠ 0 ∧ |Complex.arg z| ≤ θ) ↔ (0 < z.re ∧ |z.im| ≤ Real.tan θ * z.re) :=
  Stages.sector_iff_arg_aux θ hθ hθ' z

theorem stages_lower (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (ε : ℝ) (hε : 0 < ε) (s : ℕ)
    (a : Fin s → Fin k → ℂ) (ha : ∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re)
    (horder : (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N) :
    Real.sqrt (1 + ε ^ 2) / (2 * ε) ≤ s := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  -- the coefficients of the two letters `gen 0`, `gen 1`, extended by zero
  obtain ⟨f₀, f₁, hf⟩ : ∃ f₀ f₁ : ℕ → ℂ, ∀ i : Fin s, f₀ i = a i 0 ∧ f₁ i = a i 1 :=
    ⟨fun m => if h : m < s then a ⟨m, h⟩ 0 else 0, fun m => if h : m < s then a ⟨m, h⟩ 1 else 0,
      fun i => by simp⟩
  -- the order condition in the representation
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
  -- every coefficient of the staircase is in the sector
  have hsec : ∀ m < 2 * s, 0 < (c m).re ∧ |(c m).im| ≤ ε * (c m).re := by
    intro m hm
    have hi : m / 2 < s := by omega
    rw [hcdef, cseq]
    split_ifs
    · rw [(hf ⟨m / 2, hi⟩).1]; exact ha _ _
    · rw [(hf ⟨m / 2, hi⟩).2]; exact ha _ _
  -- at least one stage
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · simp [uc] at hU
    · exact h
  -- real coordinates `c m = x m (1 + i τ m)`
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
  have hQ' : ∑ m ∈ range (2 * s), (segP x m - segR x τ m - 2 * τ m * segC x τ m) = 0 := by
    have h := congrArg Complex.re hQ
    rw [qc, Complex.re_sum, Complex.zero_re] at h
    rw [← h]
    refine sum_congr rfl fun m hm => ?_
    have hm' := mem_range.1 hm
    rw [hsgc m, re_term (c m) (dc c m) (sg m) (τ m) (him m hm'), segP, segR, segC, hdr_eq m,
      hdi_eq m hm'.le]
  have hcore := lower_core (2 * s) (by omega) x τ ε hε hx hτ
    (by rw [hrh_eq, hU]; rfl) (by rw [hdr_eq, hD]; rfl) (by rw [hdi_eq _ le_rfl, hD]; rfl) hQ'
  rw [div_le_iff₀ hε] at hcore
  rw [div_le_iff₀ (by positivity)]
  calc Real.sqrt (1 + ε ^ 2) ≤ ((2 * s : ℕ) : ℝ) * ε := hcore
    _ = s * (2 * ε) := by push_cast; ring

theorem stages_lower_arg (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (θ : ℝ) (hθ : 0 < θ)
    (hθ' : θ < Real.pi / 2) (s : ℕ) (a : Fin s → Fin k → ℂ)
    (ha : ∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ)
    (horder : (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N) :
    1 / (2 * Real.sin θ) ≤ s := by
  have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ hθ'
  have h := stages_lower k N hk hN (Real.tan θ) htan s a
    (fun i j => (sector_iff_arg θ hθ.le hθ' (a i j)).1 (ha i j)) horder
  rwa [sqrt_one_add_tan_sq_div θ hθ hθ'] at h

theorem stages_upper (n : ℕ) (hn : 3 ≤ n) :
    ∃ a : Fin (82 * n) → Fin 2 → ℂ,
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ 1536129812 / 10 ^ 9 / (82 * n) * (a i j).re) ∧
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 :=
  Stages.stages_upper_aux n hn

theorem stages_upper_eps (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : ℕ) (a : Fin s → Fin 2 → ℂ), (s : ℝ) ≤ 1536129812 / 10 ^ 9 / ε + 246 ∧
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 := by
  set L : ℝ := 1536129812 / 10 ^ 9 with hL
  have hL0 : 0 < L := by rw [hL]; norm_num
  set x : ℝ := L / (82 * ε) with hx
  have hx0 : 0 ≤ x := by positivity
  set n : ℕ := max 3 ⌈x⌉₊ with hn_def
  have hn : 3 ≤ n := le_max_left _ _
  have hnx : x ≤ n := (Nat.le_ceil x).trans (by exact_mod_cast le_max_right 3 ⌈x⌉₊)
  have hn3 : (n : ℝ) ≤ x + 3 := by
    rcases le_total ⌈x⌉₊ 3 with h | h
    · rw [hn_def, max_eq_left h]; push_cast; linarith
    · rw [hn_def, max_eq_right h]
      linarith [Nat.ceil_lt_add_one hx0]
  have hnpos : (0 : ℝ) < n := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨a, ha, horder⟩ := stages_upper n hn
  refine ⟨82 * n, a, ?_, ?_, horder⟩
  · have hxe : 82 * x = L / ε := by rw [hx]; field_simp
    push_cast
    linarith
  · intro i j
    obtain ⟨h0, h1⟩ := ha i j
    refine ⟨h0, h1.trans (mul_le_mul_of_nonneg_right ?_ h0.le)⟩
    rw [div_le_iff₀ (by positivity)]
    have hLx : 82 * ε * x = L := by rw [hx]; field_simp
    calc (1536129812 / 10 ^ 9 : ℝ) = L := hL.symm
      _ = 82 * ε * x := hLx.symm
      _ ≤ 82 * ε * n := mul_le_mul_of_nonneg_left hnx (by positivity)
      _ = ε * (82 * n) := by ring

/-- For every number `k` of letters and every order `N`, methods of order `N` with every
coefficient in the sector of slope `ε` and at most `C (1 + 1 / ε)` stages. -/
theorem stages_upper_every (k N : ℕ) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∃ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (s : ℝ) ≤ C * (1 + 1 / ε) ∧
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N :=
  UN.upper_every k N

theorem stages_lower_two (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (ε : ℝ) (hε : 0 < ε) (s : ℕ)
    (a : Fin s → Fin k → ℂ) (ha : ∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re)
    (horder : (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N) :
    1 / 2 + 129713 / 100000 * (1 - 132727 / 10000 * (ε + Real.sqrt (1 + ε ^ 2)) * ε
      - 41144 / 10000 * ε ^ 2) / ((ε + Real.sqrt (1 + ε ^ 2)) * ε) ≤ s :=
  Stages.stages_lower_two_aux k N hk hN ε hε s a ha horder

theorem stages_liminf_two (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) →
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N →
      (129713 / 100000 - δ) / ε ≤ s :=
  Stages.stages_liminf_two_aux k N hk hN δ hδ

theorem stages_upper_lim (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ (s : ℕ) (a : Fin s → Fin 2 → ℂ),
      (s : ℝ) ≤ (1436745 / 1000000 + δ) / ε ∧
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 :=
  Stages.stages_upper_lim_main δ hδ

theorem stages_liminf_two_arg (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (δ : ℝ) (hδ : 0 < δ) :
    ∃ θ₀ > 0, ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∀ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) →
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N →
      (129713 / 100000 - δ) / θ ≤ s :=
  Stages.liminf_arg_of (fun s (a : Fin s → Fin k → ℂ) =>
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N)
    (129713 / 100000) (fun δ hδ => stages_liminf_two k N hk hN δ hδ) δ hδ

theorem stages_upper_every_arg (k N : ℕ) :
    ∃ C : ℝ, ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 → ∃ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (s : ℝ) ≤ C / θ ∧
      (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) ∧
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N :=
  Stages.upper_every_arg_of (fun s (a : Fin s → Fin k → ℂ) =>
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N)
    (stages_upper_every k N)

theorem stages_upper_lim_arg (δ : ℝ) (hδ : 0 < δ) :
    ∃ θ₀ > 0, ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ (s : ℕ) (a : Fin s → Fin 2 → ℂ),
      (s : ℝ) ≤ (1436745 / 1000000 + δ) / θ ∧
      (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) ∧
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 :=
  Stages.upper_lim_arg_of (fun s (a : Fin s → Fin 2 → ℂ) =>
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3)
    (1436745 / 1000000) (by norm_num) (fun δ hδ => stages_upper_lim δ hδ) δ hδ

theorem integral_sq_le_of_moments (g : ℝ → ℝ) (hg : LipschitzWith 1 g) (h0 : g 0 = 0) (h1 : g 1 = 0)
    (hm0 : ∫ t in (0 : ℝ)..1, g t = 0) (hm1 : ∫ t in (0 : ℝ)..1, t * g t = 0) :
    ∫ t in (0 : ℝ)..1, g t ^ 2 ≤ (3 * Real.sqrt 2 - 4) / 24 :=
  M1.m1_bound g hg h0 h1 hm0 hm1

theorem integral_sq_attained :
    ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧ g 0 = 0 ∧ g 1 = 0 ∧
      ∫ t in (0 : ℝ)..1, g t = 0 ∧ ∫ t in (0 : ℝ)..1, t * g t = 0 ∧
      ∫ t in (0 : ℝ)..1, g t ^ 2 = (3 * Real.sqrt 2 - 4) / 24 :=
  M1.m1_attained

theorem stages_liminf_kappa (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) →
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N →
      (1 / Real.sqrt (6 * Real.sqrt 2 - 8) - δ) / ε ≤ s :=
  M1.stages_liminf_kappa_main k N hk hN δ hδ

theorem stages_liminf_kappa_arg (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (δ : ℝ) (hδ : 0 < δ) :
    ∃ θ₀ > 0, ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∀ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) →
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N →
      (1 / Real.sqrt (6 * Real.sqrt 2 - 8) - δ) / θ ≤ s :=
  Stages.liminf_arg_of (fun s (a : Fin s → Fin k → ℂ) =>
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N)
    (1 / Real.sqrt (6 * Real.sqrt 2 - 8)) (fun δ hδ => stages_liminf_kappa k N hk hN δ hδ) δ hδ

theorem stages_upper_kappa (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ (s : ℕ) (a : Fin s → Fin 2 → ℂ),
      (s : ℝ) ≤ (1 / Real.sqrt (6 * Real.sqrt 2 - 8) + δ) / ε ∧
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 :=
  K3.stages_upper_kappa_main δ hδ

theorem stages_upper_kappa_arg (δ : ℝ) (hδ : 0 < δ) :
    ∃ θ₀ > 0, ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ (s : ℕ) (a : Fin s → Fin 2 → ℂ),
      (s : ℝ) ≤ (1 / Real.sqrt (6 * Real.sqrt 2 - 8) + δ) / θ ∧
      (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) ∧
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 :=
  Stages.upper_lim_arg_of (fun s (a : Fin s → Fin 2 → ℂ) =>
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3)
    (1 / Real.sqrt (6 * Real.sqrt 2 - 8)) (by positivity) (fun δ hδ => stages_upper_kappa δ hδ) δ hδ

theorem stages_kappa_arg (δ : ℝ) (hδ : 0 < δ) :
    ∃ θ₀ > 0, ∀ θ : ℝ, 0 < θ → θ < θ₀ →
      (∃ (s : ℕ) (a : Fin s → Fin 2 → ℂ),
        (s : ℝ) ≤ (1 / Real.sqrt (6 * Real.sqrt 2 - 8) + δ) / θ ∧
        (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) ∧
        (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3) ∧
      ∀ (s : ℕ) (a : Fin s → Fin 2 → ℂ),
        (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) →
        (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 →
        (1 / Real.sqrt (6 * Real.sqrt 2 - 8) - δ) / θ ≤ s := by
  obtain ⟨θ₁, h₁, hu⟩ := stages_upper_kappa_arg δ hδ
  obtain ⟨θ₂, h₂, hl⟩ := stages_liminf_kappa_arg 2 3 le_rfl le_rfl δ hδ
  refine ⟨min θ₁ θ₂, lt_min h₁ h₂, fun θ hθ hθ0 => ⟨hu θ hθ (lt_of_lt_of_le hθ0 (min_le_left _ _)),
    fun s a ha horder => hl θ hθ (lt_of_lt_of_le hθ0 (min_le_right _ _)) s a ha horder⟩⟩

end PositiveSplitting
