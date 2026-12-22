/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Part1.Trotter

@[expose] public section

/-!
# Staircases, relaxed words, and the facts (`σ_0` kills the error), (small `μ`) and A(1)

In `TA k N`. `sector ε = {z | 0 < Re z, |Im z| < ε Re z}`, an
open convex cone of `ℂ`.

* `stair k N L`: the staircase `∏_{b ∈ L} ∏_j exp(b_j X_j)`; `relax k N L`: the relaxed word
  `∏_{b ∈ L} exp(∑_j b_j X_j)`; `IsStair ε`, `IsRelax ε`: with all coefficients in the sector.
* (`σ_0` kills the error) `sig_zero_err`: `σ_0` kills the error of a staircase of order `m ≥ 1`.
* (small `μ`) `sig_stair`, `eventually_inS_sigCoeffs`: for `μ` small, `σ_μ` of a staircase is a relaxed
  word with coefficients in the sector.
* A(1) `claimA_one`: a relaxed word of order `1` and time `c` is a limit of staircases of order
  `1` and time `c`.
-/

namespace PositiveSplitting

open Finset Filter Topology

variable {k N : ℕ}

/-! ### The open sector -/

/-- The open sector `|Im z| < ε Re z`. -/
def sector (ε : ℝ) : Set ℂ := {z | 0 < z.re ∧ |z.im| < ε * z.re}

theorem isOpen_sector (ε : ℝ) : IsOpen (sector ε) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (Complex.continuous_im.abs) (continuous_const.mul Complex.continuous_re))

theorem sector_add {ε : ℝ} {a b : ℂ} (ha : a ∈ sector ε) (hb : b ∈ sector ε) :
    a + b ∈ sector ε := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  refine ⟨by simp only [Complex.add_re]; linarith, ?_⟩
  simp only [Complex.add_re, Complex.add_im]
  calc |a.im + b.im| ≤ |a.im| + |b.im| := abs_add_le _ _
    _ < ε * a.re + ε * b.re := add_lt_add ha2 hb2
    _ = ε * (a.re + b.re) := by ring

theorem sector_ofReal_mul {ε : ℝ} {a : ℂ} (ha : a ∈ sector ε) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) * a ∈ sector ε := by
  obtain ⟨ha1, ha2⟩ := ha
  refine ⟨by simp only [Complex.re_ofReal_mul]; positivity, ?_⟩
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos ht]
  nlinarith

theorem one_mem_sector {ε : ℝ} (hε : 0 < ε) : (1 : ℂ) ∈ sector ε :=
  ⟨by simp, by simpa using hε⟩

theorem sector_sub {ε : ℝ} {a : ℂ} (ha : a ∈ sector ε) : 0 < a.re ∧ |a.im| ≤ ε * a.re :=
  ⟨ha.1, ha.2.le⟩

/-! ### Staircases and relaxed words -/

/-- The staircase `∏_{b ∈ L} ∏_j exp(b_j X_j)`. -/
noncomputable def stair (k N : ℕ) (L : List (Fin k → ℂ)) : TA k N := (L.map (tblock k N)).prod

/-- The exponential of a degree one element `∑_j b_j X_j`. -/
noncomputable def rfac (k N : ℕ) (b : Fin k → ℂ) : TA k N := texp k N (∑ j, b j • xl k N j)

/-- The relaxed word `∏_{b ∈ L} exp(∑_j b_j X_j)`. -/
noncomputable def relax (k N : ℕ) (L : List (Fin k → ℂ)) : TA k N := (L.map (rfac k N)).prod

/-- All coefficients in the sector. -/
def InS (ε : ℝ) (L : List (Fin k → ℂ)) : Prop := ∀ b ∈ L, ∀ j, b j ∈ sector ε

/-- A staircase with coefficients in the sector. -/
def IsStair (k N : ℕ) (ε : ℝ) (P : TA k N) : Prop := ∃ L, InS ε L ∧ P = stair k N L

/-- A relaxed word with coefficients in the sector. -/
def IsRelax (k N : ℕ) (ε : ℝ) (R : TA k N) : Prop := ∃ L, InS ε L ∧ R = relax k N L

theorem inS_append {ε : ℝ} {L L' : List (Fin k → ℂ)} (h : InS ε L) (h' : InS ε L') :
    InS ε (L ++ L') := by
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact h b hb
  · exact h' b hb

theorem stair_append (L L' : List (Fin k → ℂ)) :
    stair k N (L ++ L') = stair k N L * stair k N L' := by
  simp [stair, List.map_append, List.prod_append]

theorem relax_append (L L' : List (Fin k → ℂ)) :
    relax k N (L ++ L') = relax k N L * relax k N L' := by
  simp [relax, List.map_append, List.prod_append]

theorem IsStair.mul {ε : ℝ} {P Q : TA k N} (hP : IsStair k N ε P) (hQ : IsStair k N ε Q) :
    IsStair k N ε (P * Q) := by
  obtain ⟨L, hL, rfl⟩ := hP
  obtain ⟨L', hL', rfl⟩ := hQ
  exact ⟨L ++ L', inS_append hL hL', (stair_append L L').symm⟩

theorem isStair_one (ε : ℝ) : IsStair k N ε 1 := ⟨[], fun b hb => by simp at hb, by simp [stair]⟩

theorem isStair_list_prod {ε : ℝ} (l : List (TA k N)) (h : ∀ P ∈ l, IsStair k N ε P) :
    IsStair k N ε l.prod := by
  induction l with
  | nil => simpa using isStair_one ε
  | cons P l ih =>
    rw [List.prod_cons]
    exact (h P (by simp)).mul (ih fun Q hQ => h Q (by simp [hQ]))

theorem dil_stair (t : ℂ) (L : List (Fin k → ℂ)) :
    dil k N t (stair k N L) = stair k N (L.map fun b j => t * b j) := by
  simp [stair, map_list_prod, List.map_map, Function.comp_def, dil_tblock]

theorem tblock_zero : tblock k N (fun _ => (0 : ℂ)) = 1 := by
  simp [tblock, texp_zero]

theorem IsStair.dil {ε : ℝ} {P : TA k N} (hP : IsStair k N ε P) {t : ℝ} (ht : 0 ≤ t) :
    IsStair k N ε (dil k N t P) := by
  obtain ⟨L, hL, rfl⟩ := hP
  rcases ht.lt_or_eq with ht | rfl
  · refine ⟨_, ?_, dil_stair _ L⟩
    intro b hb j
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    exact sector_ofReal_mul (hL b' hb' j) ht
  · rw [dil_stair]
    have : stair k N (L.map fun b (j : Fin k) => ((0 : ℝ) : ℂ) * b j) = 1 := by
      simp only [Complex.ofReal_zero, zero_mul, stair, List.map_map, Function.comp_def,
        tblock_zero]
      simp
    rw [this]
    exact isStair_one ε

/-! ### Degree one parts -/

/-- The degree one part `∑_{b ∈ L} ∑_j b_j X_j`. -/
noncomputable def lin (k N : ℕ) (L : List (Fin k → ℂ)) : TA k N :=
  (L.map fun b => ∑ j, b j • xl k N j).sum

theorem lin_mem (L : List (Fin k → ℂ)) : lin k N L ∈ tfil k N 1 :=
  list_sum_mem fun x hx => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
    exact lin_mem_tfil b

theorem one_sub_mem_of {x s : TA k N} (h : x - 1 - s ∈ tfil k N 2) (hs : s ∈ tfil k N 1) :
    x - 1 ∈ tfil k N 1 := by
  have := add_mem (tfil_anti (by norm_num) h) hs
  rwa [sub_add_cancel] at this

theorem prod_sub_one_sub_sum_mem (l : List (TA k N × TA k N))
    (h : ∀ p ∈ l, p.1 - 1 - p.2 ∈ tfil k N 2 ∧ p.2 ∈ tfil k N 1) :
    (l.map Prod.fst).prod - 1 - (l.map Prod.snd).sum ∈ tfil k N 2 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hp, hps⟩ := h p (by simp)
    have hl := ih fun q hq => h q (by simp [hq])
    have hls : (l.map Prod.snd).sum ∈ tfil k N 1 :=
      list_sum_mem fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
        exact (h q (by simp [hq])).2
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have key := mul_sub_one_sub_add_eq p.1 (l.map Prod.fst).prod p.2 (l.map Prod.snd).sum
    rw [key]
    have h3 : (p.1 - 1) * ((l.map Prod.fst).prod - 1) ∈ tfil k N (1 + 1) :=
      mul_mem_tfil (d := 1) (e := 1) (one_sub_mem_of hp hps) (one_sub_mem_of hl hls)
    exact add_mem (add_mem hp hl) h3

theorem stair_sub_one_sub_lin (L : List (Fin k → ℂ)) :
    stair k N L - 1 - lin k N L ∈ tfil k N 2 := by
  have := prod_sub_one_sub_sum_mem (k := k) (N := N)
    (L.map fun b => (tblock k N b, ∑ j, b j • xl k N j)) (by
      intro p hp
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hp
      exact ⟨tblock_sub_one_sub_mem b, lin_mem_tfil b⟩)
  simpa [stair, lin, List.map_map, Function.comp_def] using this

theorem relax_sub_one_sub_lin (L : List (Fin k → ℂ)) :
    relax k N L - 1 - lin k N L ∈ tfil k N 2 := by
  have := prod_sub_one_sub_sum_mem (k := k) (N := N)
    (L.map fun b => (rfac k N b, ∑ j, b j • xl k N j)) (by
      intro p hp
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hp
      exact ⟨texp_sub_one_sub_mem (lin_mem_tfil b), lin_mem_tfil b⟩)
  have hr : rfac k N = fun b => texp k N (∑ j, b j • xl k N j) := rfl
  simpa [relax, lin, hr, List.map_map, Function.comp_def] using this

/-! ### (`σ_0` kills the error): `σ_0` kills the error -/

theorem prod_texp_smul_ysum (l : List ℂ) :
    (l.map fun a => texp k N (a • ysum k N)).prod = texp k N (l.sum • ysum k N) := by
  induction l with
  | nil => simp [texp_zero]
  | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.sum_cons, texp_add_ysum]

theorem sig_zero_xl (j : Fin k) : sig k N 0 (xl k N j) = (k : ℂ)⁻¹ • ysum k N := by
  rw [sig_xl, sigImg, zero_smul, add_zero]

theorem sig_zero_tblock (b : Fin k → ℂ) :
    sig k N 0 (tblock k N b) = texp k N ((∑ j, b j * (k : ℂ)⁻¹) • ysum k N) := by
  rw [tblock, map_list_prod, List.map_ofFn, ← List.sum_ofFn, ← prod_texp_smul_ysum, List.map_ofFn]
  congr 1
  refine List.ofFn_inj.2 (funext fun j => ?_)
  simp only [Function.comp_apply, map_texp, map_smul, sig_zero_xl, smul_smul]

theorem sig_zero_stair (L : List (Fin k → ℂ)) :
    sig k N 0 (stair k N L) =
      texp k N ((L.map fun b => ∑ j, b j * (k : ℂ)⁻¹).sum • ysum k N) := by
  rw [stair, map_list_prod, List.map_map, ← prod_texp_smul_ysum, List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp_apply, sig_zero_tblock]

theorem xl_eq_qb (hN : 1 ≤ N) (j : Fin k) :
    xl k N j = qb k N ⟨[j], by simpa using hN⟩ := by
  rw [qb_apply, xl, gword_singleton]

theorem repr_ysum (hN : 1 ≤ N) (j : Fin k) :
    (qb k N).repr (ysum k N) ⟨[j], by simpa using hN⟩ = 1 := by
  rw [ysum, map_sum]
  simp_rw [xl_eq_qb hN, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.single_apply, Subtype.mk.injEq, List.cons.injEq, and_true]
  simp

theorem eq_zero_of_smul_ysum_mem (hk : k ≠ 0) (hN : 1 ≤ N) {a : ℂ}
    (h : a • ysum k N ∈ tfil k N 2) : a = 0 := by
  have h1 : proj k N 1 (a • ysum k N) = a • ysum k N :=
    by rw [proj_of_mem_tgr (Submodule.smul_mem _ a ysum_mem_tgr), ite_eq_left rfl]
  have h0 : a • ysum k N = 0 := by rw [← h1]; exact proj_eq_zero_of_mem_tfil h (by norm_num)
  have := congrArg (fun y => (qb k N).repr y ⟨[⟨0, Nat.pos_of_ne_zero hk⟩], by simpa using hN⟩) h0
  simpa [repr_ysum hN] using this

theorem texp_smul_ysum_sub_mem (a c : ℂ) :
    texp k N (a • ysum k N) - texp k N (c • ysum k N) - (a - c) • ysum k N ∈ tfil k N 2 := by
  have := sub_mem (texp_sub_one_sub_mem (smul_ysum_mem_tfil (k := k) (N := N) a))
    (texp_sub_one_sub_mem (smul_ysum_mem_tfil (k := k) (N := N) c))
  convert this using 1
  rw [sub_smul]; abel

/-- (`σ_0` kills the error): `σ_0` kills the error of a staircase of order `m ≥ 1`. -/
theorem sig_zero_err (hk : k ≠ 0) (hN : 1 ≤ N) {m : ℕ} (hm : 1 ≤ m) {c : ℂ}
    {L : List (Fin k → ℂ)} (hP : HasOrder m c (stair k N L)) :
    sig k N 0 (err m c (stair k N L)) = 0 := by
  rw [← err_sig hk]
  have hS := hP.sig hk 0
  rw [sig_zero_stair] at hS ⊢
  set τ := (L.map fun b => ∑ j, b j * (k : ℂ)⁻¹).sum
  have hτ : τ = c := by
    have h2 : texp k N (τ • ysum k N) - texp k N (c • ysum k N) ∈ tfil k N 2 :=
      tfil_anti (by omega) hS
    have := sub_mem h2 (texp_smul_ysum_sub_mem (k := k) (N := N) τ c)
    rw [sub_sub_cancel] at this
    exact sub_eq_zero.1 (eq_zero_of_smul_ysum_mem hk hN this)
  rw [hτ, err_texp_ysum]

/-! ### (small `μ`): small `μ` gives relaxed words -/

/-- The coefficients of `σ_μ (exp(a X_j))` on the letters. -/
noncomputable def sigCoeff (k : ℕ) (μ a : ℂ) (j : Fin k) : Fin k → ℂ :=
  fun i => a * ((1 - μ) * (k : ℂ)⁻¹ + if i = j then μ else 0)

theorem sig_texp_xl (μ a : ℂ) (j : Fin k) :
    sig k N μ (texp k N (a • xl k N j)) = rfac k N (sigCoeff k μ a j) := by
  rw [map_texp, map_smul, sig_xl, sigImg_eq_sum, rfac, smul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  rfl

theorem sig_tblock (μ : ℂ) (b : Fin k → ℂ) :
    sig k N μ (tblock k N b) = relax k N (List.ofFn fun j => sigCoeff k μ (b j) j) := by
  rw [tblock, map_list_prod, List.map_ofFn, relax, List.map_ofFn]
  congr 1
  refine List.ofFn_inj.2 (funext fun j => ?_)
  simp only [Function.comp_apply, sig_texp_xl]

/-- The coefficient list of `σ_μ` of a staircase. -/
noncomputable def sigList (k : ℕ) (μ : ℂ) (L : List (Fin k → ℂ)) : List (Fin k → ℂ) :=
  L.flatMap fun b => List.ofFn fun j => sigCoeff k μ (b j) j

theorem relax_flatMap (L : List (Fin k → ℂ)) (f : (Fin k → ℂ) → List (Fin k → ℂ)) :
    relax k N (L.flatMap f) = (L.map fun b => relax k N (f b)).prod := by
  induction L with
  | nil => simp [relax]
  | cons b L ih => rw [List.flatMap_cons, relax_append, ih, List.map_cons, List.prod_cons]

theorem stair_flatMap (L : List (Fin k → ℂ)) (f : (Fin k → ℂ) → List (Fin k → ℂ)) :
    stair k N (L.flatMap f) = (L.map fun b => stair k N (f b)).prod := by
  induction L with
  | nil => simp [stair]
  | cons b L ih => rw [List.flatMap_cons, stair_append, ih, List.map_cons, List.prod_cons]

theorem sig_stair (μ : ℂ) (L : List (Fin k → ℂ)) :
    sig k N μ (stair k N L) = relax k N (sigList k μ L) := by
  rw [stair, map_list_prod, List.map_map, sigList, relax_flatMap]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp_apply, sig_tblock]

theorem eventually_inS_sigList (hk : k ≠ 0) {ε : ℝ} {L : List (Fin k → ℂ)} (hL : InS ε L) :
    ∀ᶠ μ in 𝓝 (0 : ℂ), InS ε (sigList k μ L) := by
  have hpt : ∀ b ∈ L, ∀ j i, ∀ᶠ μ in 𝓝 (0 : ℂ), sigCoeff k μ (b j) j i ∈ sector ε := by
    intro b hb j i
    have hcont : Continuous fun μ : ℂ => sigCoeff k μ (b j) j i := by
      by_cases h : i = j <;> simp only [sigCoeff, h, ite_true, ite_false] <;> fun_prop
    have h0 : sigCoeff k 0 (b j) j i ∈ sector ε := by
      have : sigCoeff k 0 (b j) j i = (((k : ℝ)⁻¹ : ℝ) : ℂ) * b j := by
        simp [sigCoeff, mul_comm]
      rw [this]
      exact sector_ofReal_mul (hL b hb j) (by positivity)
    exact hcont.continuousAt.eventually_mem ((isOpen_sector ε).mem_nhds h0)
  have hall : ∀ᶠ μ in 𝓝 (0 : ℂ), ∀ b ∈ L, ∀ j i, sigCoeff k μ (b j) j i ∈ sector ε := by
    classical
    have h2 : ∀ᶠ μ in 𝓝 (0 : ℂ), ∀ b ∈ L.toFinset, ∀ j i, sigCoeff k μ (b j) j i ∈ sector ε := by
      rw [eventually_all_finset]
      intro b hb
      simp only [eventually_all]
      exact hpt b (List.mem_toFinset.1 hb)
    filter_upwards [h2] with μ hμ
    exact fun b hb => hμ b (List.mem_toFinset.2 hb)
  filter_upwards [hall] with μ hμ
  intro b' hb' i
  obtain ⟨b, hb, hb'⟩ := List.mem_flatMap.1 hb'
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb'
  exact hμ b hb j i

/-! ### A(1) -/

/-- Claim A(m): a relaxed word of order `m` and time `c > 0` is a limit of staircases of order `m`
and time `c`. -/
def ClaimA (k N : ℕ) (ε : ℝ) (m : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ R : TA k N, IsRelax k N ε R → HasOrder m (c : ℂ) R →
    R ∈ closure {P | IsStair k N ε P ∧ HasOrder m (c : ℂ) P}

theorem stair_replicate (n : ℕ) (b : Fin k → ℂ) :
    stair k N (List.replicate n b) = tblock k N b ^ n := by
  simp [stair, List.map_replicate, List.prod_replicate]

theorem lin_flatMap (L : List (Fin k → ℂ)) (f : (Fin k → ℂ) → List (Fin k → ℂ)) :
    lin k N (L.flatMap f) = (L.map fun b => lin k N (f b)).sum := by
  induction L with
  | nil => simp [lin]
  | cons b L ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    simp [lin, List.map_append, List.sum_append]

theorem lin_replicate {n : ℕ} (hn : n ≠ 0) (b : Fin k → ℂ) :
    lin k N (List.replicate n (fun j => (n : ℂ)⁻¹ * b j)) = ∑ j, b j • xl k N j := by
  rw [lin, List.map_replicate, List.sum_replicate, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn)]

theorem claimA_one (ε : ℝ) : ClaimA k N ε 1 := by
  rintro c - R ⟨L, hL, rfl⟩ hR
  let f : ℕ → List (Fin k → ℂ) := fun n =>
    L.flatMap fun b => List.replicate n (fun j => (n : ℂ)⁻¹ * b j)
  have hlim : Tendsto (fun n => stair k N (f n)) atTop (𝓝 (relax k N L)) := by
    simp only [f, stair_flatMap, stair_replicate, relax]
    exact tendsto_list_prod L fun b _ => tendsto_trotter b
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  refine ⟨⟨f n, ?_, rfl⟩, ?_⟩
  · intro b' hb' j
    obtain ⟨b, hb, hb'⟩ := List.mem_flatMap.1 hb'
    rw [List.eq_of_mem_replicate hb']
    show (n : ℂ)⁻¹ * b j ∈ sector ε
    have : ((n : ℂ))⁻¹ * b j = (((n : ℝ)⁻¹ : ℝ) : ℂ) * b j := by push_cast; rfl
    rw [this]
    exact sector_ofReal_mul (hL b hb j) (by positivity)
  · have hlin : lin k N (f n) = lin k N L := by
      simp only [f, lin_flatMap, lin_replicate hn0]
      rfl
    rw [hasOrder_one_iff (stair_sub_one_sub_lin (f n)), hlin,
      ← hasOrder_one_iff (relax_sub_one_sub_lin L)]
    exact hR

end PositiveSplitting
