/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Part1.Words
public import PositiveSplitting.Part1.Roots
public import PositiveSplitting.Part1.Poly
public import PositiveSplitting.Part1.Separation
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Sequences

@[expose] public section

/-!
# The induction A(m) ⇒ A(m+1)

`errCone k N ε m` is the set of nonnegative combinations of errors
of staircases of order `m` and time `> 0` (the cone `C`), seen in `TA k N` as a real space.

* Step 1 `neg_mem_closure_errCone`: `-C ⊆ closure C`, by separation, (`σ_0` kills the error), (sum over the roots of unity), (small `μ`), A(m) and a
  real polynomial vanishing on an interval. With `cone_decomp`, `C` is the space it spans.
* Step 2 `claimA_succ`: the correction by dilated staircases, (errors add), and a final dilation.
* `claimA`: A(m) for every `m ≥ 1`.
-/

namespace PositiveSplitting

open Finset Filter Topology

variable {k N : ℕ}

/-! ### Products of elements of order `m` -/

theorem hasOrder_zero_one (m : ℕ) : HasOrder m (0 : ℂ) (1 : TA k N) := by
  rw [HasOrder, zero_smul, texp_zero, sub_self]; exact zero_mem _

theorem err_zero_one (m : ℕ) : err m (0 : ℂ) (1 : TA k N) = 0 := by
  rw [err, zero_smul, texp_zero, sub_self, map_zero]

theorem hasOrder_list_prod {α : Type*} {m : ℕ} (l : List α) (F : α → TA k N) (T : α → ℂ)
    (h : ∀ a ∈ l, HasOrder m (T a) (F a)) :
    HasOrder m (l.map T).sum (l.map F).prod ∧
      err m (l.map T).sum (l.map F).prod = (l.map fun a => err m (T a) (F a)).sum := by
  induction l with
  | nil => exact ⟨hasOrder_zero_one m, by simpa using err_zero_one m⟩
  | cons a l ih =>
    obtain ⟨ih1, ih2⟩ := ih fun b hb => h b (by simp [hb])
    have ha := h a (by simp)
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact ⟨ha.mul ih1, by rw [err_mul ha ih1, ih2]⟩

/-! ### The cone of errors -/

/-- Admissible data: a weight `≥ 0`, a staircase of order `m`, its time `> 0`. -/
def Adm (k N : ℕ) (ε : ℝ) (m : ℕ) (p : ℝ × TA k N × ℝ) : Prop :=
  0 ≤ p.1 ∧ IsStair k N ε p.2.1 ∧ 0 < p.2.2 ∧ HasOrder m (p.2.2 : ℂ) p.2.1

/-- The combination `∑ weight • error`. -/
noncomputable def combo (m : ℕ) (l : List (ℝ × TA k N × ℝ)) : TA k N :=
  (l.map fun p => p.1 • err m (p.2.2 : ℂ) p.2.1).sum

/-- The cone `C` of nonnegative combinations of errors of staircases of order `m`. -/
def errCone (k N : ℕ) (ε : ℝ) (m : ℕ) : Set (TA k N) :=
  {x | ∃ l, (∀ p ∈ l, Adm k N ε m p) ∧ x = combo m l}

theorem errCone_cone (ε : ℝ) (m : ℕ) : IsCvxCone (errCone k N ε m) where
  zero_mem := ⟨[], by simp, by simp [combo]⟩
  add_mem := by
    rintro _ ⟨l, hl, rfl⟩ _ ⟨l', hl', rfl⟩
    refine ⟨l ++ l', fun p hp => ?_, by simp [combo, List.map_append, List.sum_append]⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact hl p hp
    · exact hl' p hp
  smul_mem := by
    rintro t ht _ ⟨l, hl, rfl⟩
    refine ⟨l.map fun p => (t * p.1, p.2), fun p hp => ?_, ?_⟩
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      obtain ⟨h1, h2⟩ := hl p' hp'
      exact ⟨mul_nonneg ht h1, h2⟩
    · simp only [combo, List.smul_sum, List.map_map, Function.comp_def, mul_smul]

theorem err_mem_errCone {ε : ℝ} {m : ℕ} {P : TA k N} (hP : IsStair k N ε P) {c : ℝ} (hc : 0 < c)
    (hPo : HasOrder m (c : ℂ) P) : err m (c : ℂ) P ∈ errCone k N ε m :=
  ⟨[(1, P, c)], by simpa [Adm] using ⟨hP, hc, hPo⟩, by simp [combo]⟩

theorem IsCvxCone.closure' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : IsCvxCone C) : IsCvxCone (closure C) where
  zero_mem := subset_closure hC.zero_mem
  add_mem _ hx _ hy := map_mem_closure₂ continuous_add hx hy fun a ha b hb => hC.add_mem a ha b hb
  smul_mem t ht _ hx := map_mem_closure (continuous_const_smul t) hx fun a ha => hC.smul_mem t ht a ha

/-! ### Step 1 -/

theorem sig_one (x : TA k N) : sig k N 1 x = x := by
  have h : sig k N 1 = AlgHom.id ℂ (TA k N) := by
    apply Ideal.Quotient.algHom_ext
    apply FreeAlgebra.hom_ext
    funext j
    simp only [AlgHom.comp_apply, Function.comp_apply]
    change sig k N 1 (xl k N j) = xl k N j
    rw [sig_xl, sigImg, zl, one_smul, add_sub_cancel]
  rw [h]; rfl

theorem continuous_err (m : ℕ) (c : ℂ) : Continuous fun P : TA k N => err m c P :=
  (continuous_proj _).comp (continuous_id.sub continuous_const)

theorem norm_omega_pow {K : ℕ} (hK : K ≠ 0) (j : ℕ) : ‖omega K ^ j‖ = 1 := by
  rw [norm_pow, (omega_isPrimitiveRoot hK).norm'_eq_one hK, one_pow]

/-- Step 1 for one error: `-e(P) ∈ closure C`. -/
theorem neg_err_mem_closure (hk : k ≠ 0) (hN : 1 ≤ N) {ε : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hA : ClaimA k N ε m) {L : List (Fin k → ℂ)} (hL : InS ε L) {c : ℝ} (hc : 0 < c)
    (hP : HasOrder m (c : ℂ) (stair k N L)) :
    -err m (c : ℂ) (stair k N L) ∈ closure (errCone k N ε m) := by
  by_contra hneg
  obtain ⟨f, hf0, hfe⟩ := exists_dual_pos (errCone_cone ε m) hneg
  have hfcl : ∀ x ∈ closure (errCone k N ε m), 0 ≤ f x := fun x hx =>
    closure_minimal (fun y hy => hf0 y hy) (isClosed_le continuous_const f.continuous) hx
  -- Errors of relaxed words of order `m` lie in the closure of the cone (A(m)).
  have hrel : ∀ R, IsRelax k N ε R → HasOrder m (c : ℂ) R →
      err m (c : ℂ) R ∈ closure (errCone k N ε m) := fun R hR hRo =>
    map_mem_closure (continuous_err m _) (hA c hc R hR hRo) fun P hP => err_mem_errCone hP.1 hc hP.2
  -- (small `μ`): a radius `r`.
  obtain ⟨r, hr, hrS⟩ := Metric.eventually_nhds_iff.1 (eventually_inS_sigList hk hL)
  have hK : m + 2 ≠ 0 := by omega
  -- (sum over the roots of unity) and positivity: `f (σ_t e) = 0` for `0 < t < r`.
  have hzero : ∀ t : ℝ, 0 < t → t < r → f (sig k N (t : ℂ) (err m (c : ℂ) (stair k N L))) = 0 := by
    intro t ht htr
    have hterm : ∀ j ∈ range (m + 2),
        0 ≤ f (sig k N ((t : ℂ) * omega (m + 2) ^ j) (err m (c : ℂ) (stair k N L))) := by
      intro j _
      have hnorm : dist ((t : ℂ) * omega (m + 2) ^ j) 0 < r := by
        rw [dist_zero_right, norm_mul, norm_omega_pow hK, mul_one, Complex.norm_real,
          Real.norm_of_nonneg ht.le]
        exact htr
      have hRel : IsRelax k N ε (sig k N ((t : ℂ) * omega (m + 2) ^ j) (stair k N L)) :=
        ⟨_, hrS hnorm, sig_stair _ L⟩
      have := hrel _ hRel (hP.sig hk _)
      rw [err_sig hk] at this
      exact hfcl _ this
    have hsum : ∑ j ∈ range (m + 2), sig k N ((t : ℂ) * omega (m + 2) ^ j)
        (err m (c : ℂ) (stair k N L)) = 0 := by
      rw [(isPolyFn_sig (err_mem_tgr m _ _)).sum_roots (by omega) (t : ℂ),
        sig_zero_err hk hN hm hP, smul_zero]
    have hfsum : ∑ j ∈ range (m + 2),
        f (sig k N ((t : ℂ) * omega (m + 2) ^ j) (err m (c : ℂ) (stair k N L))) = 0 := by
      rw [← map_sum, hsum, map_zero]
    have := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hfsum 0 (by simp)
    simpa using this
  -- The polynomial in `t`.
  obtain ⟨cf, hcf⟩ := isPolyFn_sig (k := k) (N := N) (err_mem_tgr m (c : ℂ) (stair k N L))
  have hpoly : ∀ t : ℝ, f (sig k N (t : ℂ) (err m (c : ℂ) (stair k N L))) =
      ∑ d ∈ range (m + 1 + 1), t ^ d * f (cf d) := by
    intro t
    have h := hcf (t : ℂ)
    simp only at h
    rw [h, map_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [← Complex.ofReal_pow, Complex.coe_smul, map_smul, smul_eq_mul]
  have hall := sum_pow_mul_eq_zero_of_Ioc (D := m + 1) (p := fun d => f (cf d)) (r := r / 2)
    (by positivity) (fun t ht => by rw [← hpoly]; exact hzero t ht.1 (by linarith [ht.2])) 1
  rw [← hpoly, Complex.ofReal_one, sig_one] at hall
  linarith

/-- Step 1: `-C ⊆ closure C`. -/
theorem neg_mem_closure_errCone (hk : k ≠ 0) (hN : 1 ≤ N) {ε : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hA : ClaimA k N ε m) : ∀ g ∈ errCone k N ε m, -g ∈ closure (errCone k N ε m) := by
  rintro _ ⟨l, hl, rfl⟩
  have hcl := (errCone_cone (k := k) (N := N) ε m).closure'
  induction l with
  | nil => simpa [combo] using hcl.zero_mem
  | cons p l ih =>
    have hp := hl p (by simp)
    have ih' := ih fun q hq => hl q (by simp [hq])
    simp only [combo, List.map_cons, List.sum_cons, neg_add] at ih' ⊢
    refine hcl.add_mem _ ?_ _ ih'
    obtain ⟨hp1, ⟨L, hL, hPL⟩, hp3, hp4⟩ := hp
    rw [hPL] at hp4 ⊢
    rw [← smul_neg]
    exact hcl.smul_mem _ hp1 _ (neg_err_mem_closure hk hN hm hA hL hp3 hp4)

/-! ### Step 2 -/

theorem dil_zero_of_isStair {ε : ℝ} {Q : TA k N} (hQ : IsStair k N ε Q) : dil k N 0 Q = 1 := by
  obtain ⟨L, _, rfl⟩ := hQ
  rw [dil_stair]
  simp only [zero_mul, stair, List.map_map, Function.comp_def, tblock_zero]
  simp

theorem adm_dil {ε : ℝ} {m : ℕ} {p : ℝ × TA k N × ℝ} (hp : Adm k N ε m p) {s : ℝ} (hs : 0 ≤ s) :
    IsStair k N ε (dil k N (s : ℂ) p.2.1) ∧
      HasOrder m ((s : ℂ) * p.2.2) (dil k N (s : ℂ) p.2.1) ∧
      err m ((s : ℂ) * p.2.2) (dil k N (s : ℂ) p.2.1) = (s ^ (m + 1)) • err m (p.2.2 : ℂ) p.2.1 := by
  obtain ⟨_, hQ, _, hQo⟩ := hp
  refine ⟨hQ.dil hs, hQo.dil _, ?_⟩
  rw [err_dil, ← Complex.ofReal_pow, Complex.coe_smul]

theorem ofReal_list_sum' {α : Type*} (l : List α) (f : α → ℝ) :
    (((l.map f).sum : ℝ) : ℂ) = (l.map fun a => (f a : ℂ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- Step 2: A(m) implies A(m+1). -/
theorem claimA_succ (hk : k ≠ 0) (hN : 1 ≤ N) {ε : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hA : ClaimA k N ε m) : ClaimA k N ε (m + 1) := by
  classical
  intro c hc R hR hRo
  obtain ⟨ι, hι, g, t, hgC, htc, ht0, ht00, hdec⟩ :=
    cone_decomp (errCone_cone (k := k) (N := N) ε m) (neg_mem_closure_errCone hk hN hm hA)
  choose l hl hgl using hgC
  obtain ⟨P, hPmem, hPlim⟩ :=
    mem_closure_iff_seq_limit.1 (hA c hc R hR (hRo.mono (Nat.le_succ m)))
  -- Notation.
  let w : ℕ → TA k N := fun n => -err m (c : ℂ) (P n)
  let ex : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
  let lam : ℕ → ι → ℝ × TA k N × ℝ → ℝ := fun n i p => (t i (w n) * p.1) ^ ex
  let G : ℕ → ι → TA k N := fun n i => ((l i).map fun p => dil k N (lam n i p : ℂ) p.2.1).prod
  let τ : ℕ → ι → ℂ := fun n i => ((l i).map fun p => (lam n i p : ℂ) * p.2.2).sum
  let H : ℕ → TA k N := fun n => ((Finset.univ.toList).map (G n)).prod
  let c' : ℕ → ℝ := fun n =>
    c + ((Finset.univ.toList).map fun i => ((l i).map fun p => lam n i p * p.2.2).sum).sum
  have hex : ex ≠ 0 := by positivity
  have hlam0 : ∀ n i, ∀ p ∈ l i, 0 ≤ lam n i p := fun n i p hp =>
    Real.rpow_nonneg (mul_nonneg (ht0 i _) (hl i p hp).1) _
  have hlampow : ∀ n i, ∀ p ∈ l i, lam n i p ^ (m + 1) = t i (w n) * p.1 := fun n i p hp =>
    Real.rpow_inv_natCast_pow (mul_nonneg (ht0 i _) (hl i p hp).1) (Nat.succ_ne_zero m)
  -- Each `G n i` is a staircase of order `m` with error `t_i (w n) • g i`.
  have hG : ∀ n i, IsStair k N ε (G n i) ∧ HasOrder m (τ n i) (G n i) ∧
      err m (τ n i) (G n i) = t i (w n) • g i := by
    intro n i
    obtain ⟨h1, h2⟩ := hasOrder_list_prod (l i) (fun p => dil k N (lam n i p : ℂ) p.2.1)
      (fun p => (lam n i p : ℂ) * p.2.2)
      (fun p hp => (adm_dil (hl i p hp) (hlam0 n i p hp)).2.1)
    refine ⟨isStair_list_prod _ fun Q hQ => ?_, h1, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hQ
      exact (adm_dil (hl i p hp) (hlam0 n i p hp)).1
    · rw [h2, hgl i, combo, List.smul_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      simp only [Function.comp_apply]
      rw [(adm_dil (hl i p hp) (hlam0 n i p hp)).2.2, hlampow n i p hp, mul_smul]
  -- `w n` is in the span of the cone.
  have hwspan : ∀ n, w n ∈ Submodule.span ℝ (errCone k N ε m) := fun n =>
    Submodule.neg_mem _ (Submodule.subset_span (err_mem_errCone (hPmem n).1 hc (hPmem n).2))
  -- `H n` is a staircase of order `m` with error `w n`.
  have hH : ∀ n, IsStair k N ε (H n) ∧
      HasOrder m ((Finset.univ.toList).map (τ n)).sum (H n) ∧
      err m ((Finset.univ.toList).map (τ n)).sum (H n) = w n := by
    intro n
    obtain ⟨h1, h2⟩ := hasOrder_list_prod (Finset.univ.toList) (G n) (τ n)
      (fun i _ => (hG n i).2.1)
    refine ⟨isStair_list_prod _ fun Q hQ => ?_, h1, ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hQ
      exact (hG n i).1
    · rw [h2]
      have : ((Finset.univ.toList).map fun i => err m (τ n i) (G n i)) =
          (Finset.univ.toList).map fun i => t i (w n) • g i :=
        List.map_congr_left fun i _ => (hG n i).2.2
      rw [this, Finset.sum_map_toList, ← hdec (w n) (hwspan n)]
  -- The corrected staircases `P n * H n` have order `m + 1` and time `c' n`.
  have hc'cast : ∀ n, ((c' n : ℝ) : ℂ) = (c : ℂ) + ((Finset.univ.toList).map (τ n)).sum := by
    intro n
    simp only [c', τ, Complex.ofReal_add, ofReal_list_sum', Complex.ofReal_mul]
  have hP' : ∀ n, IsStair k N ε (P n * H n) ∧ HasOrder (m + 1) (c' n : ℂ) (P n * H n) := by
    intro n
    obtain ⟨hHs, hHo, hHe⟩ := hH n
    refine ⟨(hPmem n).1.mul hHs, ?_⟩
    rw [hc'cast, hasOrder_succ_iff]
    refine ⟨(hPmem n).2.mul hHo, ?_⟩
    rw [err_mul (hPmem n).2 hHo, hHe]
    simp [w]
  have hc'pos : ∀ n, 0 < c' n := by
    intro n
    have : 0 ≤ ((Finset.univ.toList).map fun i =>
        ((l i).map fun p => lam n i p * p.2.2).sum).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
        exact List.sum_nonneg fun y hy => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
          exact mul_nonneg (hlam0 n i p hp) (hl i p hp).2.2.1.le
    simp only [c']
    linarith
  -- Limits.
  have hw0 : Tendsto w atTop (𝓝 0) := by
    have h0 : err m (c : ℂ) R = 0 := (hasOrder_succ_iff.1 hRo).2
    have := ((continuous_err (k := k) (N := N) m (c : ℂ)).tendsto R).comp hPlim
    rw [h0] at this
    simpa [w] using this.neg
  have hlamlim : ∀ i p, Tendsto (fun n => lam n i p) atTop (𝓝 0) := by
    intro i p
    have h1 : Tendsto (fun n => t i (w n) * p.1) atTop (𝓝 0) := by
      have := (((htc i).tendsto 0).comp hw0).mul_const p.1
      rwa [Function.comp_def, ht00 i, zero_mul] at this
    have h2 := ((Real.continuousAt_rpow_const 0 ex (Or.inr (by positivity))).tendsto).comp h1
    rwa [Real.zero_rpow hex] at h2
  have hGlim : ∀ i, Tendsto (fun n => G n i) atTop (𝓝 1) := by
    intro i
    have := tendsto_list_prod (l i) (f := fun p n => dil k N (lam n i p : ℂ) p.2.1)
      (a := fun _ => 1) fun p hp => by
        have h1 : Tendsto (fun n => ((lam n i p : ℝ) : ℂ)) atTop (𝓝 0) := by
          have := (Complex.continuous_ofReal.tendsto 0).comp (hlamlim i p)
          rwa [Complex.ofReal_zero] at this
        have h2 := (continuous_dil.tendsto ((0 : ℂ), p.2.1)).comp
          (h1.prodMk_nhds (tendsto_const_nhds (x := p.2.1)))
        rwa [Function.comp_def, dil_zero_of_isStair (hl i p hp).2.1] at h2
    simpa using this
  have hHlim : Tendsto H atTop (𝓝 1) := by
    have := tendsto_list_prod (Finset.univ.toList) (f := fun i n => G n i) (a := fun _ => 1)
      fun i _ => hGlim i
    simpa using this
  have hP'lim : Tendsto (fun n => P n * H n) atTop (𝓝 R) := by
    simpa using hPlim.mul hHlim
  have hc'lim : Tendsto c' atTop (𝓝 c) := by
    have := tendsto_list_sum (Finset.univ.toList)
      (f := fun i n => ((l i).map fun p => lam n i p * p.2.2).sum) (a := fun _ => 0) fun i _ => by
        have := tendsto_list_sum (l i) (f := fun p n => lam n i p * p.2.2) (a := fun _ => 0)
          fun p _ => by simpa using (hlamlim i p).mul_const p.2.2
        simpa using this
    have h2 := this.const_add c
    have h3 : (Finset.univ.toList.map fun (_ : ι) => (0 : ℝ)).sum = 0 := by simp
    rw [h3, add_zero] at h2
    exact h2
  have hratio : Tendsto (fun n => (((c / c' n : ℝ)) : ℂ)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := c)).div hc'lim hc.ne'
    rw [div_self hc.ne'] at this
    have := (Complex.continuous_ofReal.tendsto 1).comp this
    rwa [Complex.ofReal_one] at this
  have hfinal : Tendsto (fun n => dil k N (((c / c' n : ℝ)) : ℂ) (P n * H n)) atTop (𝓝 R) := by
    have := (continuous_dil.tendsto ((1 : ℂ), R)).comp (hratio.prodMk_nhds hP'lim)
    rwa [Function.comp_def, dil_one] at this
  refine mem_closure_of_tendsto hfinal (Eventually.of_forall fun n => ⟨?_, ?_⟩)
  · exact (hP' n).1.dil (div_pos hc (hc'pos n)).le
  · have := (hP' n).2.dil (((c / c' n : ℝ)) : ℂ)
    have heq : (((c / c' n : ℝ)) : ℂ) * ((c' n : ℝ) : ℂ) = (c : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (hc'pos n).ne']
    rwa [heq] at this

/-- A(m) for every `m ≥ 1`. -/
theorem claimA (hk : k ≠ 0) (hN : 1 ≤ N) (ε : ℝ) : ∀ m, 1 ≤ m → ClaimA k N ε m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · exact claimA_one ε
    · exact claimA_succ hk hN hm' (ih hm')

end PositiveSplitting
