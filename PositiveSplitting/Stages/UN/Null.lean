/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.NullNorm

@[expose] public section

/-!
# Null cells for every `k ≥ 2`

Section 8 of the paper, Lemma 8.7: for every `N` there is a nonempty product of blocks
`∏_b ∏_j exp(l_{b,j} Z_j)`, all `l_{b,j} > 0`, equal to `1` in `TA k N`, and one dilation makes its
column sums `1` (a null cell). "Null at level `m`" is `HasOrder m 0`.

* `claimB_one`: Claim B(1), every relaxed word null at level `1` is a limit of block products null
  at level `1` (the product formula `tendsto_ztrotter`).
* `neg_mem_closure_errConeB`: Step 1 by inverses, `-C ⊆ closure C` for the cone `C` of errors of
  block products null at level `m`.
* `claimB_succ`: Step 2, the correction by dilated block products, a copy of `claimA_succ` at time
  `0` without the final dilation.
* `exists_null_zstair`, `exists_nullCell`.
-/

namespace PositiveSplitting.UN

open Finset Filter Topology

variable {k N : ℕ}

/-- Claim B(m): a relaxed word null at level `m` is a limit of nonempty block products null at
level `m`. -/
def ClaimB (k N m : ℕ) : Prop :=
  ∀ R : TA k N, IsRW k N R → HasOrder m 0 R →
    R ∈ closure {P | IsBPne k N P ∧ HasOrder m 0 P}

theorem hasOrder_list_prod0 {α : Type*} {m : ℕ} (l : List α) (F : α → TA k N)
    (h : ∀ a ∈ l, HasOrder m 0 (F a)) :
    HasOrder m 0 (l.map F).prod ∧ err m 0 (l.map F).prod = (l.map fun a => err m 0 (F a)).sum := by
  have := hasOrder_list_prod l F (fun _ => 0) h
  simpa using this

/-! ### B(1) -/

theorem zlinL_replicate {n : ℕ} (hn : n ≠ 0) (b : Fin k → ℝ) :
    zlinL k N (List.replicate n (fun j => (n : ℝ)⁻¹ * b j)) = zlin k N b := by
  rw [zlinL, List.map_replicate, List.sum_replicate, zlin_smul, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]

theorem claimB_one (hk : k ≠ 0) : ClaimB k N 1 := by
  rintro R ⟨L, hL, rfl⟩ hR
  let c : (Fin k → ℝ) → Fin k → ℝ := fun v j => v j + (1 + ∑ i, |v i|)
  have hcpos : ∀ v j, 0 < c v j := by
    intro v j
    have h1 : |v j| ≤ ∑ i, |v i| :=
      Finset.single_le_sum (f := fun i => |v i|) (fun i _ => abs_nonneg _) (mem_univ j)
    have h2 := neg_abs_le (v j)
    simp only [c]
    linarith
  have hczl : ∀ v, zlin k N (c v) = zlin k N v := fun v => zlin_add_const hk v _
  let f : ℕ → List (Fin k → ℝ) := fun n =>
    L.flatMap fun v => List.replicate n (fun j => (n : ℝ)⁻¹ * c v j)
  have hlim : Tendsto (fun n => zstair k N (f n)) atTop (𝓝 (zrelax k N L)) := by
    simp only [f, zstair_flatMap, zstair_replicate, zrelax]
    exact tendsto_list_prod L fun v _ => by rw [← hczl v]; exact tendsto_ztrotter (c v)
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  refine ⟨⟨f n, ?_, ?_, rfl⟩, ?_⟩
  · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil L hL
    intro h
    have hmem : (fun j => (n : ℝ)⁻¹ * c v j) ∈ f n :=
      List.mem_flatMap.2 ⟨v, hv, List.mem_replicate.2 ⟨hn0, rfl⟩⟩
    rw [h] at hmem
    simp at hmem
  · intro b hb j
    obtain ⟨v, _, hb⟩ := List.mem_flatMap.1 hb
    rw [List.eq_of_mem_replicate hb]
    exact mul_pos (by positivity) (hcpos v j)
  · have hlin : zlinL k N (f n) = zlinL k N L := by
      simp only [f, zlinL_flatMap, zlinL_replicate hn0, hczl]
      rfl
    rw [hasOrder_one_iff (zstair_sub_one_sub (f n)), hlin,
      ← hasOrder_one_iff (zrelax_sub_one_sub L)]
    exact hR

/-! ### The cone of errors -/

/-- Admissible data: a weight `≥ 0` and a block product null at level `m`. -/
def AdmB (k N m : ℕ) (p : ℝ × TA k N) : Prop := 0 ≤ p.1 ∧ IsBP k N p.2 ∧ HasOrder m 0 p.2

/-- The combination `∑ weight • error`. -/
noncomputable def comboB (m : ℕ) (l : List (ℝ × TA k N)) : TA k N :=
  (l.map fun p => p.1 • err m 0 p.2).sum

/-- The cone `C` of nonnegative combinations of errors of block products null at level `m`. -/
def errConeB (k N m : ℕ) : Set (TA k N) :=
  {x | ∃ l, (∀ p ∈ l, AdmB k N m p) ∧ x = comboB m l}

theorem errConeB_cone (m : ℕ) : IsCvxCone (errConeB k N m) where
  zero_mem := ⟨[], by simp, by simp [comboB]⟩
  add_mem := by
    rintro _ ⟨l, hl, rfl⟩ _ ⟨l', hl', rfl⟩
    refine ⟨l ++ l', fun p hp => ?_, by simp [comboB, List.map_append, List.sum_append]⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact hl p hp
    · exact hl' p hp
  smul_mem := by
    rintro t ht _ ⟨l, hl, rfl⟩
    refine ⟨l.map fun p => (t * p.1, p.2), fun p hp => ?_, ?_⟩
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      obtain ⟨h1, h2⟩ := hl p' hp'
      exact ⟨mul_nonneg ht h1, h2⟩
    · simp only [comboB, List.smul_sum, List.map_map, Function.comp_def, mul_smul]

theorem err_mem_errConeB {m : ℕ} {P : TA k N} (hP : IsBP k N P) (hPo : HasOrder m 0 P) :
    err m 0 P ∈ errConeB k N m :=
  ⟨[(1, P)], by simpa [AdmB] using ⟨hP, hPo⟩, by simp [comboB]⟩

/-! ### Step 1, by inverses -/

theorem hasOrder_inv {m : ℕ} {B R : TA k N} (hB : HasOrder m 0 B) (hBR : B * R = 1) :
    HasOrder m 0 R ∧ err m 0 R = -err m 0 B := by
  have hB' : B - 1 ∈ tfil k N (m + 1) := by simpa [HasOrder, texp_zero] using hB
  have hR : HasOrder m 0 R := by
    have h : R - 1 = -((B - 1) * R) := by rw [sub_mul, hBR, one_mul]; abel
    have hm := mul_mem_tfil hB' (mem_tfil_zero R)
    rw [add_zero] at hm
    simp only [HasOrder, zero_smul, texp_zero]
    rw [h]
    exact neg_mem hm
  refine ⟨hR, ?_⟩
  have h := err_mul hB hR
  rw [hBR, add_zero, err_zero_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem neg_err_mem_closureB {m : ℕ} (hB : ClaimB k N m) {P : TA k N} (hP : IsBP k N P)
    (hPo : HasOrder m 0 P) : -err m 0 P ∈ closure (errConeB k N m) := by
  obtain ⟨L, _, rfl⟩ := hP
  rw [zstair_eq_zrelax] at hPo ⊢
  by_cases hF : flatV L = []
  · rw [hF, zrelax_nil, err_zero_one, neg_zero]
    exact subset_closure (errConeB_cone m).zero_mem
  · obtain ⟨hRo, hRe⟩ := hasOrder_inv hPo (zrelax_mul_zrelax_neg (k := k) (N := N) (flatV L))
    rw [← hRe]
    have hRW : IsRW k N (zrelax k N ((flatV L).reverse.map fun v => -v)) :=
      ⟨_, by simpa using hF, rfl⟩
    exact map_mem_closure (continuous_err m 0) (hB _ hRW hRo) fun Q hQ =>
      err_mem_errConeB hQ.1.isBP hQ.2

/-- Step 1: `-C ⊆ closure C`. -/
theorem neg_mem_closure_errConeB {m : ℕ} (hB : ClaimB k N m) :
    ∀ g ∈ errConeB k N m, -g ∈ closure (errConeB k N m) := by
  rintro _ ⟨l, hl, rfl⟩
  have hcl := (errConeB_cone (k := k) (N := N) m).closure'
  induction l with
  | nil => simpa [comboB] using hcl.zero_mem
  | cons p l ih =>
    have hp := hl p (by simp)
    have ih' := ih fun q hq => hl q (by simp [hq])
    simp only [comboB, List.map_cons, List.sum_cons, neg_add] at ih' ⊢
    refine hcl.add_mem _ ?_ _ ih'
    obtain ⟨hp1, hp2, hp3⟩ := hp
    rw [← smul_neg]
    exact hcl.smul_mem _ hp1 _ (neg_err_mem_closureB hB hp2 hp3)

/-! ### Step 2 -/

theorem admB_dil {m : ℕ} {p : ℝ × TA k N} (hp : AdmB k N m p) {s : ℝ} (hs : 0 ≤ s) :
    IsBP k N (dil k N (s : ℂ) p.2) ∧ HasOrder m 0 (dil k N (s : ℂ) p.2) ∧
      err m 0 (dil k N (s : ℂ) p.2) = (s ^ (m + 1)) • err m 0 p.2 := by
  obtain ⟨_, hQ, hQo⟩ := hp
  have h1 := hQo.dil (s : ℂ)
  have h2 := err_dil m 0 (s : ℂ) p.2
  rw [mul_zero] at h1 h2
  refine ⟨hQ.dil hs, h1, ?_⟩
  rw [h2, ← Complex.ofReal_pow, Complex.coe_smul]

/-- Step 2: B(m) implies B(m+1). -/
theorem claimB_succ {m : ℕ} (hB : ClaimB k N m) : ClaimB k N (m + 1) := by
  classical
  intro R hR hRo
  obtain ⟨ι, hι, g, t, hgC, htc, ht0, ht00, hdec⟩ :=
    cone_decomp (errConeB_cone (k := k) (N := N) m) (neg_mem_closure_errConeB hB)
  choose l hl hgl using hgC
  obtain ⟨P, hPmem, hPlim⟩ :=
    mem_closure_iff_seq_limit.1 (hB R hR (hRo.mono (Nat.le_succ m)))
  -- Notation.
  let w : ℕ → TA k N := fun n => -err m 0 (P n)
  let ex : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
  let lam : ℕ → ι → ℝ × TA k N → ℝ := fun n i p => (t i (w n) * p.1) ^ ex
  let G : ℕ → ι → TA k N := fun n i => ((l i).map fun p => dil k N (lam n i p : ℂ) p.2).prod
  let H : ℕ → TA k N := fun n => ((Finset.univ.toList).map (G n)).prod
  have hex : ex ≠ 0 := by positivity
  have hlam0 : ∀ n i, ∀ p ∈ l i, 0 ≤ lam n i p := fun n i p hp =>
    Real.rpow_nonneg (mul_nonneg (ht0 i _) (hl i p hp).1) _
  have hlampow : ∀ n i, ∀ p ∈ l i, lam n i p ^ (m + 1) = t i (w n) * p.1 := fun n i p hp =>
    Real.rpow_inv_natCast_pow (mul_nonneg (ht0 i _) (hl i p hp).1) (Nat.succ_ne_zero m)
  -- Each `G n i` is a block product null at level `m` with error `t_i (w n) • g i`.
  have hG : ∀ n i, IsBP k N (G n i) ∧ HasOrder m 0 (G n i) ∧
      err m 0 (G n i) = t i (w n) • g i := by
    intro n i
    obtain ⟨h1, h2⟩ := hasOrder_list_prod0 (l i) (fun p => dil k N (lam n i p : ℂ) p.2)
      (fun p hp => (admB_dil (hl i p hp) (hlam0 n i p hp)).2.1)
    refine ⟨isBP_list_prod _ fun Q hQ => ?_, h1, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hQ
      exact (admB_dil (hl i p hp) (hlam0 n i p hp)).1
    · rw [h2, hgl i, comboB, List.smul_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      simp only [Function.comp_apply]
      rw [(admB_dil (hl i p hp) (hlam0 n i p hp)).2.2, hlampow n i p hp, mul_smul]
  -- `w n` is in the span of the cone.
  have hwspan : ∀ n, w n ∈ Submodule.span ℝ (errConeB k N m) := fun n =>
    Submodule.neg_mem _ (Submodule.subset_span (err_mem_errConeB (hPmem n).1.isBP (hPmem n).2))
  -- `H n` is a block product null at level `m` with error `w n`.
  have hH : ∀ n, IsBP k N (H n) ∧ HasOrder m 0 (H n) ∧ err m 0 (H n) = w n := by
    intro n
    obtain ⟨h1, h2⟩ := hasOrder_list_prod0 (Finset.univ.toList) (G n)
      (fun i _ => (hG n i).2.1)
    refine ⟨isBP_list_prod _ fun Q hQ => ?_, h1, ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hQ
      exact (hG n i).1
    · rw [h2]
      have : ((Finset.univ.toList).map fun i => err m 0 (G n i)) =
          (Finset.univ.toList).map fun i => t i (w n) • g i :=
        List.map_congr_left fun i _ => (hG n i).2.2
      rw [this, Finset.sum_map_toList, ← hdec (w n) (hwspan n)]
  -- The corrected block products `P n * H n` are null at level `m + 1`.
  have hP' : ∀ n, IsBPne k N (P n * H n) ∧ HasOrder (m + 1) 0 (P n * H n) := by
    intro n
    obtain ⟨hHs, hHo, hHe⟩ := hH n
    refine ⟨(hPmem n).1.mul hHs, ?_⟩
    have h1 := (hPmem n).2.mul hHo
    have h2 := err_mul (hPmem n).2 hHo
    rw [add_zero] at h1 h2
    rw [hasOrder_succ_iff]
    refine ⟨h1, ?_⟩
    rw [h2, hHe]
    simp [w]
  -- Limits.
  have hw0 : Tendsto w atTop (𝓝 0) := by
    have h0 : err m 0 R = 0 := (hasOrder_succ_iff.1 hRo).2
    have := ((continuous_err (k := k) (N := N) m 0).tendsto R).comp hPlim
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
    have := tendsto_list_prod (l i) (f := fun p n => dil k N (lam n i p : ℂ) p.2)
      (a := fun _ => 1) fun p hp => by
        have h1 : Tendsto (fun n => ((lam n i p : ℝ) : ℂ)) atTop (𝓝 0) := by
          have := (Complex.continuous_ofReal.tendsto 0).comp (hlamlim i p)
          rwa [Complex.ofReal_zero] at this
        have h2 := (continuous_dil.tendsto ((0 : ℂ), p.2)).comp
          (h1.prodMk_nhds (tendsto_const_nhds (x := p.2)))
        rwa [Function.comp_def, dil_zero_of_isBP (hl i p hp).2.1] at h2
    simpa using this
  have hHlim : Tendsto H atTop (𝓝 1) := by
    have := tendsto_list_prod (Finset.univ.toList) (f := fun i n => G n i) (a := fun _ => 1)
      fun i _ => hGlim i
    simpa using this
  have hP'lim : Tendsto (fun n => P n * H n) atTop (𝓝 R) := by
    simpa using hPlim.mul hHlim
  exact mem_closure_of_tendsto hP'lim (Eventually.of_forall hP')

/-- B(m) for every `m ≥ 1`. -/
theorem claimB (hk : k ≠ 0) : ∀ m, 1 ≤ m → ClaimB k N m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · exact claimB_one hk
    · exact claimB_succ (ih hm')

/-- Lemma 8.7: a nonempty block product with positive coefficients equal to `1`. -/
theorem exists_null_zstair (hk : k ≠ 0) (N : ℕ) :
    ∃ L : List (Fin k → ℝ), L ≠ [] ∧ PosL L ∧ zstair k N L = 1 := by
  have h1 : IsRW k N (1 : TA k N) := ⟨[0], by simp, by simp [zrelax, zlin_zero, texp_zero]⟩
  have h := claimB (k := k) (N := N) hk (N + 1) (by omega) 1 h1 (hasOrder_zero_one _)
  obtain ⟨P, ⟨L, hL, hpos, rfl⟩, hPo⟩ := closure_nonempty_iff.1 ⟨_, h⟩
  refine ⟨L, hL, hpos, ?_⟩
  have hmem : zstair k N L - 1 ∈ tfil k N (N + 1 + 1) := by
    simpa [HasOrder, texp_zero] using hPo
  exact sub_eq_zero.1 (eq_zero_of_mem_tfil (by omega) hmem)

theorem texp_of_N_zero (x : TA k 0) : texp k 0 x = 1 := by
  simp [texp]

/-- Null cells: positive `l_{b,j}` with column sums `1` and `∏_b ∏_j exp(l_{b,j} Z_j) = 1` in
`TA k N`. -/
theorem exists_nullCell (k N : ℕ) (hk : 2 ≤ k) :
    ∃ (m : ℕ) (l : Fin m → Fin k → ℝ), (∀ b j, 0 < l b j) ∧ (∀ j, ∑ b, l b j = 1) ∧
      (List.ofFn fun b => (List.ofFn fun j => texp k N ((l b j : ℂ) • zl k N j)).prod).prod = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨1, fun _ _ => 1, fun _ _ => one_pos, fun j => by simp, ?_⟩
    simp [texp_of_N_zero]
  · obtain ⟨L, hL, hpos, h1⟩ := exists_null_zstair (k := k) (by omega) N
    exact exists_nullCell_of_zstair hk hN L hL hpos h1

end PositiveSplitting.UN
