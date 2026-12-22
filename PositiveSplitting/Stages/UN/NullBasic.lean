/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Part1.Induction

@[expose] public section

/-!
# Blocks in the `Z_j`, relaxed words, inverses

In `TA k N`, with `Z_j = X_j - Y/k` (`zl`), Section 8 of the paper, Lemma 8.7:

* `zblock k N l = ∏_j exp(l_j Z_j)` (a block), `zstair k N L` a product of blocks,
  `zrelax k N L = ∏_{v ∈ L} exp(∑_j v_j Z_j)` a relaxed word; `IsBP` (block products with positive
  coefficients, possibly empty), `IsBPne` (nonempty), `IsRW` (nonempty relaxed words).
* `zstair_eq_zrelax`: a block product is a relaxed word; `zrelax_mul_zrelax_neg`: the inverse of a
  relaxed word is a relaxed word.
* `zstair_sub_one_sub`, `zrelax_sub_one_sub`: the degree one part is `zlinL`.
* `tendsto_ztrotter`: the product formula for the `Z_j`, transported from `tendsto_trotter` by the
  graded endomorphism `X_j ↦ Z_j`.
-/

namespace PositiveSplitting.UN

open Finset Filter Topology

variable {k N : ℕ}

/-! ### Definitions -/

/-- `∑_j v_j Z_j` for real `v`. -/
noncomputable def zlin (k N : ℕ) (v : Fin k → ℝ) : TA k N := ∑ j, (v j : ℂ) • zl k N j

/-- The block `∏_j exp(l_j Z_j)`. -/
noncomputable def zblock (k N : ℕ) (l : Fin k → ℝ) : TA k N :=
  (List.ofFn fun j => texp k N ((l j : ℂ) • zl k N j)).prod

/-- The block product `∏_{b ∈ L} β(b)`. -/
noncomputable def zstair (k N : ℕ) (L : List (Fin k → ℝ)) : TA k N :=
  (L.map (zblock k N)).prod

/-- The relaxed word `∏_{v ∈ L} exp(∑_j v_j Z_j)`. -/
noncomputable def zrelax (k N : ℕ) (L : List (Fin k → ℝ)) : TA k N :=
  (L.map fun v => texp k N (zlin k N v)).prod

/-- The degree one part `∑_{v ∈ L} ∑_j v_j Z_j`. -/
noncomputable def zlinL (k N : ℕ) (L : List (Fin k → ℝ)) : TA k N := (L.map (zlin k N)).sum

/-- All coefficients positive. -/
def PosL (L : List (Fin k → ℝ)) : Prop := ∀ b ∈ L, ∀ j, 0 < b j

/-- A block product with positive coefficients, possibly empty. -/
def IsBP (k N : ℕ) (P : TA k N) : Prop := ∃ L, PosL L ∧ P = zstair k N L

/-- A nonempty block product with positive coefficients. -/
def IsBPne (k N : ℕ) (P : TA k N) : Prop := ∃ L, L ≠ [] ∧ PosL L ∧ P = zstair k N L

/-- A nonempty relaxed word. -/
def IsRW (k N : ℕ) (R : TA k N) : Prop := ∃ L, L ≠ [] ∧ R = zrelax k N L

/-! ### The real combinations of the `Z_j` -/

theorem zl_mem_tfil (j : Fin k) : zl k N j ∈ tfil k N 1 :=
  mem_tfil_one_of_mem_tgr_one (zl_mem_tgr j)

theorem zlin_mem_tgr (v : Fin k → ℝ) : zlin k N v ∈ tgr k N 1 :=
  sum_mem fun j _ => Submodule.smul_mem _ _ (zl_mem_tgr j)

theorem zlin_mem_tfil (v : Fin k → ℝ) : zlin k N v ∈ tfil k N 1 :=
  mem_tfil_one_of_mem_tgr_one (zlin_mem_tgr v)

theorem sum_zl (hk : k ≠ 0) : ∑ j, zl k N j = 0 := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  simp only [zl]
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, mul_inv_cancel₀ hk', one_smul]
  exact sub_self _

theorem zlin_add_const (hk : k ≠ 0) (v : Fin k → ℝ) (M : ℝ) :
    zlin k N (fun j => v j + M) = zlin k N v := by
  simp only [zlin, Complex.ofReal_add, add_smul, sum_add_distrib, ← smul_sum, sum_zl hk,
    smul_zero, add_zero]

theorem zlin_neg (v : Fin k → ℝ) : zlin k N (-v) = -zlin k N v := by
  simp only [zlin, Pi.neg_apply, Complex.ofReal_neg, neg_smul, sum_neg_distrib]

theorem zlin_smul (t : ℝ) (v : Fin k → ℝ) :
    zlin k N (fun j => t * v j) = (t : ℂ) • zlin k N v := by
  simp only [zlin, Complex.ofReal_mul, smul_sum, smul_smul]

theorem zlin_zero : zlin k N 0 = 0 := by
  simp [zlin]

theorem zlin_single (j : Fin k) (a : ℝ) : zlin k N (Pi.single j a) = (a : ℂ) • zl k N j := by
  rw [zlin, sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-! ### Products -/

theorem zstair_nil : zstair k N [] = 1 := by simp [zstair]

theorem zrelax_nil : zrelax k N [] = 1 := by simp [zrelax]

theorem zstair_append (L L' : List (Fin k → ℝ)) :
    zstair k N (L ++ L') = zstair k N L * zstair k N L' := by
  simp [zstair, List.map_append, List.prod_append]

theorem zrelax_append (L L' : List (Fin k → ℝ)) :
    zrelax k N (L ++ L') = zrelax k N L * zrelax k N L' := by
  simp [zrelax, List.map_append, List.prod_append]

theorem zstair_flatMap (L : List (Fin k → ℝ)) (f : (Fin k → ℝ) → List (Fin k → ℝ)) :
    zstair k N (L.flatMap f) = (L.map fun b => zstair k N (f b)).prod := by
  induction L with
  | nil => simp [zstair]
  | cons b L ih => rw [List.flatMap_cons, zstair_append, ih, List.map_cons, List.prod_cons]

theorem zrelax_flatMap (L : List (Fin k → ℝ)) (f : (Fin k → ℝ) → List (Fin k → ℝ)) :
    zrelax k N (L.flatMap f) = (L.map fun b => zrelax k N (f b)).prod := by
  induction L with
  | nil => simp [zrelax]
  | cons b L ih => rw [List.flatMap_cons, zrelax_append, ih, List.map_cons, List.prod_cons]

theorem zlinL_flatMap (L : List (Fin k → ℝ)) (f : (Fin k → ℝ) → List (Fin k → ℝ)) :
    zlinL k N (L.flatMap f) = (L.map fun b => zlinL k N (f b)).sum := by
  induction L with
  | nil => simp [zlinL]
  | cons b L ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    simp [zlinL, List.map_append, List.sum_append]

theorem zstair_replicate (n : ℕ) (b : Fin k → ℝ) :
    zstair k N (List.replicate n b) = zblock k N b ^ n := by
  simp [zstair, List.map_replicate, List.prod_replicate]

/-- The list of single-letter factors of a block product. -/
noncomputable def flatV (L : List (Fin k → ℝ)) : List (Fin k → ℝ) :=
  L.flatMap fun b => List.ofFn fun j => Pi.single j (b j)

theorem zblock_eq_zrelax (b : Fin k → ℝ) :
    zblock k N b = zrelax k N (List.ofFn fun j => Pi.single j (b j)) := by
  rw [zblock, zrelax, List.map_ofFn]
  congr 1
  refine List.ofFn_inj.2 (funext fun j => ?_)
  simp only [Function.comp_apply, zlin_single]

theorem zstair_eq_zrelax (L : List (Fin k → ℝ)) : zstair k N L = zrelax k N (flatV L) := by
  rw [flatV, zrelax_flatMap, zstair]
  congr 1
  exact List.map_congr_left fun b _ => zblock_eq_zrelax b

theorem zlinL_ofFn_single (b : Fin k → ℝ) :
    zlinL k N (List.ofFn fun j => Pi.single j (b j)) = zlin k N b := by
  rw [zlinL, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, zlin_single]
  rfl

theorem zlinL_flatV (L : List (Fin k → ℝ)) : zlinL k N (flatV L) = zlinL k N L := by
  rw [flatV, zlinL_flatMap]
  simp only [zlinL_ofFn_single]
  rfl

/-! ### Inverses -/

theorem prod_texp_mul_prod_texp_neg (l : List (TA k N)) (hl : ∀ x ∈ l, x ∈ tfil k N 1) :
    (l.map (texp k N)).prod * (l.reverse.map fun x => texp k N (-x)).prod = 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := hl x (by simp)
    have ih' := ih fun y hy => hl y (by simp [hy])
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_nil, List.prod_nil, mul_one]
    calc texp k N x * (l.map (texp k N)).prod *
          ((l.reverse.map fun x => texp k N (-x)).prod * texp k N (-x))
        = texp k N x * ((l.map (texp k N)).prod *
            (l.reverse.map fun x => texp k N (-x)).prod) * texp k N (-x) := by
          simp only [mul_assoc]
      _ = 1 := by rw [ih', mul_one, texp_mul_texp_neg hx]

theorem zrelax_mul_zrelax_neg (L : List (Fin k → ℝ)) :
    zrelax k N L * zrelax k N (L.reverse.map fun v => -v) = 1 := by
  have h := prod_texp_mul_prod_texp_neg (L.map (zlin k N)) (by
    intro x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.1 hx
    exact zlin_mem_tfil v)
  rw [List.map_map, ← List.map_reverse, List.map_map] at h
  simpa [zrelax, Function.comp_def, zlin_neg] using h

/-! ### Degree one parts -/

theorem zrelax_sub_one_sub (L : List (Fin k → ℝ)) :
    zrelax k N L - 1 - zlinL k N L ∈ tfil k N 2 := by
  have h := prod_texp_sub_one_sub_sum_mem (L.map (zlin k N)) (by
    intro x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.1 hx
    exact zlin_mem_tfil v)
  rw [List.map_map] at h
  exact h

theorem zstair_sub_one_sub (L : List (Fin k → ℝ)) :
    zstair k N L - 1 - zlinL k N L ∈ tfil k N 2 := by
  rw [zstair_eq_zrelax, ← zlinL_flatV]
  exact zrelax_sub_one_sub _

/-! ### Dilations -/

theorem dil_zl (t : ℂ) (j : Fin k) : dil k N t (zl k N j) = t • zl k N j := by
  rw [dil_of_mem_tgr t (zl_mem_tgr j), pow_one]

theorem dil_zblock (t : ℝ) (b : Fin k → ℝ) :
    dil k N (t : ℂ) (zblock k N b) = zblock k N (fun j => t * b j) := by
  rw [zblock, map_list_prod, List.map_ofFn, zblock]
  congr 1
  refine List.ofFn_inj.2 (funext fun j => ?_)
  rw [Function.comp_apply, map_texp, map_smul, dil_zl, smul_smul, Complex.ofReal_mul, mul_comm]

theorem dil_zstair (t : ℝ) (L : List (Fin k → ℝ)) :
    dil k N (t : ℂ) (zstair k N L) = zstair k N (L.map fun b j => t * b j) := by
  simp [zstair, map_list_prod, List.map_map, Function.comp_def, dil_zblock]

theorem zblock_zero : zblock k N (fun _ => 0) = 1 := by
  simp [zblock, texp_zero]

theorem dil_zero_zstair (L : List (Fin k → ℝ)) : dil k N 0 (zstair k N L) = 1 := by
  have h := dil_zstair (k := k) (N := N) 0 L
  rw [Complex.ofReal_zero] at h
  rw [h]
  simp only [zero_mul, zstair, List.map_map, Function.comp_def, zblock_zero]
  simp

/-! ### Block products -/

theorem PosL.append {L L' : List (Fin k → ℝ)} (h : PosL L) (h' : PosL L') : PosL (L ++ L') := by
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact h b hb
  · exact h' b hb

theorem IsBP.mul {P Q : TA k N} (hP : IsBP k N P) (hQ : IsBP k N Q) : IsBP k N (P * Q) := by
  obtain ⟨L, hL, rfl⟩ := hP
  obtain ⟨L', hL', rfl⟩ := hQ
  exact ⟨L ++ L', hL.append hL', (zstair_append L L').symm⟩

theorem isBP_one : IsBP k N 1 := ⟨[], fun b hb => by simp at hb, zstair_nil.symm⟩

theorem isBP_list_prod (l : List (TA k N)) (h : ∀ P ∈ l, IsBP k N P) : IsBP k N l.prod := by
  induction l with
  | nil => simpa using isBP_one
  | cons P l ih =>
    rw [List.prod_cons]
    exact (h P (by simp)).mul (ih fun Q hQ => h Q (by simp [hQ]))

theorem IsBP.dil {P : TA k N} (hP : IsBP k N P) {t : ℝ} (ht : 0 ≤ t) :
    IsBP k N (dil k N (t : ℂ) P) := by
  obtain ⟨L, hL, rfl⟩ := hP
  rcases ht.lt_or_eq with ht | rfl
  · refine ⟨_, ?_, dil_zstair _ L⟩
    intro b hb j
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    exact mul_pos ht (hL b' hb' j)
  · rw [Complex.ofReal_zero, dil_zero_zstair]
    exact isBP_one

theorem IsBPne.isBP {P : TA k N} (hP : IsBPne k N P) : IsBP k N P := by
  obtain ⟨L, _, hL, rfl⟩ := hP
  exact ⟨L, hL, rfl⟩

theorem IsBPne.mul {P Q : TA k N} (hP : IsBPne k N P) (hQ : IsBP k N Q) : IsBPne k N (P * Q) := by
  obtain ⟨L, hne, hL, rfl⟩ := hP
  obtain ⟨L', hL', rfl⟩ := hQ
  exact ⟨L ++ L', by simp [hne], hL.append hL', (zstair_append L L').symm⟩

theorem dil_zero_of_isBP {Q : TA k N} (hQ : IsBP k N Q) : dil k N 0 Q = 1 := by
  obtain ⟨L, _, rfl⟩ := hQ
  exact dil_zero_zstair L

/-! ### The product formula for the `Z_j` -/

/-- The graded endomorphism `X_j ↦ Z_j`. -/
noncomputable def zsub (k N : ℕ) : TA k N →ₐ[ℂ] TA k N := tsubst (zl k N) zl_mem_tgr

theorem zsub_xl (j : Fin k) : zsub k N (xl k N j) = zl k N j := tsubst_xl _ _ j

theorem zsub_tblock (b : Fin k → ℝ) :
    zsub k N (tblock k N (fun j => (b j : ℂ))) = zblock k N b := by
  rw [tblock, map_list_prod, List.map_ofFn, zblock]
  congr 1
  refine List.ofFn_inj.2 (funext fun j => ?_)
  rw [Function.comp_apply, map_texp, map_smul, zsub_xl]

theorem zsub_lin (b : Fin k → ℝ) :
    zsub k N (∑ j, (b j : ℂ) • xl k N j) = zlin k N b := by
  simp only [map_sum, map_smul, zsub_xl, zlin]

theorem continuous_zsub : Continuous (zsub k N) :=
  (zsub k N).toLinearMap.continuous_of_finiteDimensional

/-- The product formula: `(∏_j exp((b_j / n) Z_j)) ^ n → exp(∑_j b_j Z_j)`. -/
theorem tendsto_ztrotter (b : Fin k → ℝ) :
    Tendsto (fun n : ℕ => zblock k N (fun j => (n : ℝ)⁻¹ * b j) ^ n) atTop
      (𝓝 (texp k N (zlin k N b))) := by
  have h := (continuous_zsub.tendsto _).comp (tendsto_trotter (k := k) (N := N)
    (fun j => (b j : ℂ)))
  rw [map_texp, zsub_lin] at h
  refine h.congr fun n => ?_
  rw [Function.comp_apply, map_pow, ← zsub_tblock]
  congr 3
  funext j
  push_cast
  rfl

end PositiveSplitting.UN
