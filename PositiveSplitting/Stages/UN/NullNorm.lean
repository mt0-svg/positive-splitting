/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.NullBasic

@[expose] public section

/-!
# Column sums of block lists and the null cell

For a list `L` of real vectors `b : Fin k → ℝ`, `colSum L j` is the sum of the `j`-th coordinates
of the entries of `L`. Then `zlinL L = ∑_j colSum L j • Z_j` (`zlinL_eq_sum_colSum`).

* `zlinL_eq_zero_of_zstair_eq_one`: a staircase of value `1` has zero degree one part.
* `colSum_eq_of_zlinL_eq_zero`: a vanishing degree one part forces equal column sums, since the
  coefficient of the letter `X_i` in `∑_j c_j Z_j` is `c_i - (∑_j c_j) / k`.
* `exists_nullCell_of_zstair`: a positive staircase of value `1` rescales, by the common column
  sum, to a product of blocks with positive coefficients whose columns sum to `1`.
-/

namespace PositiveSplitting.UN

open Finset

variable {k N : ℕ}

/-- The column sums of a block list. -/
noncomputable def colSum (L : List (Fin k → ℝ)) (j : Fin k) : ℝ := (L.map fun b => b j).sum

theorem norm_colSum_nil (j : Fin k) : colSum ([] : List (Fin k → ℝ)) j = 0 := by
  simp [colSum]

theorem norm_colSum_cons (b : Fin k → ℝ) (L : List (Fin k → ℝ)) (j : Fin k) :
    colSum (b :: L) j = b j + colSum L j := by
  simp [colSum]

theorem zlinL_eq_sum_colSum (L : List (Fin k → ℝ)) :
    zlinL k N L = ∑ j, (colSum L j : ℂ) • zl k N j := by
  induction L with
  | nil => simp [zlinL, norm_colSum_nil]
  | cons b L ih =>
    have h1 : zlinL k N (b :: L) = zlin k N b + zlinL k N L := by
      simp [zlinL]
    rw [h1, ih, zlin]
    simp only [norm_colSum_cons, Complex.ofReal_add, add_smul, sum_add_distrib]

theorem norm_zlinL_mem_tgr (L : List (Fin k → ℝ)) : zlinL k N L ∈ tgr k N 1 := by
  rw [zlinL_eq_sum_colSum]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (zl_mem_tgr j)

theorem zlinL_eq_zero_of_zstair_eq_one (_hN : 1 ≤ N) (L : List (Fin k → ℝ))
    (h : zstair k N L = 1) : zlinL k N L = 0 := by
  have h1 := zstair_sub_one_sub (N := N) L
  rw [h, sub_self, zero_sub] at h1
  have h2 : zlinL k N L ∈ tfil k N 2 := by
    have := Submodule.neg_mem _ h1
    rwa [neg_neg] at this
  have h4 : proj k N 1 (zlinL k N L) = zlinL k N L := by
    rw [proj_of_mem_tgr (norm_zlinL_mem_tgr L)]
    simp
  have h5 : proj k N 1 (zlinL k N L) = 0 := proj_eq_zero_of_mem_tfil h2 (by norm_num)
  rw [h5] at h4
  exact h4.symm

/-- The coefficient of the word `[j]` in `Z_j`'s expansion is `δ_{ij} - 1/k`. -/
theorem norm_repr_zl (hN : 1 ≤ N) (j i : Fin k) :
    (qb k N).repr (zl k N j) ⟨[i], by simpa using hN⟩ =
      (if j = i then 1 else 0) - (k : ℂ)⁻¹ := by
  have h1 : (qb k N).repr (xl k N j) ⟨[i], by simpa using hN⟩ =
      if j = i then 1 else 0 := by
    rw [xl_eq_qb hN j, Module.Basis.repr_self, Finsupp.single_apply]
    simp
  rw [zl, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, h1, repr_ysum hN i,
    smul_eq_mul, mul_one]

theorem norm_repr_zl_sum (hN : 1 ≤ N) (c : Fin k → ℂ) (i : Fin k) :
    (qb k N).repr (∑ j, c j • zl k N j) ⟨[i], by simpa using hN⟩ =
      c i - (k : ℂ)⁻¹ * ∑ j, c j := by
  rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_repr_zl hN]
  have h3 : ∑ j, c j * (k : ℂ)⁻¹ = (k : ℂ)⁻¹ * ∑ j, c j := by
    rw [← Finset.sum_mul, mul_comm]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, h3]
  simp

theorem norm_coord_eq (hN : 1 ≤ N) (c : Fin k → ℂ) (h : ∑ j, c j • zl k N j = 0) (i : Fin k) :
    c i = (k : ℂ)⁻¹ * ∑ j, c j := by
  have h1 : (qb k N).repr (∑ j, c j • zl k N j) ⟨[i], by simpa using hN⟩ = 0 := by
    rw [h, map_zero, Finsupp.zero_apply]
  rw [norm_repr_zl_sum hN c i] at h1
  exact sub_eq_zero.1 h1

theorem colSum_eq_of_zlinL_eq_zero (hN : 1 ≤ N) (L : List (Fin k → ℝ))
    (h : zlinL k N L = 0) (i j : Fin k) : colSum L i = colSum L j := by
  rw [zlinL_eq_sum_colSum] at h
  have key : ∀ i, (colSum L i : ℂ) = (k : ℂ)⁻¹ * ∑ j, (colSum L j : ℂ) :=
    fun i => norm_coord_eq hN (fun j => (colSum L j : ℂ)) h i
  have hij : (colSum L i : ℂ) = (colSum L j : ℂ) := (key i).trans (key j).symm
  exact_mod_cast hij

theorem norm_colSum_nonneg (L : List (Fin k → ℝ)) : PosL L → ∀ j, 0 ≤ colSum L j := by
  induction L with
  | nil =>
    intro _ j
    simp [norm_colSum_nil]
  | cons b L ih =>
    intro hpos j
    rw [norm_colSum_cons]
    have hb : 0 < b j := hpos b (by simp) j
    exact add_nonneg hb.le (ih (fun b' hb' => hpos b' (by simp [hb'])) j)

theorem norm_colSum_pos (L : List (Fin k → ℝ)) (hL : L ≠ []) (hpos : PosL L) (j : Fin k) :
    0 < colSum L j := by
  cases L with
  | nil => exact absurd rfl hL
  | cons b L =>
    rw [norm_colSum_cons]
    exact add_pos_of_pos_of_nonneg (hpos b (by simp) j)
      (norm_colSum_nonneg L (fun b' hb' => hpos b' (by simp [hb'])) j)

theorem norm_posL_map_mul (t : ℝ) (L : List (Fin k → ℝ)) (ht : 0 < t) (hpos : PosL L) :
    PosL (L.map fun b j => t * b j) := by
  intro b' hb' j
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
  exact mul_pos ht (hpos b hb j)

theorem norm_colSum_map_mul (t : ℝ) (L : List (Fin k → ℝ)) (j : Fin k) :
    colSum (L.map fun b j => t * b j) j = t * colSum L j := by
  induction L with
  | nil => simp [norm_colSum_nil]
  | cons b L ih =>
    simp only [List.map_cons, norm_colSum_cons, ih]
    ring

theorem norm_sum_get (L : List (Fin k → ℝ)) (j : Fin k) :
    ∑ b : Fin L.length, L.get b j = colSum L j := by
  conv_rhs => rw [colSum, ← List.ofFn_get L]
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

/-- The product of the blocks of a positive list whose columns sum to `1` and whose staircase is
`1` is a null cell. -/
theorem norm_exists_of_list (L' : List (Fin k → ℝ)) (hpos : PosL L')
    (hcol : ∀ j, colSum L' j = 1) (hz : zstair k N L' = 1) :
    ∃ (m : ℕ) (l : Fin m → Fin k → ℝ), (∀ b j, 0 < l b j) ∧ (∀ j, ∑ b, l b j = 1) ∧
      (List.ofFn fun b => (List.ofFn fun j => texp k N ((l b j : ℂ) • zl k N j)).prod).prod = 1 := by
  refine ⟨L'.length, fun b => L'.get b, ?_, ?_, ?_⟩
  · intro b j
    exact hpos _ (List.get_mem _ _) j
  · intro j
    exact (norm_sum_get L' j).trans (hcol j)
  · show (List.ofFn fun b : Fin L'.length => zblock k N (L'.get b)).prod = 1
    have hprod : (List.ofFn fun b : Fin L'.length => zblock k N (L'.get b)).prod =
        zstair k N L' := by
      conv_rhs => rw [zstair, ← List.ofFn_get L']
      rw [List.map_ofFn]
      rfl
    rw [hprod]
    exact hz

theorem exists_nullCell_of_zstair (hk : 2 ≤ k) (hN : 1 ≤ N) (L : List (Fin k → ℝ))
    (hL : L ≠ []) (hpos : PosL L) (h1 : zstair k N L = 1) :
    ∃ (m : ℕ) (l : Fin m → Fin k → ℝ), (∀ b j, 0 < l b j) ∧ (∀ j, ∑ b, l b j = 1) ∧
      (List.ofFn fun b => (List.ofFn fun j => texp k N ((l b j : ℂ) • zl k N j)).prod).prod = 1 := by
  have hk0 : 0 < k := by omega
  obtain ⟨j0⟩ : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have hS : 0 < colSum L j0 := norm_colSum_pos L hL hpos j0
  have hcol : ∀ j, colSum L j = colSum L j0 := fun j =>
    colSum_eq_of_zlinL_eq_zero hN L (zlinL_eq_zero_of_zstair_eq_one hN L h1) j j0
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (colSum L j0)⁻¹ := ⟨_, rfl⟩
  have htpos : 0 < t := by
    rw [ht]
    exact inv_pos.2 hS
  have hcolL : ∀ j, colSum (L.map fun b j => t * b j) j = 1 := by
    intro j
    rw [norm_colSum_map_mul, hcol j, ht, inv_mul_cancel₀ hS.ne']
  have hz : zstair k N (L.map fun b j => t * b j) = 1 := by
    have h := dil_zstair (N := N) t L
    rw [h1, map_one] at h
    exact h.symm
  exact norm_exists_of_list (L.map fun b j => t * b j) (norm_posL_map_mul t L htpos hpos)
    hcolL hz

end PositiveSplitting.UN
