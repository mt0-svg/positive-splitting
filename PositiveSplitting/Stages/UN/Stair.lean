/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.BigG
public import PositiveSplitting.Stages.UN.SigComp
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# The staircase `M_n(w)` and its rescaling (Section 8 of the paper)

A cell with step `T` and values `u` is the list of the `m` blocks `(λ T l_bj (1 + T u_j))_j`
(`cellL`). Under `σ_{1/T}` it becomes the `λ`-dilation of the rescaled cell
(`sig_stair_cellL`), which is `exp(T λ D_λ γ1)` (`dil_cellT`). The staircase `stairL` repeats
the cell of piece `p` `R_p` times; when `R_p T λ = μ_p`, `σ_{1/T}` maps it to `G(T, λ, w)`
(`sig_stairL`), so `G = exp(cY)` gives the staircase equal to `exp(cY)` (`stair_eq_of_bigG`).
-/

namespace PositiveSplitting.UN

open Finset

variable {k N : ℕ}

theorem stair_flatMap' {α : Type*} (l : List α) (f : α → List (Fin k → ℂ)) :
    stair k N (l.flatMap f) = (l.map fun a => stair k N (f a)).prod := by
  rw [stair, List.map_flatMap, prod_flatMap']
  rfl

theorem stair_flatten_replicate (n : ℕ) (L : List (Fin k → ℂ)) :
    stair k N (List.replicate n L).flatten = stair k N L ^ n := by
  induction n with
  | zero => simp [stair]
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, stair_append, ih, pow_succ']

theorem stair_map_mul (t : ℂ) (L : List (Fin k → ℂ)) :
    stair k N (L.map fun b j => t * b j) = dil k N t (stair k N L) := by
  rw [stair, stair, map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp_apply, dil_tblock]

theorem dlam_mem_tfil (s : ℂ) (x : TA k N) : dlam k N s x ∈ tfil k N 1 := by
  refine sum_mem fun d _ => Submodule.smul_mem _ _ ?_
  exact tgr_le_tfil _ (proj_mem_tgr _ _) |> tfil_anti (by omega)

section

variable (C : NullCell k N)

/-- One cell: the `m` blocks `(λ T l_bj (1 + T u_j))_j`. -/
noncomputable def cellL (s T : ℂ) (u : Fin k → ℂ) : List (Fin k → ℂ) :=
  List.ofFn fun b j => s * T * ((C.l b j : ℂ) * (1 + T * u j))

theorem cE_mem_tgr (T : ℂ) (u : Fin k → ℂ) (i : Fin C.m × Fin k) : cE C T u i ∈ tgr k N 1 := by
  refine add_mem (Submodule.smul_mem _ _ (zl_mem_tgr _))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_))
  exact add_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ysum_mem_tgr))
    (Submodule.smul_mem _ _ (zl_mem_tgr _))

theorem sig_cell_coeff (hk : k ≠ 0) {T : ℂ} (hT : T ≠ 0) (s : ℂ) (u : Fin k → ℂ) (b : Fin C.m)
    (j : Fin k) :
    sig k N T⁻¹ ((s * T * ((C.l b j : ℂ) * (1 + T * u j))) • xl k N j) =
      dil k N s (cE C T u (b, j)) := by
  have hx : xl k N j = zl k N j + (k : ℂ)⁻¹ • ysum k N := by rw [zl]; abel
  rw [dil_of_mem_tgr s (cE_mem_tgr C T u (b, j)), pow_one, hx, map_smul, map_add, map_smul,
    sig_zl hk, sig_ysum hk, smul_add, smul_smul _ T⁻¹,
    show s * T * ((C.l b j : ℂ) * (1 + T * u j)) * T⁻¹ = s * ((C.l b j : ℂ) * (1 + T * u j)) by
      field_simp]
  simp only [cE, cA, cB]
  module

theorem sig_stair_cellL (hk : k ≠ 0) {T : ℂ} (hT : T ≠ 0) (s : ℂ) (u : Fin k → ℂ) :
    sig k N T⁻¹ (stair k N (cellL C s T u)) = dil k N s (cellT C T u) := by
  rw [stair, cellL, List.map_ofFn, map_list_prod, List.map_ofFn, cellT, prod_cidx, map_list_prod,
    List.map_ofFn]
  congr 1
  refine List.ofFn_inj.2 (funext fun b => ?_)
  simp only [Function.comp_apply, tblock, map_list_prod, List.map_ofFn]
  congr 1
  refine List.ofFn_inj.2 (funext fun j => ?_)
  simp only [Function.comp_apply, map_texp, sig_cell_coeff C hk hT]

theorem dil_cellT {T : ℂ} (hT : T ≠ 0) (s : ℂ) (u : Fin k → ℂ) :
    dil k N s (cellT C T u) = texp k N ((T * s) • dlam k N s (gam C T u)) := by
  rw [← texp_smul_gam, map_texp, map_smul, ← smul_dlam s (lieL_le_tfil (gam_mem_lieL C hT u)),
    smul_smul]

/-- The staircase `M_n(w)`: for each piece `p`, `R_p` copies of the cell with values `u_p`. -/
noncomputable def stairL {K : ℕ} (R : Fin K → ℕ) (s T : ℂ) (u : Fin K → Fin k → ℂ) :
    List (Fin k → ℂ) :=
  (List.finRange K).flatMap fun p => (List.replicate (R p) (cellL C s T (u p))).flatten

theorem sig_stairL (hk : k ≠ 0) {K : ℕ} (μ R : Fin K → ℕ) {T : ℂ} (hT : T ≠ 0) (s : ℂ)
    (hR : ∀ p, (R p : ℂ) * (T * s) = μ p) (w : Fin K → Fin k → ℂ) :
    sig k N T⁻¹ (stair k N (stairL C R s T fun p => cen (w p))) = bigG C μ T s w := by
  rw [stairL, stair_flatMap', map_list_prod, List.map_map, bigG, List.ofFn_eq_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  have hm : (T * s) • dlam k N s (gam C T (cen (w p))) ∈ tfil k N 1 :=
    Submodule.smul_mem _ _ (dlam_mem_tfil s _)
  simp only [Function.comp_apply, stair_flatten_replicate, map_pow, sig_stair_cellL C hk hT,
    dil_cellT C hT]
  rw [← texp_nsmul hm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hR p, gex]

theorem stair_eq_of_bigG (hk : k ≠ 0) {K : ℕ} (μ R : Fin K → ℕ) {T : ℂ} (hT : T ≠ 0) (s : ℂ)
    (hR : ∀ p, (R p : ℂ) * (T * s) = μ p) (w : Fin K → Fin k → ℂ) (c : ℂ)
    (hG : bigG C μ T s w = texp k N (c • ysum k N)) :
    stair k N (stairL C R s T fun p => cen (w p)) = texp k N (c • ysum k N) := by
  have h := congrArg (sig k N T) ((sig_stairL C hk μ R hT s hR w).trans hG)
  rwa [sig_sig hk, mul_inv_cancel₀ hT, sig_one, sig_texp_ysum hk] at h

theorem length_stairL {K : ℕ} (R : Fin K → ℕ) (s T : ℂ) (u : Fin K → Fin k → ℂ) :
    (stairL C R s T u).length = (∑ p, R p) * C.m := by
  rw [stairL, List.length_flatMap, sum_mul, ← List.sum_ofFn, List.ofFn_eq_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp [cellL, List.length_flatten, List.map_replicate, List.sum_replicate]

theorem mem_stairL {K : ℕ} (R : Fin K → ℕ) (s T : ℂ) (u : Fin K → Fin k → ℂ)
    {b : Fin k → ℂ} (hb : b ∈ stairL C R s T u) :
    ∃ p b', b = fun j => s * T * ((C.l b' j : ℂ) * (1 + T * u p j)) := by
  rw [stairL, List.mem_flatMap] at hb
  obtain ⟨p, -, hp⟩ := hb
  rw [List.mem_flatten] at hp
  obtain ⟨L, hL, hbL⟩ := hp
  rw [List.eq_of_mem_replicate hL, cellL, List.mem_ofFn] at hbL
  obtain ⟨b', rfl⟩ := hbL
  exact ⟨p, b', rfl⟩

end

end PositiveSplitting.UN
