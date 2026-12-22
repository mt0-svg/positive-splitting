/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.BCH
public import PositiveSplitting.Part1.Words

@[expose] public section

/-!
# Lie elements of the truncated algebra (Section 8 of the paper)

In `TA k N`:

* `taFil`: the filtration by `tfil`, a `NilFil` vanishing at `N + 1`; `texp k N = nexp (N + 1)`.
* `lieL k N`: the least submodule containing the letters and closed under `[a, b] = a b - b a`
  (the Lie elements `L_N`); `lieL ≤ tfil 1`; (BCH-q) for it, `nlog_prod_texp_mem_lieL`.
* `lieI k N`: the least submodule containing the `Z_j` and stable under every `ad X_j` (the ideal
  `I_Z`); `lieI ≤ lieL`, stable under `ad x` for `x ∈ lieL`.
* `eps`: the sum of the coefficients of degree one; it kills `lieI` and `tfil 2`, `eps Y = k`; an
  element of `lieL` with `eps = 0` lies in `lieI` (`L = ℂ Y ⊕ I_Z`).
* `lieL` is mapped into itself by algebra endomorphisms sending the letters into `lieL` (`dil`).
-/

namespace PositiveSplitting.UN

open Finset

variable {k N : ℕ}

/-- The filtration of `TA k N` by word length. -/
noncomputable def taFil (k N : ℕ) : NilFil (TA k N) (N + 1) where
  F := tfil k N
  mem_zero := mem_tfil_zero
  anti h := tfil_anti h
  mul_mem hx hy := mul_mem_tfil hx hy
  eq_zero hx := eq_zero_of_mem_tfil (Nat.lt_succ_self N) hx

theorem texp_eq_nexp : texp k N = nexp (N + 1) := rfl

/-! ### The Lie elements -/

/-- The Lie elements: the least submodule containing the letters, closed under commutators. -/
noncomputable def lieL (k N : ℕ) : Submodule ℂ (TA k N) :=
  sInf {S | (∀ j, xl k N j ∈ S) ∧ BrClosed S}

theorem lieL_le {S : Submodule ℂ (TA k N)} (h1 : ∀ j, xl k N j ∈ S) (h2 : BrClosed S) :
    lieL k N ≤ S :=
  sInf_le ⟨h1, h2⟩

theorem brClosed_lieL : BrClosed (lieL k N) := by
  intro a ha b hb
  rw [lieL, Submodule.mem_sInf] at *
  exact fun S hS => hS.2 a (ha S hS) b (hb S hS)

theorem xl_mem_lieL (j : Fin k) : xl k N j ∈ lieL k N := by
  rw [lieL, Submodule.mem_sInf]
  exact fun S hS => hS.1 j

theorem ysum_mem_lieL : ysum k N ∈ lieL k N :=
  sum_mem fun j _ => xl_mem_lieL j

theorem zl_mem_lieL (j : Fin k) : zl k N j ∈ lieL k N :=
  sub_mem (xl_mem_lieL j) (Submodule.smul_mem _ _ ysum_mem_lieL)

theorem lieL_le_tfil : lieL k N ≤ tfil k N 1 :=
  lieL_le (fun j => mem_tfil_one_of_mem_tgr_one (xl_mem_tgr j)) fun _ ha _ hb =>
    tfil_anti (by norm_num) ((taFil k N).lie_mem ha hb)

theorem ad_mem_lieL {x y : TA k N} (hx : x ∈ lieL k N) (hy : y ∈ lieL k N) :
    ad x y ∈ lieL k N := by
  rw [ad_apply]; exact brClosed_lieL x hx y hy

/-- (BCH-q) in `TA k N`: the logarithm of a product of exponentials of Lie elements. -/
theorem nlog_prod_texp_mem_lieL (l : List (TA k N)) (hl : ∀ x ∈ l, x ∈ lieL k N) :
    nlog (N + 1) (l.map (texp k N)).prod ∈ lieL k N :=
  (taFil k N).nlog_prod_nexp_mem brClosed_lieL lieL_le_tfil l hl

/-- An algebra endomorphism sending the letters into `lieL` maps `lieL` into itself. -/
theorem map_mem_lieL (f : TA k N →ₐ[ℂ] TA k N) (hf : ∀ j, f (xl k N j) ∈ lieL k N)
    {x : TA k N} (hx : x ∈ lieL k N) : f x ∈ lieL k N := by
  have h : lieL k N ≤ (lieL k N).comap f.toLinearMap := by
    refine lieL_le (fun j => hf j) fun a ha b hb => ?_
    simp only [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_sub, map_mul] at ha hb ⊢
    exact brClosed_lieL _ ha _ hb
  exact h hx

theorem dil_mem_lieL (t : ℂ) {x : TA k N} (hx : x ∈ lieL k N) : dil k N t x ∈ lieL k N :=
  map_mem_lieL _ (fun j => by rw [dil_xl]; exact Submodule.smul_mem _ _ (xl_mem_lieL j)) hx

theorem isClosed_lieL : IsClosed (lieL k N : Set (TA k N)) :=
  Submodule.closed_of_finiteDimensional _

/-! ### The ideal `I_Z` -/

/-- `I_Z`: the least submodule containing the `Z_j` and stable under every `ad X_j`. -/
noncomputable def lieI (k N : ℕ) : Submodule ℂ (TA k N) :=
  sInf {S | (∀ j, zl k N j ∈ S) ∧ ∀ j, ∀ s ∈ S, ad (xl k N j) s ∈ S}

theorem lieI_le {S : Submodule ℂ (TA k N)} (h1 : ∀ j, zl k N j ∈ S)
    (h2 : ∀ j, ∀ s ∈ S, ad (xl k N j) s ∈ S) : lieI k N ≤ S :=
  sInf_le ⟨h1, h2⟩

theorem zl_mem_lieI (j : Fin k) : zl k N j ∈ lieI k N := by
  rw [lieI, Submodule.mem_sInf]
  exact fun S hS => hS.1 j

theorem ad_xl_mem_lieI (j : Fin k) {s : TA k N} (hs : s ∈ lieI k N) :
    ad (xl k N j) s ∈ lieI k N := by
  rw [lieI, Submodule.mem_sInf] at *
  exact fun S hS => hS.2 j s (hs S hS)

theorem lieI_le_lieL : lieI k N ≤ lieL k N :=
  lieI_le zl_mem_lieL fun j _ hs => ad_mem_lieL (xl_mem_lieL j) hs

theorem ad_add_apply {A : Type*} [Ring A] [Algebra ℂ A] (a b s : A) :
    ad (a + b) s = ad a s + ad b s := by
  simp only [ad_apply]; noncomm_ring

theorem ad_smul_apply {A : Type*} [Ring A] [Algebra ℂ A] (c : ℂ) (a s : A) :
    ad (c • a) s = c • ad a s := by
  simp only [ad_apply, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem ad_zero_apply {A : Type*} [Ring A] [Algebra ℂ A] (s : A) : ad (0 : A) s = 0 := by
  simp [ad_apply]

/-- `ad [x, y] = [ad x, ad y]`. -/
theorem ad_br_apply {A : Type*} [Ring A] [Algebra ℂ A] (x y s : A) :
    ad (x * y - y * x) s = ad x (ad y s) - ad y (ad x s) := by
  simp only [ad_apply]; noncomm_ring

/-- `I_Z` is stable under `ad x` for every Lie element `x`. -/
theorem ad_mem_lieI {x s : TA k N} (hx : x ∈ lieL k N) (hs : s ∈ lieI k N) :
    ad x s ∈ lieI k N := by
  let S : Submodule ℂ (TA k N) :=
    { carrier := {x | ∀ s ∈ lieI k N, ad x s ∈ lieI k N}
      add_mem' := fun ha hb s hs => by
        rw [ad_add_apply]; exact add_mem (ha s hs) (hb s hs)
      zero_mem' := fun _ _ => by rw [ad_zero_apply]; exact zero_mem _
      smul_mem' := fun c a ha s hs => by
        rw [ad_smul_apply]; exact Submodule.smul_mem _ c (ha s hs) }
  have hS : lieL k N ≤ S := by
    refine lieL_le (fun j s hs => ad_xl_mem_lieI j hs) fun a ha b hb s hs => ?_
    rw [ad_br_apply]
    exact sub_mem (ha _ (hb s hs)) (hb _ (ha s hs))
  exact hS hx s hs

/-! ### The degree one functional `eps` and `L = ℂ Y ⊕ I_Z` -/

/-- The sum of the coefficients of degree one (the letters). -/
noncomputable def eps (hN : 1 ≤ N) : TA k N →ₗ[ℂ] ℂ :=
  ∑ j : Fin k, (qb k N).coord ⟨[j], by simpa using hN⟩

theorem eps_apply (hN : 1 ≤ N) (x : TA k N) :
    eps hN x = ∑ j : Fin k, (qb k N).repr x ⟨[j], by simpa using hN⟩ := by
  simp [eps]

theorem eps_xl (hN : 1 ≤ N) (i : Fin k) : eps hN (xl k N i) = 1 := by
  rw [eps_apply, sum_eq_single i]
  · rw [xl_eq_qb hN, Module.Basis.repr_self, Finsupp.single_eq_same]
  · intro j _ hji
    rw [xl_eq_qb hN, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
    intro h
    apply hji
    simpa using (congrArg (fun w : SW k N => w.1) h)
  · simp

theorem eps_ysum (hN : 1 ≤ N) : eps hN (ysum k N) = k := by
  simp [ysum, map_sum, eps_xl hN]

theorem eps_zl (hk : k ≠ 0) (hN : 1 ≤ N) (j : Fin k) : eps hN (zl k N j) = 0 := by
  rw [zl, map_sub, map_smul, eps_xl, eps_ysum, smul_eq_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk), sub_self]

theorem eps_eq_zero_of_mem_tfil (hN : 1 ≤ N) {x : TA k N} (hx : x ∈ tfil k N 2) :
    eps hN x = 0 := by
  rw [eps_apply]
  exact sum_eq_zero fun j _ => mem_tfil_iff.1 hx _ (by simp)

theorem ad_mem_tfil_two {x s : TA k N} (hx : x ∈ tfil k N 1) (hs : s ∈ tfil k N 1) :
    ad x s ∈ tfil k N 2 := by
  rw [ad_apply]; exact (taFil k N).lie_mem hx hs

theorem lieI_le_ker_eps (hk : k ≠ 0) (hN : 1 ≤ N) :
    lieI k N ≤ LinearMap.ker (eps hN) ⊓ tfil k N 1 :=
  lieI_le (fun j => ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker]; exact eps_zl hk hN j,
      mem_tfil_one_of_mem_tgr_one (zl_mem_tgr j)⟩) fun j _ hs => by
    have h2 := ad_mem_tfil_two (mem_tfil_one_of_mem_tgr_one (xl_mem_tgr j)) hs.2
    exact ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker]; exact eps_eq_zero_of_mem_tfil hN h2,
      tfil_anti (by norm_num) h2⟩

theorem eps_eq_zero_of_mem_lieI (hk : k ≠ 0) (hN : 1 ≤ N) {s : TA k N} (hs : s ∈ lieI k N) :
    eps hN s = 0 :=
  LinearMap.mem_ker.1 (lieI_le_ker_eps hk hN hs).1

theorem ad_self {A : Type*} [Ring A] [Algebra ℂ A] (a : A) : ad a a = 0 := by
  rw [ad_apply, sub_self]

theorem ad_swap {A : Type*} [Ring A] [Algebra ℂ A] (a b : A) : ad a b = -ad b a := by
  rw [ad_apply, ad_apply, neg_sub]

theorem lieL_le_span_ysum_sup_lieI : lieL k N ≤ Submodule.span ℂ {ysum k N} ⊔ lieI k N := by
  refine lieL_le (fun j => ?_) fun a ha b hb => ?_
  · refine Submodule.mem_sup.2 ⟨(k : ℂ)⁻¹ • ysum k N, Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _), zl k N j, zl_mem_lieI j, ?_⟩
    rw [zl, add_sub_cancel]
  · obtain ⟨a1, ha1, s, hs, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨b1, hb1, s', hs', rfl⟩ := Submodule.mem_sup.1 hb
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.1 ha1
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.1 hb1
    have hY := ysum_mem_lieL (k := k) (N := N)
    have hsL := lieI_le_lieL hs
    have hmem : ad (α • ysum k N + s) (β • ysum k N + s') ∈ lieI k N := by
      have e : ad (α • ysum k N + s) (β • ysum k N + s') =
          -(β • ad (ysum k N) s) + ad (α • ysum k N + s) s' := by
        rw [map_add, ad_swap _ (β • ysum k N), ad_smul_apply, map_add, map_smul, ad_self,
          smul_zero, zero_add]
      rw [e]
      refine add_mem (neg_mem (Submodule.smul_mem _ _ (ad_mem_lieI hY hs))) ?_
      exact ad_mem_lieI (add_mem (Submodule.smul_mem _ _ hY) hsL) hs'
    rw [← ad_apply]
    exact Submodule.mem_sup_right hmem

/-- `L = ℂ Y ⊕ I_Z`: a Lie element with no `Y`-component lies in `I_Z`. -/
theorem mem_lieI_of_eps (hk : k ≠ 0) (hN : 1 ≤ N) {x : TA k N} (hx : x ∈ lieL k N)
    (he : eps hN x = 0) : x ∈ lieI k N := by
  obtain ⟨a1, ha1, s, hs, rfl⟩ := Submodule.mem_sup.1 (lieL_le_span_ysum_sup_lieI hx)
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.1 ha1
  rw [map_add, map_smul, eps_ysum, eps_eq_zero_of_mem_lieI hk hN hs, add_zero, smul_eq_mul,
    mul_eq_zero] at he
  rcases he with rfl | h
  · rwa [zero_smul, zero_add]
  · exact absurd h (Nat.cast_ne_zero.2 hk)

end PositiveSplitting.UN
