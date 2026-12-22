/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.BigG
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Smoothness of `G` and `Φ`

Every map of Parts 4 and 5 is polynomial in its variables, hence `ContDiff ℂ ⊤`: `nexp`, `nlog`,
the projections `proj d`, the divided dilation `dlam`, the cell exponent `γ1` (`gam`), the centring
`cen`, ordered products of exponentials, and `Φ` (`phi`) as a function of `((T, λ), w)`.
-/

namespace PositiveSplitting.UN

open Finset

variable {k N : ℕ}

theorem contDiff_nexp_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (M : ℕ)
    {f : E → TA k N} (hf : ContDiff ℂ ⊤ f) : ContDiff ℂ ⊤ (fun x => nexp M (f x)) := by
  unfold nexp
  refine ContDiff.sum fun n _ => ?_
  exact ContDiff.const_smul _ (hf.pow n)

theorem contDiff_nlog_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (M : ℕ)
    {f : E → TA k N} (hf : ContDiff ℂ ⊤ f) : ContDiff ℂ ⊤ (fun x => nlog M (f x)) := by
  unfold nlog
  have h1 : ContDiff ℂ ⊤ (fun x => f x - 1) := hf.sub contDiff_const
  refine ContDiff.sum fun n _ => ?_
  exact ContDiff.const_smul _ (h1.pow n)

theorem contDiff_ofFn_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {K : ℕ}
    (f : Fin K → E → TA k N) (hf : ∀ p, ContDiff ℂ ⊤ (f p)) :
    ContDiff ℂ ⊤ (fun x => (List.ofFn fun p => f p x).prod) := by
  induction K with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil]
    exact contDiff_const
  | succ K ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact (hf 0).mul (ih (fun p => f p.succ) (fun p => hf p.succ))

theorem contDiff_proj (d : ℕ) : ContDiff ℂ ⊤ (proj k N d) :=
  (LinearMap.toContinuousLinearMap (proj k N d)).contDiff

theorem contDiff_dlam : ContDiff ℂ ⊤ (fun p : ℂ × TA k N => dlam k N p.1 p.2) := by
  have hproj : ∀ d : ℕ, ContDiff ℂ ⊤ (fun p : ℂ × TA k N => proj k N d p.2) :=
    fun d => (contDiff_proj d).comp contDiff_snd
  have hpow : ∀ d : ℕ, ContDiff ℂ ⊤ (fun p : ℂ × TA k N => p.1 ^ d) := fun d => by fun_prop
  unfold dlam
  refine ContDiff.sum fun d _ => ?_
  exact ContDiff.smul (hpow d) (hproj (d + 1))

theorem contDiff_cen : ContDiff ℂ ⊤ (cen : (Fin k → ℂ) → Fin k → ℂ) := by
  refine contDiff_pi.2 fun j => ?_
  show ContDiff ℂ ⊤ fun u : Fin k → ℂ => u j - (k : ℂ)⁻¹ * ∑ i, u i
  fun_prop

/-! ### Helpers for `γ1` and `Φ` -/

theorem smooth_texp_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → TA k N}
    (hf : ContDiff ℂ ⊤ f) : ContDiff ℂ ⊤ (fun x => texp k N (f x)) :=
  contDiff_nexp_comp (N + 1) hf

theorem smooth_nexpDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (M : ℕ)
    {a b : E → TA k N} {t : E → ℂ} (ha : ContDiff ℂ ⊤ a) (hb : ContDiff ℂ ⊤ b)
    (ht : ContDiff ℂ ⊤ t) :
    ContDiff ℂ ⊤ (fun x => nexpDiff M (a x) (b x) (t x)) := by
  unfold nexpDiff
  refine ContDiff.sum fun n _ => ?_
  refine ContDiff.const_smul _ ?_
  refine ContDiff.sum fun i _ => ?_
  exact ((((ha.add (ht.smul hb)).pow i).mul hb).mul (ha.pow (n - 1 - i)))

theorem smooth_cB (C : NullCell k N) (i : Fin C.m × Fin k) :
    ContDiff ℂ ⊤ (fun p : ℂ × (Fin k → ℂ) => cB C p.1 p.2 i) := by
  unfold cB
  fun_prop

theorem smooth_cE (C : NullCell k N) (i : Fin C.m × Fin k) :
    ContDiff ℂ ⊤ (fun p : ℂ × (Fin k → ℂ) => cE C p.1 p.2 i) := by
  have hB := smooth_cB C i
  unfold cE
  fun_prop

theorem smooth_cS (C : NullCell k N) (l : List (Fin C.m × Fin k)) :
    ContDiff ℂ ⊤ (fun p : ℂ × (Fin k → ℂ) => cS C p.1 p.2 l) := by
  induction l with
  | nil =>
    simp only [cS]
    exact contDiff_const
  | cons i l ih =>
    have h1 : ContDiff ℂ ⊤
        (fun p : ℂ × (Fin k → ℂ) => nexpDiff (N + 1) (cA C i) (cB C p.1 p.2 i) p.1) :=
      smooth_nexpDiff (N + 1) contDiff_const (smooth_cB C i) contDiff_fst
    have h2 : ContDiff ℂ ⊤ (fun p : ℂ × (Fin k → ℂ) => texp k N (cE C p.1 p.2 i)) :=
      smooth_texp_comp (smooth_cE C i)
    have h3 : ContDiff ℂ ⊤
        (fun _ : ℂ × (Fin k → ℂ) => (l.map fun j => texp k N (cA C j)).prod) :=
      contDiff_const
    simp only [cS]
    exact (h1.mul h3).add (h2.mul ih)

theorem smooth_cSS (C : NullCell k N) :
    ContDiff ℂ ⊤ (fun p : ℂ × (Fin k → ℂ) => cSS C p.1 p.2) :=
  smooth_cS C (cidx C.m k)

theorem contDiff_gam (C : NullCell k N) :
    ContDiff ℂ ⊤ (fun p : ℂ × (Fin k → ℂ) => gam C p.1 p.2) := by
  have hS := smooth_cSS C
  have hp : ∀ m : ℕ, ContDiff ℂ ⊤ (fun p : ℂ × (Fin k → ℂ) => p.1 ^ m) :=
    fun m => by fun_prop
  unfold gam
  refine ContDiff.sum fun n _ => ?_
  refine ContDiff.const_smul _ ?_
  exact ContDiff.smul (hp (n - 1)) (hS.pow n)

theorem smooth_gam_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (C : NullCell k N)
    {t : E → ℂ} {u : E → Fin k → ℂ} (ht : ContDiff ℂ ⊤ t) (hu : ContDiff ℂ ⊤ u) :
    ContDiff ℂ ⊤ (fun x => gam C (t x) (u x)) :=
  (contDiff_gam C).comp (ht.prodMk hu)

theorem smooth_dlam_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : E → ℂ}
    {x : E → TA k N} (hs : ContDiff ℂ ⊤ s) (hx : ContDiff ℂ ⊤ x) :
    ContDiff ℂ ⊤ (fun y => dlam k N (s y) (x y)) :=
  contDiff_dlam.comp (hs.prodMk hx)

theorem smooth_cen_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E → Fin k → ℂ} (hu : ContDiff ℂ ⊤ u) : ContDiff ℂ ⊤ (fun x => cen (u x)) :=
  contDiff_cen.comp hu

theorem smooth_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {K : ℕ}
    {w : E → Fin K → Fin k → ℂ} (hw : ContDiff ℂ ⊤ w) (q : Fin K) :
    ContDiff ℂ ⊤ (fun x => w x q) :=
  contDiff_pi.1 hw q

theorem contDiff_phi (C : NullCell k N) {K : ℕ} (μ : Fin K → ℕ) (c : ℂ) :
    ContDiff ℂ ⊤ (fun p : (ℂ × ℂ) × (Fin K → Fin k → ℂ) => phi C μ c p.1.1 p.1.2 p.2) := by
  have hT : ContDiff ℂ ⊤ (fun p : (ℂ × ℂ) × (Fin K → Fin k → ℂ) => p.1.1) := by fun_prop
  have hs : ContDiff ℂ ⊤ (fun p : (ℂ × ℂ) × (Fin K → Fin k → ℂ) => p.1.2) := by fun_prop
  have hw : ContDiff ℂ ⊤ (fun p : (ℂ × ℂ) × (Fin K → Fin k → ℂ) => p.2) := by fun_prop
  have hgex : ∀ q : Fin K,
      ContDiff ℂ ⊤ (fun p : (ℂ × ℂ) × (Fin K → Fin k → ℂ) => gex C μ p.1.1 p.1.2 p.2 q) := by
    intro q
    have hc : ContDiff ℂ ⊤
        (fun p : (ℂ × ℂ) × (Fin K → Fin k → ℂ) => cen (p.2 q)) :=
      smooth_cen_comp (smooth_apply hw q)
    have hg : ContDiff ℂ ⊤
        (fun p : (ℂ × ℂ) × (Fin K → Fin k → ℂ) => gam C p.1.1 (cen (p.2 q))) :=
      smooth_gam_comp C hT hc
    have hd : ContDiff ℂ ⊤
        (fun p : (ℂ × ℂ) × (Fin K → Fin k → ℂ) =>
          dlam k N p.1.2 (gam C p.1.1 (cen (p.2 q)))) :=
      smooth_dlam_comp hs hg
    unfold gex
    exact ContDiff.const_smul (μ q : ℂ) hd
  have hE : ∀ q : Fin K,
      ContDiff ℂ ⊤
        (fun p : (ℂ × ℂ) × (Fin K → Fin k → ℂ) => texp k N (gex C μ p.1.1 p.1.2 p.2 q)) :=
    fun q => smooth_texp_comp (hgex q)
  have hB : ContDiff ℂ ⊤ (fun p : (ℂ × ℂ) × (Fin K → Fin k → ℂ) => bigG C μ p.1.1 p.1.2 p.2) := by
    unfold bigG
    exact contDiff_ofFn_prod
      (fun (q : Fin K) (p : (ℂ × ℂ) × (Fin K → Fin k → ℂ)) =>
        texp k N (gex C μ p.1.1 p.1.2 p.2 q)) hE
  have hf : ContDiff ℂ ⊤
      (fun p : (ℂ × ℂ) × (Fin K → Fin k → ℂ) =>
        bigG C μ p.1.1 p.1.2 p.2 * texp k N (-c • ysum k N)) :=
    hB.mul contDiff_const
  unfold phi
  exact contDiff_nlog_comp (N + 1) hf

end PositiveSplitting.UN
