/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.BigG
public import PositiveSplitting.Stages.UN.DexpAlg
public import PositiveSplitting.Stages.UN.Frechet
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

/-!
# The derivative of `w ↦ Φ(0, 0, w)` reaches `V(Q)` (Section 8 of the paper)

Along a line `w + t δ` of values, a piece has derivative `dpiece δ · piece` (`hasDerivAt_piece`,
from the Fréchet derivative of `nexp` and identity (i)). By induction on the pieces, for every
`v ∈ V(Q)` there is a direction `δ` along which the relaxed product has derivative `v · P(Q)`
(`exists_dir`, the recursion `V(q :: Q) = range(dpiece q) + Ad_q V(Q)`). At a regular element of
order `N` the product is `exp(cY)`, the logarithm has derivative the identity at `1`, and
`t ↦ Φ(0, 0, w0 + t δ)` has derivative `v` (`hasDerivAt_phi_line`).
-/

namespace PositiveSplitting.UN

open Finset

variable {k N : ℕ}

theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (a b : E) :
    HasDerivAt (fun t : ℂ => a + t • b) b 0 :=
  ((hasDerivAt_const (0 : ℂ) a).add ((hasDerivAt_id (0 : ℂ)).smul_const b)).congr_deriv (by simp)

theorem xw_add_smul (w δ : Fin k → ℂ) (t : ℂ) :
    xw k N (w + t • δ) = xw k N w + t • xz k N δ := by
  rw [xw, xw, xz_add, xz_smul, add_assoc]

/-- The derivative of a piece along a line of values. -/
theorem hasDerivAt_piece (μ : ℕ) (w δ : Fin k → ℂ) :
    HasDerivAt (fun t : ℂ => piece k N (μ, w + t • δ))
      (dpiece k N (μ, w) δ * piece k N (μ, w)) 0 := by
  set x : TA k N := (μ : ℂ) • xw k N w with hxdef
  set h : TA k N := (μ : ℂ) • xz k N δ with hhdef
  have hx : x ∈ tfil k N 1 := Submodule.smul_mem _ _ (xw_mem_tfil w)
  have hh : h ∈ tfil k N 1 := Submodule.smul_mem _ _ (lieL_le_tfil (xz_mem_lieL δ))
  have he : (fun t : ℂ => piece k N (μ, w + t • δ)) = fun t => nexp (N + 1) (x + t • h) := by
    funext t
    simp only [piece, texp_eq_nexp, xw_add_smul, smul_add, hxdef, hhdef, smul_comm (μ : ℂ) t]
  obtain ⟨L, hL, hLh⟩ := hasFDerivAt_nexp (N + 1) x
  have hline : HasDerivAt (fun t : ℂ => x + t • h) h 0 := hasDerivAt_line x h
  have hc := hL.comp_hasDerivAt_of_eq (0 : ℂ) hline (by simp)
  rw [he]
  refine hc.congr_deriv ?_
  rw [hLh, (taFil k N).sum_antidiag_eq_dexpOp hx hh, dpiece_apply]
  rfl

theorem adP_mul_piece (q : Piece k) (v : TA k N) :
    adP k N q v * piece k N q = piece k N q * v := by
  have hu : (q.1 : ℂ) • xw k N q.2 ∈ tfil k N 1 := Submodule.smul_mem _ _ (xw_mem_tfil q.2)
  rw [adP, ← (taFil k N).nexp_mul_mul_nexp_neg hu, piece, texp_eq_nexp, mul_assoc,
    nexp_neg_mul_nexp ((taFil k N).pow_eq_zero hu), mul_one]

/-- Every `v ∈ V(Q)` is the derivative of the relaxed product along some line of values, times
`P(Q)`. -/
theorem exists_dir : ∀ (K : ℕ) (μ : Fin K → ℕ) (w0 : Fin K → Fin k → ℂ),
    ∀ v ∈ vspan k N (List.ofFn fun p => ((μ p, w0 p) : Piece k)), ∃ δ : Fin K → Fin k → ℂ,
      HasDerivAt (fun t : ℂ => rprod k N (List.ofFn fun p => ((μ p, w0 p + t • δ p) : Piece k)))
        (v * rprod k N (List.ofFn fun p => ((μ p, w0 p) : Piece k))) 0
  | 0, μ, w0, v, hv => by
    simp only [List.ofFn_zero, vspan, Submodule.mem_bot] at hv
    subst hv
    refine ⟨Fin.elim0, ?_⟩
    simpa [rprod] using hasDerivAt_const (0 : ℂ) (1 : TA k N)
  | K + 1, μ, w0, v, hv => by
    rw [List.ofFn_succ, vspan, Submodule.mem_sup] at hv
    obtain ⟨d, ⟨δ0, rfl⟩, v', hv', rfl⟩ := hv
    obtain ⟨v'', hv'', rfl⟩ := Submodule.mem_map.1 hv'
    obtain ⟨δ', hδ'⟩ := exists_dir K (fun p => μ p.succ) (fun p => w0 p.succ) v'' hv''
    refine ⟨Fin.cons δ0 δ', ?_⟩
    have e : (fun t : ℂ => rprod k N (List.ofFn fun p =>
        ((μ p, w0 p + t • (Fin.cons δ0 δ' : Fin (K + 1) → Fin k → ℂ) p) : Piece k))) =
        fun t => piece k N (μ 0, w0 0 + t • δ0) *
          rprod k N (List.ofFn fun p => ((μ p.succ, w0 p.succ + t • δ' p) : Piece k)) := by
      funext t
      rw [List.ofFn_succ, rprod_cons]
      simp
    rw [e, List.ofFn_succ, rprod_cons]
    refine ((hasDerivAt_piece (μ 0) (w0 0) δ0).mul hδ').congr_deriv ?_
    simp only [zero_smul, add_zero]
    rw [add_mul, ← mul_assoc (adP k N _ v''), adP_mul_piece]
    noncomm_ring

/-- At a regular element of order `N`, `t ↦ Φ(0, 0, w0 + t δ)` has derivative `v`. -/
theorem hasDerivAt_phi_line (C : NullCell k N) (hk : k ≠ 0) (hN : 1 ≤ N) {K : ℕ} (μ : Fin K → ℕ)
    (c : ℂ) (w0 δ : Fin K → Fin k → ℂ) (v : TA k N)
    (hQ : rprod k N (List.ofFn fun p => ((μ p, w0 p) : Piece k)) = texp k N (c • ysum k N))
    (hδ : HasDerivAt (fun t : ℂ => rprod k N (List.ofFn fun p => ((μ p, w0 p + t • δ p) : Piece k)))
      (v * rprod k N (List.ofFn fun p => ((μ p, w0 p) : Piece k))) 0) :
    HasDerivAt (fun t : ℂ => phi C μ c 0 0 (w0 + t • δ)) v 0 := by
  have hg := hδ.mul_const (texp k N (-c • ysum k N))
  have h1 : texp k N (c • ysum k N) * texp k N (-c • ysum k N) = 1 := by
    rw [← texp_add_ysum, add_neg_cancel, zero_smul, texp_zero]
  have hg0 : rprod k N (List.ofFn fun p => ((μ p, w0 p + (0 : ℂ) • δ p) : Piece k)) *
      texp k N (-c • ysum k N) = 1 := by
    simp only [zero_smul, add_zero]; rw [hQ, h1]
  have hc := (hasFDerivAt_nlog_one (𝔸 := TA k N) (M := N + 1) (by omega)).comp_hasDerivAt_of_eq
    (0 : ℂ) hg hg0.symm
  have e : (fun t : ℂ => phi C μ c 0 0 (w0 + t • δ)) = (nlog (N + 1) ∘ fun t : ℂ =>
      rprod k N (List.ofFn fun p => ((μ p, w0 p + t • δ p) : Piece k)) *
        texp k N (-c • ysum k N)) := by
    funext t
    rw [Function.comp_apply, phi, bigG_zero C hk hN]
    rfl
  rw [e]
  refine hc.congr_deriv ?_
  rw [ContinuousLinearMap.id_apply, hQ, mul_assoc, h1, mul_one]

end PositiveSplitting.UN
