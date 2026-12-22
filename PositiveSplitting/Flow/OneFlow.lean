/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Flow.Ops
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# One flow: Taylor expansion along the flow, uniformly near the base point

For a field `g` smooth on an open `U ∋ x₀`, a local flow `φ` of `g` near `(0, x₀)`, and `h` smooth
on `U`: `h (φ t y) = ∑_{m < n} t ^ m / m! (L^m h)(y) + O(‖t‖ ^ n)` uniformly for `y` near `x₀`
(`oneFlow_taylor`), `L = lieOp`. Only the equation in `t` is used: the `t`-derivative of the
remainder of order `n + 1` for `h` is the remainder of order `n` for `L h`, and the mean value
inequality on the disc `‖t'‖ ≤ ‖t‖` closes the induction.
-/

namespace PositiveSplitting

open Finset Filter Topology Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
/-- A neighbourhood of `(0, x₀)` contains a product of a disc and a neighbourhood of `x₀`. -/
theorem exists_ball_prod {x₀ : E} {P : ℂ × E → Prop} (h : ∀ᶠ p in 𝓝 ((0 : ℂ), x₀), P p) :
    ∃ r > 0, ∃ V ∈ 𝓝 x₀, ∀ t ∈ ball (0 : ℂ) r, ∀ y ∈ V, P (t, y) := by
  rw [nhds_prod_eq] at h
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := eventually_prod_iff.1 h
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpa
  exact ⟨r, hr, {y | pb y}, hpb, fun t ht y hy => hP (hball t ht) hy⟩

omit [NormedSpace ℂ E] in
theorem ball_prod_mem_nhds {x₀ : E} {r : ℝ} (hr : 0 < r) {V : Set E} (hV : V ∈ 𝓝 x₀) :
    ball (0 : ℂ) r ×ˢ V ∈ 𝓝 ((0 : ℂ), x₀) :=
  prod_mem_nhds (ball_mem_nhds 0 hr) hV

/-- The flow conditions together with `φ t y ∈ U`, near `(0, x₀)`. -/
theorem IsLocalFlow.eventually_good {U : Set E} (hU : IsOpen U) {x₀ : E} (hx₀ : x₀ ∈ U)
    {g : E → E} {φ : ℂ → E → E} (hφ : IsLocalFlow g φ x₀) :
    ∀ᶠ p : ℂ × E in 𝓝 ((0 : ℂ), x₀),
      (ContinuousAt (fun q : ℂ × E => φ q.1 q.2) p ∧ φ 0 p.2 = p.2 ∧
        HasDerivAt (fun t => φ t p.2) (g (φ p.1 p.2)) p.1) ∧ φ p.1 p.2 ∈ U := by
  have h0 := hφ.self_of_nhds
  have hx : φ 0 x₀ ∈ U := by rw [h0.2.1]; exact hx₀
  exact hφ.and (h0.1.eventually (hU.mem_nhds hx))

theorem IsLocalFlow.continuousAt {x₀ : E} {g : E → E} {φ : ℂ → E → E}
    (hφ : IsLocalFlow g φ x₀) :
    ContinuousAt (fun q : ℂ × E => φ q.1 q.2) ((0 : ℂ), x₀) := hφ.self_of_nhds.1

theorem IsLocalFlow.zero {x₀ : E} {g : E → E} {φ : ℂ → E → E} (hφ : IsLocalFlow g φ x₀) :
    φ 0 x₀ = x₀ := hφ.self_of_nhds.2.1

variable {U : Set E} (hU : IsOpen U) {g : E → E} (hg : ContDiffOn ℂ ∞ g U)

include hU in
theorem hasDerivAt_comp_flow {h : E → E} (hh : ContDiffOn ℂ ∞ h U) {φ : ℂ → E → E} {t : ℂ}
    {y : E} (hd : HasDerivAt (fun t => φ t y) (g (φ t y)) t) (hU' : φ t y ∈ U) :
    HasDerivAt (fun t => h (φ t y)) (lieD U g h (φ t y)) t := by
  rw [lieD_of_mem hU']
  exact (differentiableAt_of_smooth hU hh hU').hasFDerivAt.comp_hasDerivAt t hd

include hU hg in
/-- Taylor expansion along a flow, uniformly near `x₀`. -/
theorem oneFlow_taylor {x₀ : E} (hx₀ : x₀ ∈ U) {φ : ℂ → E → E} (hφ : IsLocalFlow g φ x₀)
    (n : ℕ) (h : smoothSub U) :
    ∃ C : ℝ, ∀ᶠ p : ℂ × E in 𝓝 ((0 : ℂ), x₀),
      ‖(h : E → E) (φ p.1 p.2) - tay n (fun m => ((lieOp hU hg ^ m) h : E → E) p.2) p.1‖ ≤
        C * ‖p.1‖ ^ n := by
  induction n generalizing h with
  | zero =>
    have hc : ContinuousAt (fun p : ℂ × E => (h : E → E) (φ p.1 p.2)) ((0 : ℂ), x₀) := by
      have hh : ContinuousAt (h : E → E) x₀ := (h.2.continuousOn).continuousAt (hU.mem_nhds hx₀)
      exact ContinuousAt.comp_of_eq hh hφ.continuousAt hφ.zero
    refine ⟨‖(h : E → E) (φ 0 x₀)‖ + 1, ?_⟩
    filter_upwards [hc.norm.eventually (gt_mem_nhds (lt_add_one _))] with p hp
    simpa [tay] using hp.le
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih (lieOp hU hg h)
    obtain ⟨r, hr, V, hV, hgood⟩ := exists_ball_prod ((hφ.eventually_good hU hx₀).and hC)
    refine ⟨max C 0, Filter.mem_of_superset (ball_prod_mem_nhds hr hV) ?_⟩
    rintro ⟨T, y⟩ ⟨hT, hy⟩
    simp only [Set.mem_ofPred_eq] at hT hy ⊢
    have hTr : ‖T‖ < r := by simpa using hT
    set F : ℂ → E := fun t => (h : E → E) (φ t y) -
      tay (n + 1) (fun m => ((lieOp hU hg ^ m) h : E → E) y) t with hF
    have hs : ∀ t ∈ closedBall (0 : ℂ) ‖T‖, t ∈ ball (0 : ℂ) r := fun t ht =>
      mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 ht) (by simpa using hTr))
    have hderiv : ∀ t ∈ closedBall (0 : ℂ) ‖T‖, HasDerivWithinAt F
        (((lieOp hU hg) h : E → E) (φ t y) -
          tay n (fun m => ((lieOp hU hg ^ m) (lieOp hU hg h) : E → E) y) t)
        (closedBall (0 : ℂ) ‖T‖) t := by
      intro t ht
      obtain ⟨⟨_, _, hd⟩, hU'⟩ := (hgood t (hs t ht) y hy).1
      refine HasDerivAt.hasDerivWithinAt ?_
      have h1 := hasDerivAt_comp_flow hU h.2 hd hU'
      have h2 := hasDerivAt_tay n (fun m => ((lieOp hU hg ^ m) h : E → E) y) t
      convert h1.sub h2 using 2
      · rfl
      · simp only [pow_succ, Module.End.mul_apply]
    have hbound : ∀ t ∈ closedBall (0 : ℂ) ‖T‖,
        ‖((lieOp hU hg) h : E → E) (φ t y) -
          tay n (fun m => ((lieOp hU hg ^ m) (lieOp hU hg h) : E → E) y) t‖ ≤
            max C 0 * ‖T‖ ^ n := by
      intro t ht
      have := (hgood t (hs t ht) y hy).2
      refine this.trans ?_
      have htT : ‖t‖ ≤ ‖T‖ := by simpa using mem_closedBall.1 ht
      exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (norm_nonneg _) htT n)
        (by positivity) (le_max_right _ _)
    have hmv := (convex_closedBall (0 : ℂ) ‖T‖).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbound (mem_closedBall_self (norm_nonneg T))
      (show T ∈ closedBall (0 : ℂ) ‖T‖ by simp)
    have hF0 : F 0 = 0 := by
      obtain ⟨⟨_, h0, _⟩, _⟩ := (hgood 0 (mem_ball_self hr) y hy).1
      simp only [hF, tay_zero_arg, pow_zero, Module.End.one_apply, h0, sub_self]
    rw [hF0, sub_zero, sub_zero] at hmv
    calc ‖(h : E → E) (φ T y) - tay (n + 1) (fun m => ((lieOp hU hg ^ m) h : E → E) y) T‖
        = ‖F T‖ := rfl
      _ ≤ max C 0 * ‖T‖ ^ n * ‖T‖ := hmv
      _ = max C 0 * ‖T‖ ^ (n + 1) := by ring

end PositiveSplitting
