/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Flow.OneFlow
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# Uniqueness of local flows

`IsLocalFlow.unique_of_analyticAt`: two local flows of a field analytic at `x₀` agree near
`(0, x₀)`. Along the real ray `s ↦ s T` both solve `u' = T • f u`, and `f` is Lipschitz near `x₀`
(strict differentiability of an analytic map), so the real uniqueness theorem
`ODE_solution_unique_of_mem_Icc_right` applies on `[0, 1]`.
-/

namespace PositiveSplitting

open Filter Topology Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Along the ray `s ↦ s T`, a flow solves the real equation `u' = T • f u`. -/
theorem hasDerivAt_ray {f : E → E} {φ : ℂ → E → E} {T : ℂ} {y : E} {s : ℝ}
    (hd : HasDerivAt (fun t => φ t y) (f (φ ((s : ℂ) * T) y)) ((s : ℂ) * T)) :
    HasDerivAt (fun s : ℝ => φ ((s : ℂ) * T) y) (T • f (φ ((s : ℂ) * T) y)) s := by
  have hh : HasDerivAt (fun s : ℝ => (s : ℂ) * T) T s := by
    simpa using ((hasDerivAt_id s).ofReal_comp).mul_const T
  exact hd.scomp s hh

theorem IsLocalFlow.unique_of_analyticAt {f : E → E} {φ ψ : ℂ → E → E} {x₀ : E}
    (hf : AnalyticAt ℂ f x₀) (hφ : IsLocalFlow f φ x₀) (hψ : IsLocalFlow f ψ x₀) :
    ∀ᶠ p : ℂ × E in 𝓝 ((0 : ℂ), x₀), φ p.1 p.2 = ψ p.1 p.2 := by
  obtain ⟨K, B, hB, hK⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith
  have hφB : ∀ᶠ p : ℂ × E in 𝓝 ((0 : ℂ), x₀), φ p.1 p.2 ∈ B :=
    hφ.continuousAt.eventually_mem (show B ∈ 𝓝 (φ 0 x₀) by rw [hφ.zero]; exact hB)
  have hψB : ∀ᶠ p : ℂ × E in 𝓝 ((0 : ℂ), x₀), ψ p.1 p.2 ∈ B :=
    hψ.continuousAt.eventually_mem (show B ∈ 𝓝 (ψ 0 x₀) by rw [hψ.zero]; exact hB)
  obtain ⟨r, hr, V, hV, hgood⟩ := exists_ball_prod (hφ.and (hψ.and (hφB.and hψB)))
  refine Filter.mem_of_superset (ball_prod_mem_nhds hr hV) ?_
  rintro ⟨T, y⟩ ⟨hT, hy⟩
  show φ T y = ψ T y
  have hTr : ‖T‖ < r := by simpa using hT
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * T ∈ ball (0 : ℂ) r := fun s hs => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc s * ‖T‖ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ < r := by rwa [one_mul]
  have hu : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => φ ((s : ℂ) * T) y) (T • f (φ ((s : ℂ) * T) y)) s ∧
        φ ((s : ℂ) * T) y ∈ B := fun s hs' => by
    obtain ⟨⟨_, _, hd⟩, _, hmem, _⟩ := hgood _ (hs s hs') y hy
    exact ⟨hasDerivAt_ray hd, hmem⟩
  have hv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => ψ ((s : ℂ) * T) y) (T • f (ψ ((s : ℂ) * T) y)) s ∧
        ψ ((s : ℂ) * T) y ∈ B := fun s hs' => by
    obtain ⟨_, ⟨_, _, hd⟩, _, hmem⟩ := hgood _ (hs s hs') y hy
    exact ⟨hasDerivAt_ray hd, hmem⟩
  obtain ⟨⟨_, h0φ, _⟩, ⟨_, h0ψ, _⟩, _, _⟩ := hgood 0 (mem_ball_self hr) y hy
  have hlip : LipschitzOnWith (‖T‖₊ * K) (fun x => T • f x) B := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx z hz => ?_
    rw [dist_smul₀]
    calc ‖T‖ * dist (f x) (f z) ≤ ‖T‖ * (K * dist x z) :=
          mul_le_mul_of_nonneg_left (hK.dist_le_mul x hx z hz) (norm_nonneg _)
      _ = ((‖T‖₊ * K : NNReal) : ℝ) * dist x z := by
          rw [NNReal.coe_mul, coe_nnnorm, mul_assoc]
  have heq := ODE_solution_unique_of_mem_Icc_right (v := fun _ x => T • f x) (s := fun _ => B)
    (a := 0) (b := 1) (fun _ _ => hlip)
    (fun s hs => (hu s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (hu s (Ico_subset_Icc_self hs)).1.hasDerivWithinAt)
    (fun s hs => (hu s (Ico_subset_Icc_self hs)).2)
    (fun s hs => (hv s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (hv s (Ico_subset_Icc_self hs)).1.hasDerivWithinAt)
    (fun s hs => (hv s (Ico_subset_Icc_self hs)).2)
    (by simp only [Complex.ofReal_zero, zero_mul]; rw [h0φ, h0ψ])
  simpa using heq (right_mem_Icc.2 zero_le_one)

end PositiveSplitting
