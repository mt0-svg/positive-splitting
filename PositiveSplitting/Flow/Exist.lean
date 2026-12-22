/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Flow.Defs
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Existence of local flows of analytic fields

For `f` analytic at `x₀` on a complex Banach space, on a closed ball around `x₀`: `f` is
differentiable, `‖Df‖ ≤ D`, and `‖f y - f x - Df x (y - x)‖ ≤ K₂ ‖y - x‖²` (`exists_locData`).
For `t` small and `x` near `x₀`, Picard-Lindelöf gives a solution `u` on `[0, 1]` of `u' = t f(u)`,
`u 0 = x`, inside the ball (`exists_sol_mem`); the flow is `φ t x := u 1`. Grönwall's inequality
for approximate trajectories (`gron_flow`) gives the joint continuity of `φ` and its complex
derivative in `t`: `σ ↦ u σ + σ h f(u σ)` solves the equation of `t + h` up to `O(‖h‖²)`
(`approx_sol`, where the complex linearity of `Df` is used), so that
`φ (t + h) x = φ t x + h f(φ t x) + O(‖h‖²)`.
-/

namespace PositiveSplitting

open Filter Topology Metric Set Asymptotics
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Bounds on `f` and its derivative on a closed ball, from analyticity. -/
theorem exists_locData [CompleteSpace E] {f : E → E} {x₀ : E} (hf : AnalyticAt ℂ f x₀) :
    ∃ a D K₂ : ℝ, 0 < a ∧ 0 ≤ D ∧ 0 ≤ K₂ ∧
      (∀ x ∈ closedBall x₀ a, HasFDerivAt f (fderiv ℂ f x) x) ∧
      (∀ x ∈ closedBall x₀ a, ‖fderiv ℂ f x‖ ≤ D) ∧
      (∀ x ∈ closedBall x₀ a, ∀ y ∈ closedBall x₀ a,
        ‖f y - f x - fderiv ℂ f x (y - x)‖ ≤ K₂ * ‖y - x‖ ^ 2) := by
  have h2 : ContDiffAt ℂ 2 f x₀ := hf.contDiffAt
  obtain ⟨K, T, hT, hK⟩ := (h2.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hT hf.eventually_analyticAt)
  have ha : 0 < ε / 2 := half_pos hε
  have hB : closedBall x₀ (ε / 2) ⊆ T ∩ {x | AnalyticAt ℂ f x} :=
    (closedBall_subset_ball (half_lt_self hε)).trans hsub
  have hD : ∀ x ∈ closedBall x₀ (ε / 2), ‖fderiv ℂ f x - fderiv ℂ f x₀‖ ≤ K * (ε / 2) := by
    intro x hx
    refine (hK.norm_sub_le (hB hx).1 (hB (mem_closedBall_self ha.le)).1).trans ?_
    gcongr
    exact mem_closedBall_iff_norm.1 hx
  refine ⟨ε / 2, ‖fderiv ℂ f x₀‖ + K * (ε / 2), K, ha, by positivity, K.2, fun x hx =>
    (hB hx).2.differentiableAt.hasFDerivAt, fun x hx => ?_, fun x hx y hy => ?_⟩
  · exact (norm_le_insert' _ _).trans (by gcongr; exact hD x hx)
  · set S := closedBall x₀ (ε / 2) ∩ closedBall x ‖y - x‖
    have hS : Convex ℝ S := (convex_closedBall _ _).inter (convex_closedBall _ _)
    have hderiv : ∀ z ∈ S, HasFDerivWithinAt (fun z => f z - fderiv ℂ f x z)
        (fderiv ℂ f z - fderiv ℂ f x) S z := fun z hz =>
      (((hB hz.1).2.differentiableAt.hasFDerivAt).sub
        (fderiv ℂ f x).hasFDerivAt).hasFDerivWithinAt
    have hbound : ∀ z ∈ S, ‖fderiv ℂ f z - fderiv ℂ f x‖ ≤ K * ‖y - x‖ := fun z hz =>
      (hK.norm_sub_le (hB hz.1).1 (hB hx).1).trans
        (by gcongr; exact mem_closedBall_iff_norm.1 hz.2)
    have hmv := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound
      ⟨hx, mem_closedBall_self (norm_nonneg _)⟩ ⟨hy, by simp [mem_closedBall, dist_eq_norm]⟩
    calc ‖f y - f x - fderiv ℂ f x (y - x)‖
        = ‖(f y - fderiv ℂ f x y) - (f x - fderiv ℂ f x x)‖ := by
          rw [map_sub]; congr 1; abel
      _ ≤ K * ‖y - x‖ * ‖y - x‖ := hmv
      _ = K * ‖y - x‖ ^ 2 := by ring

/-- Picard-Lindelöf with the solution kept in the closed ball of the hypotheses. -/
theorem exists_sol_mem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {v : ℝ → F → F} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ x : F} {a r L K : ℝ≥0}
    (hv : IsPicardLindelof v t₀ x₀ a r L K) (hx : x ∈ closedBall x₀ r) :
    ∃ α : ℝ → F, α t₀ = x ∧
      (∀ t ∈ Icc tmin tmax, HasDerivWithinAt α (v t (α t)) (Icc tmin tmax) t) ∧
      ∀ t, α t ∈ closedBall x₀ a := by
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hv hx
  refine ⟨α.compProj, by rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀],
    fun t ht => ?_, fun t => α.compProj_mem_closedBall hv.mul_max_le⟩
  apply ODE.hasDerivWithinAt_picard_Icc t₀.2 hv.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hv.mul_max_le)
    x ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hα]
  rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

theorem gronwallBound_le_one {δ ε K x : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hx : x ≤ 1) : gronwallBound δ K ε x ≤ (δ + ε) * Real.exp K := by
  refine (gronwallBound_mono hδ hε hK hx).trans ?_
  rcases hK.eq_or_lt with h | h
  · subst h
    simp [gronwallBound_K0]
  · simp only [gronwallBound_of_K_ne_0 h.ne', mul_one]
    have hpos := Real.exp_pos K
    have h1 : Real.exp K - 1 ≤ K * Real.exp K := by
      have h0 := Real.add_one_le_exp (-K)
      rw [Real.exp_neg] at h0
      have h3 : (-K + 1) * Real.exp K ≤ 1 := by
        calc (-K + 1) * Real.exp K ≤ (Real.exp K)⁻¹ * Real.exp K := by gcongr
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      nlinarith
    have h2 : ε / K * (Real.exp K - 1) ≤ ε * Real.exp K := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h]
      calc ε * (Real.exp K - 1) ≤ ε * (K * Real.exp K) := by gcongr
        _ = ε * Real.exp K * K := by ring
    nlinarith

theorem toIci {g g' : ℝ → E} {σ : ℝ} (hg : HasDerivWithinAt g (g' σ) (Icc 0 1) σ)
    (hσ : σ ∈ Ico (0 : ℝ) 1) : HasDerivWithinAt g (g' σ) (Ici σ) σ :=
  hg.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hσ)

section Flow

variable {f : E → E} {x₀ : E} {a D : ℝ}

/-- Grönwall for two approximate trajectories of `u' = t f(u)` on `[0, 1]`. -/
theorem gron_flow (hD : 0 ≤ D)
    (hlip : ∀ x ∈ closedBall x₀ a, ∀ y ∈ closedBall x₀ a, ‖f y - f x‖ ≤ D * ‖y - x‖) (t : ℂ)
    {α β α' β' : ℝ → E} {εα εβ : ℝ} (hεα : 0 ≤ εα) (hεβ : 0 ≤ εβ)
    (hα : ∀ σ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt α (α' σ) (Icc 0 1) σ)
    (hαb : ∀ σ ∈ Icc (0 : ℝ) 1, ‖α' σ - t • f (α σ)‖ ≤ εα)
    (hαs : ∀ σ ∈ Icc (0 : ℝ) 1, α σ ∈ closedBall x₀ a)
    (hβ : ∀ σ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt β (β' σ) (Icc 0 1) σ)
    (hβb : ∀ σ ∈ Icc (0 : ℝ) 1, ‖β' σ - t • f (β σ)‖ ≤ εβ)
    (hβs : ∀ σ ∈ Icc (0 : ℝ) 1, β σ ∈ closedBall x₀ a) :
    dist (α 1) (β 1) ≤ (dist (α 0) (β 0) + (εα + εβ)) * Real.exp (‖t‖ * D) := by
  have hlipt : LipschitzOnWith (‖t‖₊ * D.toNNReal) (fun x => t • f x) (closedBall x₀ a) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_smul₀, dist_eq_norm, dist_eq_norm, NNReal.coe_mul, coe_nnnorm,
      Real.coe_toNNReal _ hD, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlip y hy x hx) (norm_nonneg _)
  have h := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ x => t • f x)
    (s := fun _ => closedBall x₀ a) (K := ‖t‖₊ * D.toNNReal) (a := 0) (b := 1)
    (fun _ _ => hlipt) (fun σ hσ => (hα σ hσ).continuousWithinAt)
    (fun σ hσ => toIci (hα σ (Ico_subset_Icc_self hσ)) hσ)
    (fun σ hσ => by rw [dist_eq_norm]; exact hαb σ (Ico_subset_Icc_self hσ))
    (fun σ hσ => hαs σ (Ico_subset_Icc_self hσ)) (fun σ hσ => (hβ σ hσ).continuousWithinAt)
    (fun σ hσ => toIci (hβ σ (Ico_subset_Icc_self hσ)) hσ)
    (fun σ hσ => by rw [dist_eq_norm]; exact hβb σ (Ico_subset_Icc_self hσ))
    (fun σ hσ => hβs σ (Ico_subset_Icc_self hσ)) le_rfl 1 (right_mem_Icc.2 zero_le_one)
  have hK : ((‖t‖₊ * D.toNNReal : ℝ≥0) : ℝ) = ‖t‖ * D := by
    rw [NNReal.coe_mul, coe_nnnorm, Real.coe_toNNReal _ hD]
  refine h.trans ?_
  rw [sub_zero, hK]
  exact gronwallBound_le_one dist_nonneg (add_nonneg hεα hεβ) (by positivity) le_rfl

variable {K₂ M ρ : ℝ}

/-- `σ ↦ u σ + σ h f(u σ)` solves the equation of `t + h` up to `O(‖h‖²)`. -/
theorem approx_sol (hD : 0 ≤ D) (hK₂ : 0 ≤ K₂) (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hfd : ∀ x ∈ closedBall x₀ a, HasFDerivAt f (fderiv ℂ f x) x)
    (hDb : ∀ x ∈ closedBall x₀ a, ‖fderiv ℂ f x‖ ≤ D)
    (htay : ∀ x ∈ closedBall x₀ a, ∀ y ∈ closedBall x₀ a,
      ‖f y - f x - fderiv ℂ f x (y - x)‖ ≤ K₂ * ‖y - x‖ ^ 2)
    (hbound : ∀ x ∈ closedBall x₀ a, ‖f x‖ ≤ M) {t h : ℂ} (hth : ‖t + h‖ ≤ ρ)
    (hhM : ‖h‖ * M ≤ a / 2) {α : ℝ → E}
    (hα : ∀ σ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt α (t • f (α σ)) (Icc 0 1) σ)
    (hαs : ∀ σ, α σ ∈ closedBall x₀ (a / 2)) (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun σ : ℝ => α σ + ((σ : ℂ) * h) • f (α σ))
        (t • f (α σ) + (((σ : ℂ) * h) • fderiv ℂ f (α σ) (t • f (α σ)) + h • f (α σ)))
        (Icc 0 1) σ ∧
      ‖(t • f (α σ) + (((σ : ℂ) * h) • fderiv ℂ f (α σ) (t • f (α σ)) + h • f (α σ))) -
          (t + h) • f (α σ + ((σ : ℂ) * h) • f (α σ))‖ ≤ (D * M + ρ * K₂ * M ^ 2) * ‖h‖ ^ 2 ∧
      α σ + ((σ : ℂ) * h) • f (α σ) ∈ closedBall x₀ a := by
  have hha : closedBall x₀ (a / 2) ⊆ closedBall x₀ a :=
    closedBall_subset_closedBall (by linarith [hhM, mul_nonneg (norm_nonneg h) hM])
  set u := α σ with hu
  have hua : u ∈ closedBall x₀ a := hha (hαs σ)
  set P := fderiv ℂ f u with hP
  set w := ((σ : ℂ) * h) • f u with hw
  have hnσ : ‖(σ : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ.1]
    exact hσ.2
  have hfu : ‖f u‖ ≤ M := hbound u hua
  have hwn : ‖w‖ ≤ ‖h‖ * M := by
    calc ‖w‖ = ‖(σ : ℂ)‖ * ‖h‖ * ‖f u‖ := by rw [hw, norm_smul, norm_mul]
      _ ≤ 1 * ‖h‖ * M := by gcongr
      _ = ‖h‖ * M := by ring
  have huw : u + w ∈ closedBall x₀ a := by
    rw [mem_closedBall_iff_norm]
    calc ‖u + w - x₀‖ = ‖(u - x₀) + w‖ := by congr 1; abel
      _ ≤ ‖u - x₀‖ + ‖w‖ := norm_add_le _ _
      _ ≤ a / 2 + a / 2 := add_le_add (mem_closedBall_iff_norm.1 (hαs σ)) (hwn.trans hhM)
      _ = a := by ring
  refine ⟨?_, ?_, huw⟩
  · have hc : HasDerivWithinAt (fun σ : ℝ => (σ : ℂ) * h) h (Icc 0 1) σ := by
      simpa using ((hasDerivAt_id σ).ofReal_comp.mul_const h).hasDerivWithinAt
    have hfα : HasDerivWithinAt (fun σ => f (α σ)) (fderiv ℂ f (α σ) (t • f (α σ)))
        (Icc 0 1) σ :=
      ((hfd u hua).restrictScalars ℝ).comp_hasDerivWithinAt σ (hα σ hσ)
    exact (hα σ hσ).add (hc.smul hfα)
  · have hPw : P w = ((σ : ℂ) * h) • P (f u) := map_smul _ _ _
    have hPt : P (t • f u) = t • P (f u) := map_smul _ _ _
    have key : t • f u + (((σ : ℂ) * h) • P (t • f u) + h • f u) - (t + h) • f (u + w) =
        -(((σ : ℂ) * h * h) • P (f u)) - (t + h) • (f (u + w) - f u - P w) := by
      rw [hPw, hPt]
      module
    have hR : ‖f (u + w) - f u - P w‖ ≤ K₂ * (‖h‖ * M) ^ 2 := by
      have h0 := htay u hua (u + w) huw
      rw [add_sub_cancel_left] at h0
      refine h0.trans ?_
      gcongr
    have hA : ‖((σ : ℂ) * h * h) • P (f u)‖ ≤ D * M * ‖h‖ ^ 2 := by
      calc ‖((σ : ℂ) * h * h) • P (f u)‖ = ‖(σ : ℂ)‖ * ‖h‖ * ‖h‖ * ‖P (f u)‖ := by
            rw [norm_smul, norm_mul, norm_mul]
        _ ≤ 1 * ‖h‖ * ‖h‖ * (D * M) := by
            gcongr
            exact (P.le_opNorm _).trans (mul_le_mul (hDb u hua) hfu (norm_nonneg _) hD)
        _ = D * M * ‖h‖ ^ 2 := by ring
    have hB : ‖(t + h) • (f (u + w) - f u - P w)‖ ≤ ρ * K₂ * M ^ 2 * ‖h‖ ^ 2 := by
      rw [norm_smul]
      calc ‖t + h‖ * ‖f (u + w) - f u - P w‖ ≤ ρ * (K₂ * (‖h‖ * M) ^ 2) :=
            mul_le_mul hth hR (norm_nonneg _) hρ
        _ = ρ * K₂ * M ^ 2 * ‖h‖ ^ 2 := by ring
    rw [key]
    calc ‖-(((σ : ℂ) * h * h) • P (f u)) - (t + h) • (f (u + w) - f u - P w)‖
        ≤ ‖((σ : ℂ) * h * h) • P (f u)‖ + ‖(t + h) • (f (u + w) - f u - P w)‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_neg]
      _ ≤ D * M * ‖h‖ ^ 2 + ρ * K₂ * M ^ 2 * ‖h‖ ^ 2 := add_le_add hA hB
      _ = (D * M + ρ * K₂ * M ^ 2) * ‖h‖ ^ 2 := by ring

end Flow

/-- A field analytic at `x₀` on a complex Banach space has a local flow near `x₀`. -/
theorem exists_isLocalFlow_aux [CompleteSpace E] {f : E → E} {x₀ : E}
    (hf : AnalyticAt ℂ f x₀) : ∃ φ : ℂ → E → E, IsLocalFlow f φ x₀ := by
  obtain ⟨a, D, K₂, ha, hD, hK₂, hfd, hDb, htay⟩ := exists_locData hf
  have hlip : ∀ x ∈ closedBall x₀ a, ∀ y ∈ closedBall x₀ a, ‖f y - f x‖ ≤ D * ‖y - x‖ :=
    fun x hx y hy => (convex_closedBall x₀ a).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hfd z hz).hasFDerivWithinAt) hDb hx hy
  set M := ‖f x₀‖ + D * a with hMdef
  have hM : 0 ≤ M := by positivity
  have hbound : ∀ x ∈ closedBall x₀ a, ‖f x‖ ≤ M := fun x hx => by
    have h1 := hlip x₀ (mem_closedBall_self ha.le) x hx
    have h2 : ‖x - x₀‖ ≤ a := mem_closedBall_iff_norm.1 hx
    calc ‖f x‖ ≤ ‖f x₀‖ + ‖f x - f x₀‖ := norm_le_insert' _ _
      _ ≤ ‖f x₀‖ + D * a := by gcongr; exact h1.trans (by gcongr)
  set ρ := a / (4 * (M + 1)) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρM : ρ * M ≤ a / 4 := by
    rw [hρdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsub : closedBall x₀ (a / 2) ⊆ closedBall x₀ a :=
    closedBall_subset_closedBall (by linarith)
  have hex : ∀ (t : ℂ) (x : E), ∃ α : ℝ → E, ‖t‖ ≤ ρ → x ∈ closedBall x₀ (a / 4) →
      α 0 = x ∧ (∀ σ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt α (t • f (α σ)) (Icc 0 1) σ) ∧
        ∀ σ, α σ ∈ closedBall x₀ (a / 2) := by
    intro t x
    by_cases hgood : ‖t‖ ≤ ρ ∧ x ∈ closedBall x₀ (a / 4)
    · have hPL : IsPicardLindelof (fun _ x => t • f x) (tmin := 0) (tmax := 1)
          ⟨0, left_mem_Icc.2 zero_le_one⟩ x₀ ⟨a / 2, by positivity⟩ ⟨a / 4, by positivity⟩
          ⟨ρ * M, by positivity⟩ (‖t‖₊ * D.toNNReal) := by
        refine IsPicardLindelof.of_time_independent (fun x hx => ?_) ?_ ?_
        · rw [norm_smul]
          exact mul_le_mul hgood.1 (hbound x (hsub hx)) (norm_nonneg _) hρ.le
        · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
          rw [dist_smul₀, dist_eq_norm, dist_eq_norm, NNReal.coe_mul, coe_nnnorm,
            Real.coe_toNNReal _ hD, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hlip y (hsub hy) x (hsub hx)) (norm_nonneg _)
        · show ρ * M * max (1 - 0) (0 - 0) ≤ a / 2 - a / 4
          rw [sub_zero, sub_self, max_eq_left zero_le_one, mul_one]
          linarith
      obtain ⟨α, h0, hd, hm⟩ := exists_sol_mem hPL hgood.2
      exact ⟨α, fun _ _ => ⟨h0, hd, hm⟩⟩
    · exact ⟨fun _ => x, fun h1 h2 => absurd ⟨h1, h2⟩ hgood⟩
  choose sol hsol using hex
  refine ⟨fun t x => sol t x 1, ?_⟩
  have hG : ball (0 : ℂ) ρ ×ˢ ball x₀ (a / 4) ∈ 𝓝 ((0 : ℂ), x₀) :=
    prod_mem_nhds (ball_mem_nhds _ hρ) (ball_mem_nhds _ (by positivity))
  refine Filter.mem_of_superset hG ?_
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  have htρ : ‖t‖ < ρ := by simpa using ht
  have htρ' : ‖t‖ ≤ ρ := htρ.le
  have hy' : dist y x₀ < a / 4 := hy
  obtain ⟨hs0, hsd, hsm⟩ := hsol t y htρ' (ball_subset_closedBall hy)
  show ContinuousAt (fun q : ℂ × E => sol q.1 q.2 1) (t, y) ∧ sol 0 y 1 = y ∧
    HasDerivAt (fun s => sol s y 1) (f (sol t y 1)) t
  refine ⟨?_, ?_, ?_⟩
  · -- joint continuity, Lipschitz near `(t, y)`
    have hrr : 0 < min (ρ - ‖t‖) (a / 4 - dist y x₀) := lt_min (by linarith) (by linarith)
    refine continuousAt_of_locally_lipschitz hrr ((1 + M) * Real.exp (ρ * D)) fun q hq => ?_
    have hq1 : ‖q.1 - t‖ ≤ dist q (t, y) := by
      rw [← dist_eq_norm, Prod.dist_eq]
      exact le_max_left _ _
    have hq2 : dist q.2 y ≤ dist q (t, y) := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    have hqt : ‖q.1‖ ≤ ρ := by
      have h1 : ‖q.1‖ ≤ ‖t‖ + ‖q.1 - t‖ := norm_le_insert' _ _
      linarith [min_le_left (ρ - ‖t‖) (a / 4 - dist y x₀)]
    have hqy : q.2 ∈ closedBall x₀ (a / 4) := by
      rw [mem_closedBall]
      linarith [dist_triangle q.2 y x₀, min_le_right (ρ - ‖t‖) (a / 4 - dist y x₀)]
    obtain ⟨hq0, hqd, hqm⟩ := hsol q.1 q.2 hqt hqy
    have hg := gron_flow hD hlip t (le_refl (0 : ℝ)) (mul_nonneg (norm_nonneg (q.1 - t)) hM)
      hsd (fun σ _ => by simp) (fun σ _ => hsub (hsm σ)) hqd
      (fun σ _ => by
        rw [← sub_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (hbound _ (hsub (hqm σ))) (norm_nonneg _))
      (fun σ _ => hsub (hqm σ))
    rw [hs0, hq0] at hg
    show dist (sol q.1 q.2 1) (sol t y 1) ≤ _
    calc dist (sol q.1 q.2 1) (sol t y 1) = dist (sol t y 1) (sol q.1 q.2 1) := dist_comm _ _
      _ ≤ (dist y q.2 + (0 + ‖q.1 - t‖ * M)) * Real.exp (‖t‖ * D) := hg
      _ ≤ (dist q (t, y) + (0 + dist q (t, y) * M)) * Real.exp (ρ * D) := by
          rw [dist_comm y q.2]
          gcongr
      _ = (1 + M) * Real.exp (ρ * D) * dist q (t, y) := by ring
  · -- at `t = 0` the solution is constant
    obtain ⟨h0, hd0, _⟩ := hsol 0 y (by simpa using hρ.le) (ball_subset_closedBall hy)
    have hc := constant_of_has_deriv_right_zero (f := sol 0 y) (a := 0) (b := 1)
      (fun σ hσ => (hd0 σ hσ).continuousWithinAt)
      (fun σ hσ => by
        simpa using toIci (g' := fun σ => (0 : ℂ) • f (sol 0 y σ))
          (hd0 σ (Ico_subset_Icc_self hσ)) hσ) 1 (right_mem_Icc.2 zero_le_one)
    rw [hc, h0]
  · -- the complex derivative in `t`
    have hδ : 0 < min (ρ - ‖t‖) (a / (2 * (M + 1))) := lt_min (by linarith) (by positivity)
    have hO : (fun h : ℂ => sol (t + h) y 1 - sol t y 1 - h • f (sol t y 1)) =O[𝓝 0]
        (fun h : ℂ => h ^ 2) := by
      refine IsBigO.of_bound ((D * M + ρ * K₂ * M ^ 2) * Real.exp (ρ * D)) ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with h hh
      have hh' : ‖h‖ < min (ρ - ‖t‖) (a / (2 * (M + 1))) := by simpa using hh
      have hth : ‖t + h‖ ≤ ρ := by
        have := norm_add_le t h
        linarith [min_le_left (ρ - ‖t‖) (a / (2 * (M + 1)))]
      have hhM : ‖h‖ * M ≤ a / 2 := by
        have h1 : ‖h‖ < a / (2 * (M + 1)) := lt_of_lt_of_le hh' (min_le_right _ _)
        rw [lt_div_iff₀ (by positivity)] at h1
        nlinarith [norm_nonneg h]
      obtain ⟨hb0, hbd, hbm⟩ := hsol (t + h) y hth (ball_subset_closedBall hy)
      have hap := approx_sol hD hK₂ hM hρ.le hfd hDb htay hbound hth hhM hsd hsm
      have hg := gron_flow hD hlip (t + h) (le_refl (0 : ℝ))
        (by positivity : 0 ≤ (D * M + ρ * K₂ * M ^ 2) * ‖h‖ ^ 2) hbd (fun σ _ => by simp)
        (fun σ _ => hsub (hbm σ)) (fun σ hσ => (hap σ hσ).1) (fun σ hσ => (hap σ hσ).2.1)
        (fun σ hσ => (hap σ hσ).2.2)
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, zero_smul,
        add_zero, hb0, hs0, dist_self, zero_add] at hg
      rw [norm_pow]
      calc ‖sol (t + h) y 1 - sol t y 1 - h • f (sol t y 1)‖
          = dist (sol (t + h) y 1) (sol t y 1 + h • f (sol t y 1)) := by
            rw [dist_eq_norm, sub_sub]
        _ ≤ (D * M + ρ * K₂ * M ^ 2) * ‖h‖ ^ 2 * Real.exp (‖t + h‖ * D) := hg
        _ ≤ (D * M + ρ * K₂ * M ^ 2) * Real.exp (ρ * D) * ‖h‖ ^ 2 := by
            rw [mul_right_comm]
            gcongr
    exact hasDerivAt_iff_isLittleO_nhds_zero.2 (hO.trans_isLittleO (isLittleO_pow_id one_lt_two))

end PositiveSplitting
