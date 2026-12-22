/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Flow.OneFlow
public import PositiveSplitting.Flow.Reverse
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Analytic.ChangeOrigin

@[expose] public section

/-!
# Composites of flows

For fields `f j` smooth on an open `U ∋ x₀` with local flows `Φ j`, and a list `l` of pairs
`(j, c)`, the composite `flowComp Φ x₀ l T` (first pair outermost) satisfies, for every `h` smooth
on `U`, `h (flowComp Φ x₀ l T) = (ρ_T (compElt N l) h) (x₀) + O(T ^ (N + 1))` (`flowComp_asymp`),
where `ρ_T` is the representation `X_j ↦ T • L_j` by Lie derivatives and `compElt N l` is the
product of the truncated exponentials `exp (c X_j)` in reversed order. Elements of `ghighDeg k N`
contribute `O(T ^ (N + 1))` (`rhoT_isBigO_of_mem`). With word reversal, `sector_splitting` gives
the estimate of the split flow against the flow of `∑ j, f j` (`flow_sector_of_mem`).
-/

namespace PositiveSplitting

open Finset Filter Topology Asymptotics
open scoped ContDiff

section Alg

variable {k : ℕ}

/-- The truncated exponential `exp (c X_j)` of the pair `(j, c)`. -/
noncomputable def fac (N : ℕ) (p : Fin k × ℂ) : Alg k := gexpTrunc N (p.2 • gen p.1)

/-- The algebra element of the composite along `l`: the factors in reversed order. -/
noncomputable def compElt (N : ℕ) (l : List (Fin k × ℂ)) : Alg k :=
  (l.reverse.map (fac N)).prod

theorem compElt_nil (N : ℕ) : compElt N ([] : List (Fin k × ℂ)) = 1 := by
  simp [compElt]

theorem compElt_cons (N : ℕ) (p : Fin k × ℂ) (l : List (Fin k × ℂ)) :
    compElt N (p :: l) = compElt N l * fac N p := by
  simp [compElt, List.prod_append]

theorem revL_fac (N : ℕ) (p : Fin k × ℂ) : revL k (fac N p) = fac N p := by
  rw [fac, revL_gexpTrunc, map_smul, revL_gen]

theorem compElt_eq_revL (N : ℕ) (l : List (Fin k × ℂ)) :
    compElt N l = revL k (l.map (fac N)).prod := by
  rw [revL_prod, List.map_map, compElt, List.map_reverse]
  congr 2
  exact List.map_congr_left fun p _ => (revL_fac N p).symm

theorem revL_gexpTrunc_sum (N : ℕ) :
    revL k (gexpTrunc N (∑ j, gen j)) = gexpTrunc N (∑ j, gen j) := by
  rw [revL_gexpTrunc, map_sum]
  simp only [revL_gen]

end Alg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {U : Set E}

/-- Evaluation of a combination of endomorphisms of `smoothSub U`. -/
theorem sum_smul_apply (A : ℕ → Module.End ℂ (smoothSub U)) (a : ℕ → ℂ) (n : ℕ)
    (h : smoothSub U) (y : E) :
    (((∑ m ∈ range n, a m • A m) h : smoothSub U) : E → E) y =
      ∑ m ∈ range n, a m • ((A m h : smoothSub U) : E → E) y := by
  simp [LinearMap.coe_sum, Finset.sum_apply]

theorem rhoT_fac_apply {k : ℕ} (L : Fin k → Module.End ℂ (smoothSub U)) (T : ℂ) (N : ℕ)
    (j : Fin k) (c : ℂ) (h : smoothSub U) (y : E) :
    ((rhoT L T (fac N (j, c)) h : smoothSub U) : E → E) y =
      tay (N + 1) (fun m => ((L j ^ m) h : E → E) y) (c * T) := by
  rw [fac, rhoT_gexpTrunc, sum_smul_apply]
  rfl

theorem rhoT_gexpTrunc_sum {k : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (L : Fin k → Module.End ℂ M) (T : ℂ) (N : ℕ) :
    rhoT L T (gexpTrunc N (∑ j, gen j)) =
      ∑ m ∈ range (N + 1), (((m.factorial : ℂ)⁻¹ * T ^ m)) • (∑ j, L j) ^ m := by
  simp only [gexpTrunc, map_sum, map_smul, map_pow, rhoT_gen, ← Finset.smul_sum, smul_pow,
    smul_smul]

theorem rhoT_isBigO_of_mem {k N : ℕ} (L : Fin k → Module.End ℂ (smoothSub U)) {x : Alg k}
    (hx : x ∈ ghighDeg k N) (h : smoothSub U) (y : E) :
    (fun T => ((rhoT L T x h : smoothSub U) : E → E) y) =O[𝓝 0] (fun T : ℂ => T ^ (N + 1)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    refine IsBigO.of_bound ‖((rhoT L 1 (gword w) h : smoothSub U) : E → E) y‖ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with T hT
    have hT1 : ‖T‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hT).le
    rw [rhoT_gword, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, norm_smul,
      norm_pow, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hT1 hw)
      (norm_nonneg _)
  | zero => exact (isBigO_zero _ _).congr_left fun T => by simp
  | add a b _ _ ha hb => exact (ha.add hb).congr_left fun T => by simp
  | smul c a _ ha => exact (ha.const_smul_left c).congr_left fun T => by simp

variable (hU : IsOpen U)

/-- The Lie derivative along a sum of fields is the sum of the Lie derivatives. -/
theorem lieOp_sum {k : ℕ} {f : Fin k → E → E} (hf : ∀ j, ContDiffOn ℂ ∞ (f j) U)
    (hs : ContDiffOn ℂ ∞ (∑ j, f j) U) : ∑ j, lieOp hU (hf j) = lieOp hU hs := by
  refine LinearMap.ext fun h => Subtype.ext (funext fun x => ?_)
  simp only [LinearMap.coe_sum, Finset.sum_apply, Submodule.coe_sum]
  by_cases hx : x ∈ U
  · simp only [lieOp_apply hU _ _ hx, Finset.sum_apply, map_sum]
  · simp [lieOp, lieD, hx]

/-- The composite of the flows along `l`, the first pair outermost. -/
def flowComp {k : ℕ} (Φ : Fin k → ℂ → E → E) (x₀ : E) (l : List (Fin k × ℂ)) (T : ℂ) : E :=
  l.foldr (fun p x => Φ p.1 (p.2 * T) x) x₀

include hU in
theorem flowComp_asymp {k : ℕ} {f : Fin k → E → E} (hf : ∀ j, ContDiffOn ℂ ∞ (f j) U) {x₀ : E}
    (hx₀ : x₀ ∈ U) {Φ : Fin k → ℂ → E → E} (hΦ : ∀ j, IsLocalFlow (f j) (Φ j) x₀) (N : ℕ)
    (l : List (Fin k × ℂ)) :
    Tendsto (flowComp Φ x₀ l) (𝓝 0) (𝓝 x₀) ∧
      ∀ h : smoothSub U, (fun T => (h : E → E) (flowComp Φ x₀ l T) -
        ((rhoT (fun j => lieOp hU (hf j)) T (compElt N l) h : smoothSub U) : E → E) x₀)
          =O[𝓝 0] (fun T : ℂ => T ^ (N + 1)) := by
  induction l with
  | nil =>
    refine ⟨tendsto_const_nhds, fun h => (isBigO_zero _ _).congr_left fun T => ?_⟩
    simp [flowComp, compElt_nil]
  | cons p l ih =>
    obtain ⟨hlim, hO⟩ := ih
    obtain ⟨j, c⟩ := p
    have hpair : Tendsto (fun T : ℂ => (c * T, flowComp Φ x₀ l T)) (𝓝 0)
        (𝓝 ((0 : ℂ), x₀)) := by
      refine Tendsto.prodMk_nhds ?_ hlim
      have hc : Tendsto (fun T : ℂ => c * T) (𝓝 0) (𝓝 (c * 0)) := tendsto_id.const_mul c
      rw [mul_zero] at hc
      exact hc
    have hcons : ∀ T, flowComp Φ x₀ ((j, c) :: l) T = Φ j (c * T) (flowComp Φ x₀ l T) :=
      fun T => rfl
    refine ⟨?_, fun h => ?_⟩
    · have hc := ((hΦ j).continuousAt.tendsto).comp hpair
      rw [(hΦ j).zero] at hc
      exact hc
    · obtain ⟨C, hC⟩ := oneFlow_taylor hU (hf j) hx₀ (hΦ j) (N + 1) h
      have h1 : (fun T => (h : E → E) (Φ j (c * T) (flowComp Φ x₀ l T)) -
          tay (N + 1) (fun m => ((lieOp hU (hf j) ^ m) h : E → E) (flowComp Φ x₀ l T)) (c * T))
            =O[𝓝 0] (fun T : ℂ => T ^ (N + 1)) := by
        refine IsBigO.of_bound (C * ‖c‖ ^ (N + 1)) ?_
        filter_upwards [hpair.eventually hC] with T hT
        refine hT.trans (le_of_eq ?_)
        simp only [norm_mul, norm_pow, mul_pow]
        ring
      have h2 : ∀ m ∈ range (N + 1), (fun T => (((m.factorial : ℂ)⁻¹ * (c * T) ^ m)) •
          (((lieOp hU (hf j) ^ m) h : E → E) (flowComp Φ x₀ l T) -
            ((rhoT (fun j => lieOp hU (hf j)) T (compElt N l) ((lieOp hU (hf j) ^ m) h) :
              smoothSub U) : E → E) x₀)) =O[𝓝 0] (fun T : ℂ => T ^ (N + 1)) := by
        intro m _
        have ha : (fun T : ℂ => ((m.factorial : ℂ)⁻¹ * (c * T) ^ m)) =O[𝓝 0]
            (fun _ => (1 : ℂ)) :=
          ((continuous_const.mul ((continuous_const.mul continuous_id).pow m)).tendsto
            (0 : ℂ)).isBigO_one ℂ
        simpa using ha.smul (hO ((lieOp hU (hf j) ^ m) h))
      refine (h1.add (IsBigO.fun_sum h2)).congr_left fun T => ?_
      have hR : rhoT (fun j => lieOp hU (hf j)) T (compElt N ((j, c) :: l)) =
          ∑ m ∈ range (N + 1), (((m.factorial : ℂ)⁻¹ * (c * T) ^ m)) •
            (rhoT (fun j => lieOp hU (hf j)) T (compElt N l) * lieOp hU (hf j) ^ m) := by
        rw [compElt_cons, map_mul, fac, rhoT_gexpTrunc, Finset.mul_sum]
        simp only [mul_smul_comm]
      rw [hcons, hR, sum_smul_apply, tay]
      simp only [Module.End.mul_apply, smul_sub, sum_sub_distrib]
      abel

/-- The estimate of `flow_sector_splitting` for coefficients satisfying the conclusion of
`sector_splitting`. -/
theorem flow_sector_of_mem [CompleteSpace E] {k N s : ℕ} (a : Fin s → Fin k → ℂ)
    (hmem : (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N)
    (x₀ : E) (f : Fin k → E → E) (Φ : Fin k → ℂ → E → E) (Ψ : ℂ → E → E)
    (hfa : ∀ j, AnalyticAt ℂ (f j) x₀) (hΦ : ∀ j, IsLocalFlow (f j) (Φ j) x₀)
    (hΨ : IsLocalFlow (∑ j, f j) Ψ x₀) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ T : ℂ, ‖T‖ < δ → ‖Ψ T x₀ - splitFlow Φ a T x₀‖ ≤ C * ‖T‖ ^ (N + 1) := by
  obtain ⟨U, hUsub, hU, hx₀⟩ : ∃ U : Set E, (∀ x ∈ U, ∀ j, AnalyticAt ℂ (f j) x) ∧ IsOpen U ∧
      x₀ ∈ U :=
    eventually_nhds_iff.1 (eventually_all.2 fun j => (hfa j).eventually_analyticAt)
  have hf : ∀ j, ContDiffOn ℂ ∞ (f j) U := fun j x hx =>
    (hUsub x hx j).contDiffAt.contDiffWithinAt
  have hs : ContDiffOn ℂ ∞ (∑ j, f j) U := by
    have hsum := ContDiffOn.sum (s := Finset.univ) fun j _ => hf j
    convert hsum using 1
    funext x
    simp [Finset.sum_apply]
  let hid : smoothSub U := ⟨id, contDiffOn_id⟩
  set L := fun j => lieOp hU (hf j) with hL
  set la := (List.finRange s).flatMap fun i => (List.finRange k).map fun j => (j, a i j)
    with hla
  -- the split side
  have hsplit := (flowComp_asymp hU hf hx₀ hΦ N la).2 hid
  -- the difference of the algebra elements
  have hprod : (la.map (fac N)).prod = (List.ofFn fun i => block N (a i)).prod := by
    rw [hla, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map, List.ofFn_eq_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [block, List.ofFn_eq_map]
    simp only [Function.comp_apply, List.map_map]
    rfl
  have hdiff : compElt N la - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N := by
    rw [compElt_eq_revL, hprod, ← revL_gexpTrunc_sum, ← map_sub]
    exact revL_mem_ghighDeg N hmem
  have hhigh := rhoT_isBigO_of_mem L hdiff hid x₀
  -- the exact side
  obtain ⟨C, hC⟩ := oneFlow_taylor hU hs hx₀ hΨ (N + 1) hid
  have hpair : Tendsto (fun T : ℂ => (T, x₀)) (𝓝 0) (𝓝 ((0 : ℂ), x₀)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hexact : (fun T => Ψ T x₀ -
      ((rhoT L T (gexpTrunc N (∑ j, gen j)) hid : smoothSub U) : E → E) x₀)
        =O[𝓝 0] (fun T : ℂ => T ^ (N + 1)) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [hpair.eventually hC] with T hT
    rw [rhoT_gexpTrunc_sum, hL, lieOp_sum hU hf hs, sum_smul_apply, norm_pow]
    exact hT
  have htot := (hexact.sub hhigh).sub hsplit
  obtain ⟨K, hK⟩ := htot.bound
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hK
  refine ⟨K, δ, hδ, fun T hT => ?_⟩
  have hT' := hball (show dist T 0 < δ by simpa using hT)
  rw [norm_pow] at hT'
  refine le_of_eq_of_le ?_ hT'
  congr 1
  rw [map_sub, LinearMap.sub_apply, Submodule.coe_sub, Pi.sub_apply]
  show Ψ T x₀ - flowComp Φ x₀ la T = _
  abel

end PositiveSplitting
