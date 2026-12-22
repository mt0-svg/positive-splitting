/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Flow.Composite
public import PositiveSplitting.Flow.Unique
public import PositiveSplitting.Flow.Exist

@[expose] public section

/-!
# The flow statements

The four theorems of `PositiveSplitting.Challenge`, with the
definitions of `PositiveSplitting.Flow.Defs` (copied verbatim from the statement file).
`flow_sector_splitting`: the coefficients of `sector_splitting` and `flow_sector_of_mem`.
`flow_positive_splitting`: the case `k = 2`, `ε = 1`, the split flow written as a list of maps.
`IsLocalFlow.unique` and `exists_isLocalFlow`: from `Flow.Unique` and `Flow.Exist`.
-/

open Filter Topology

namespace PositiveSplitting

universe u

/-- For every number `k` of fields, order `N` and sector `|Im a| ≤ ε Re a`, one coefficient array
`a` is a splitting method of order `N` for all analytic fields on all complex Banach spaces. -/
theorem flow_sector_splitting (k N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (x₀ : E)
        (f : Fin k → E → E) (Φ : Fin k → ℂ → E → E) (Ψ : ℂ → E → E),
        (∀ j, AnalyticAt ℂ (f j) x₀) → (∀ j, IsLocalFlow (f j) (Φ j) x₀) →
        IsLocalFlow (∑ j, f j) Ψ x₀ →
        ∃ C δ : ℝ, 0 < δ ∧ ∀ T : ℂ, ‖T‖ < δ →
          ‖Ψ T x₀ - splitFlow Φ a T x₀‖ ≤ C * ‖T‖ ^ (N + 1) := by
  obtain ⟨s, a, ha, hmem⟩ := sector_splitting k N ε hε
  exact ⟨s, a, ha, fun E _ _ _ x₀ f Φ Ψ hf hΦ hΨ => flow_sector_of_mem a hmem x₀ f Φ Ψ hf hΦ hΨ⟩

/-- Definition 1.5 of arXiv 2407.02127 with coefficients of positive real part: the composite
`e^{α_1 T f_0} e^{β_1 T f_1} ⋯ e^{α_s T f_0} e^{β_s T f_1} x₀` (the last factor acts first)
agrees with `e^{T (f_0 + f_1)} x₀` up to `O(T^{N+1})`. -/
theorem flow_positive_splitting (N : ℕ) :
    ∃ (s : ℕ) (α β : Fin s → ℂ), (∀ i, 0 < (α i).re ∧ 0 < (β i).re) ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (x₀ : E)
        (f₀ f₁ : E → E) (Φ₀ Φ₁ Ψ : ℂ → E → E),
        AnalyticAt ℂ f₀ x₀ → AnalyticAt ℂ f₁ x₀ → IsLocalFlow f₀ Φ₀ x₀ → IsLocalFlow f₁ Φ₁ x₀ →
        IsLocalFlow (f₀ + f₁) Ψ x₀ →
        ∃ C δ : ℝ, 0 < δ ∧ ∀ T : ℂ, ‖T‖ < δ →
          ‖Ψ T x₀ - ((List.finRange s).flatMap fun i => [Φ₀ (α i * T), Φ₁ (β i * T)]).foldr
            (fun g x => g x) x₀‖ ≤ C * ‖T‖ ^ (N + 1) := by
  obtain ⟨s, a, ha, hmem⟩ := sector_splitting 2 N 1 one_pos
  refine ⟨s, fun i => a i 0, fun i => a i 1, fun i => ⟨(ha i 0).1, (ha i 1).1⟩, ?_⟩
  intro E _ _ _ x₀ f₀ f₁ Φ₀ Φ₁ Ψ hf₀ hf₁ hΦ₀ hΦ₁ hΨ
  have hsum : (∑ j, ![f₀, f₁] j) = f₀ + f₁ := by
    simp [Fin.sum_univ_two]
  obtain ⟨C, δ, hδ, hb⟩ := flow_sector_of_mem a hmem x₀ ![f₀, f₁] ![Φ₀, Φ₁] Ψ
    (Fin.forall_fin_two.2 ⟨hf₀, hf₁⟩) (Fin.forall_fin_two.2 ⟨hΦ₀, hΦ₁⟩)
    (by rw [hsum]; exact hΨ)
  refine ⟨C, δ, hδ, fun T hT => ?_⟩
  have hlist : ((List.finRange s).flatMap fun i => [Φ₀ (a i 0 * T), Φ₁ (a i 1 * T)]) =
      ((List.finRange s).flatMap fun i => (List.finRange 2).map fun j => (j, a i j)).map
        (fun p => ![Φ₀, Φ₁] p.1 (p.2 * T)) := by
    rw [List.map_flatMap]
    congr 1
  have hsplit : splitFlow ![Φ₀, Φ₁] a T x₀ =
      ((List.finRange s).flatMap fun i => [Φ₀ (a i 0 * T), Φ₁ (a i 1 * T)]).foldr
        (fun g x => g x) x₀ := by
    rw [hlist, List.foldr_map]
    rfl
  have h := hb T hT
  rwa [hsplit] at h

/-- Two local flows of a field analytic at `x₀` agree near `(0, x₀)`. -/
theorem IsLocalFlow.unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → E}
    {φ ψ : ℂ → E → E} {x₀ : E} (hf : AnalyticAt ℂ f x₀) (hφ : IsLocalFlow f φ x₀)
    (hψ : IsLocalFlow f ψ x₀) : ∀ᶠ p : ℂ × E in 𝓝 ((0 : ℂ), x₀), φ p.1 p.2 = ψ p.1 p.2 :=
  IsLocalFlow.unique_of_analyticAt hf hφ hψ

/-- A field analytic at `x₀` on a complex Banach space has a local flow near `x₀`. -/
theorem exists_isLocalFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : E → E} {x₀ : E} (hf : AnalyticAt ℂ f x₀) : ∃ φ : ℂ → E → E, IsLocalFlow f φ x₀ :=
  exists_isLocalFlow_aux hf

end PositiveSplitting
