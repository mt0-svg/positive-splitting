/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# The statements

The theorems of the paper, with `sorry` proofs: Comparator checks them against
`PositiveSplitting.Solution` (`config.json`). Nothing imports this module, and its warnings
`declaration uses sorry` are expected.

The identities in the free algebra:

1. `positive_splitting`: products of exponentials
   `exp(a_1 X_0) exp(b_1 X_1) ... exp(a_s X_0) exp(b_s X_1)`, all coefficients of positive real
   part, equal to `exp(X_0 + X_1)` up to terms of degree above `N`, in the free algebra over `ℂ`
   on two letters, each exponential cut after degree `N`.
2. `sector_splitting`: the same for `k` letters, blocks
   `exp(a_{i,1} X_1) ... exp(a_{i,k} X_k)`, every coefficient in the sector
   `Re a > 0, |Im a| ≤ ε Re a`.

The estimates on flows:

* `IsLocalFlow f φ x₀`: near `(0, x₀)`, `φ` is continuous in `(t, x)`, `φ 0 x = x` and
  `∂_t φ t x = f (φ t x)`, complex time.
* `splitFlow Φ a T x₀`: the composite `e^{a_{1,1} T f_1} ⋯ e^{a_{s,k} T f_k} x₀` of Definition
  1.5 of arXiv 2407.02127, flows applied right to left (the last factor acts first on `x₀`).
* `flow_sector_splitting`: for every `k`, `N` and sector, one coefficient array `a` that is a
  splitting method of order `N` for all analytic fields on all complex Banach spaces.
* `flow_positive_splitting`: Definition 1.5 for two fields, coefficients of positive real
  part, in its exact form `e^{α_1 T f_0} e^{β_1 T f_1} ⋯ e^{α_s T f_0} e^{β_s T f_1} x₀`.
* `IsLocalFlow.unique`: two local flows of a field analytic at `x₀` agree near `(0, x₀)`.
* `exists_isLocalFlow`: a field analytic at `x₀` on a complex Banach space has a local flow
  near `x₀` (the hypotheses of the two splitting theorems can be met).
-/

namespace PositiveSplitting

abbrev A := FreeAlgebra ℂ (Fin 2)
noncomputable def X (j : Fin 2) : A := FreeAlgebra.ι ℂ j
noncomputable def word (w : List (Fin 2)) : A := (w.map X).prod
noncomputable def highDeg (N : ℕ) : Submodule ℂ A :=
  Submodule.span ℂ {x | ∃ w : List (Fin 2), N < w.length ∧ x = word w}
noncomputable def expTrunc (N : ℕ) (x : A) : A :=
  ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℂ)⁻¹) • x ^ k
theorem positive_splitting (N : ℕ) :
    ∃ (s : ℕ) (a b : Fin s → ℂ), (∀ i, 0 < (a i).re ∧ 0 < (b i).re) ∧
      (List.ofFn fun i => expTrunc N (a i • X 0) * expTrunc N (b i • X 1)).prod
        - expTrunc N (X 0 + X 1) ∈ highDeg N := by
  sorry

abbrev Alg (k : ℕ) := FreeAlgebra ℂ (Fin k)
noncomputable def gen {k : ℕ} (j : Fin k) : Alg k := FreeAlgebra.ι ℂ j
noncomputable def gword {k : ℕ} (w : List (Fin k)) : Alg k := (w.map gen).prod
noncomputable def ghighDeg (k N : ℕ) : Submodule ℂ (Alg k) :=
  Submodule.span ℂ {x | ∃ w : List (Fin k), N < w.length ∧ x = gword w}
noncomputable def gexpTrunc {k : ℕ} (N : ℕ) (x : Alg k) : Alg k :=
  ∑ n ∈ Finset.range (N + 1), ((n.factorial : ℂ)⁻¹) • x ^ n
noncomputable def block {k : ℕ} (N : ℕ) (c : Fin k → ℂ) : Alg k :=
  (List.ofFn fun j => gexpTrunc N (c j • gen j)).prod
theorem sector_splitting (k N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N := by
  sorry

end PositiveSplitting

open Filter Topology

namespace PositiveSplitting

universe u

/-- `φ` is a local flow of `f` near `x₀`, in complex time. -/
def IsLocalFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → E)
    (φ : ℂ → E → E) (x₀ : E) : Prop :=
  ∀ᶠ p : ℂ × E in 𝓝 ((0 : ℂ), x₀),
    ContinuousAt (fun q : ℂ × E => φ q.1 q.2) p ∧ φ 0 p.2 = p.2 ∧
      HasDerivAt (fun t => φ t p.2) (f (φ p.1 p.2)) p.1

/-- The composite `e^{a_{1,1} T f_1} ⋯ e^{a_{s,k} T f_k} x₀` of Definition 1.5 of
arXiv 2407.02127: flows applied right to left. -/
def splitFlow {E : Type*} {k s : ℕ} (Φ : Fin k → ℂ → E → E) (a : Fin s → Fin k → ℂ) (T : ℂ)
    (x₀ : E) : E :=
  ((List.finRange s).flatMap fun i => (List.finRange k).map fun j => (j, a i j)).foldr
    (fun p x => Φ p.1 (p.2 * T) x) x₀

theorem flow_sector_splitting (k N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (x₀ : E)
        (f : Fin k → E → E) (Φ : Fin k → ℂ → E → E) (Ψ : ℂ → E → E),
        (∀ j, AnalyticAt ℂ (f j) x₀) → (∀ j, IsLocalFlow (f j) (Φ j) x₀) →
        IsLocalFlow (∑ j, f j) Ψ x₀ →
        ∃ C δ : ℝ, 0 < δ ∧ ∀ T : ℂ, ‖T‖ < δ →
          ‖Ψ T x₀ - splitFlow Φ a T x₀‖ ≤ C * ‖T‖ ^ (N + 1) := by
  sorry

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
  sorry

/-- Two local flows of a field analytic at `x₀` agree near `(0, x₀)`. -/
theorem IsLocalFlow.unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → E}
    {φ ψ : ℂ → E → E} {x₀ : E} (hf : AnalyticAt ℂ f x₀) (hφ : IsLocalFlow f φ x₀)
    (hψ : IsLocalFlow f ψ x₀) : ∀ᶠ p : ℂ × E in 𝓝 ((0 : ℂ), x₀), φ p.1 p.2 = ψ p.1 p.2 := by
  sorry

/-- A field analytic at `x₀` on a complex Banach space has a local flow near `x₀`. -/
theorem exists_isLocalFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : E → E} {x₀ : E} (hf : AnalyticAt ℂ f x₀) : ∃ φ : ℂ → E → E, IsLocalFlow f φ x₀ := by
  sorry

end PositiveSplitting
