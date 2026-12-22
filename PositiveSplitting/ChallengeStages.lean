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
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

@[expose] public section

/-!
# The statements on the number of stages

The statements of `config-stages.json`, with `sorry` proofs. Nothing imports this module;
the proofs prove the same names in `PositiveSplitting.Stages.Main`.

The definitions `Alg`, `gen`, `gword`, `ghighDeg`, `gexpTrunc`, `block` are copied word for word
from `PositiveSplitting.Challenge`. A method with `s` stages and coefficients `a i j` has order `N`
when `(List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N`.

1. `sector_iff_arg`: the sector `0 < Re z, |Im z| ≤ tan θ Re z` is the set of nonzero `z`
   with `|arg z| ≤ θ`.
2. `stages_lower`, `stages_lower_arg`: a method of order `N ≥ 3` on `k ≥ 2` letters with
   every coefficient in the sector of half-angle `θ` has at least `1 / (2 sin θ)` stages.
3. `stages_upper`, `stages_upper_eps`: order 3 methods on two letters with `82 n` stages in
   the sector of slope `1.536129812 / (82 n)`, and with at most `1.536129812 / ε + 246` stages in
   the sector of slope `ε`.
4. `stages_lower_two`, `stages_liminf_two`: the lower bound with the constant `1.29713`.
5. `stages_upper_lim`: the upper constant `1.436745` for small angles at order 3.
6. `stages_liminf_two_arg`, `stages_upper_every_arg`, `stages_upper_lim_arg`: the angle
   forms of `stages_liminf_two`, `stages_upper_every`, `stages_upper_lim`, with `|arg a| ≤ θ` in place of the slope.
7. `integral_sq_le_of_moments`, `integral_sq_attained`: Lemma 6.6, a 1-Lipschitz `g`
   vanishing at `0` and `1` with `∫₀¹ g = 0` and `∫₀¹ t g = 0` has `∫₀¹ g² ≤ (3√2 - 4)/24`, with
   equality for the three-switch profile; `stages_liminf_kappa`, `stages_liminf_kappa_arg`:
   the lower bound with the constant `1/√(6√2 - 8)`, in the slope and in the angle form.
8. `stages_upper_kappa`, `stages_upper_kappa_arg`, `stages_kappa_arg`: the upper constant
   `κ = 1/√(6√2 - 8)` for small slopes and small angles at order 3, and the two-sided form
   `θ s_1(3, θ) → κ`.
-/

namespace PositiveSplitting

abbrev Alg (k : ℕ) := FreeAlgebra ℂ (Fin k)
noncomputable def gen {k : ℕ} (j : Fin k) : Alg k := FreeAlgebra.ι ℂ j
noncomputable def gword {k : ℕ} (w : List (Fin k)) : Alg k := (w.map gen).prod
noncomputable def ghighDeg (k N : ℕ) : Submodule ℂ (Alg k) :=
  Submodule.span ℂ {x | ∃ w : List (Fin k), N < w.length ∧ x = gword w}
noncomputable def gexpTrunc {k : ℕ} (N : ℕ) (x : Alg k) : Alg k :=
  ∑ n ∈ Finset.range (N + 1), ((n.factorial : ℂ)⁻¹) • x ^ n
noncomputable def block {k : ℕ} (N : ℕ) (c : Fin k → ℂ) : Alg k :=
  (List.ofFn fun j => gexpTrunc N (c j • gen j)).prod

theorem sector_iff_arg (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ < Real.pi / 2) (z : ℂ) :
    (z ≠ 0 ∧ |Complex.arg z| ≤ θ) ↔ (0 < z.re ∧ |z.im| ≤ Real.tan θ * z.re) := by
  sorry

theorem stages_lower (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (ε : ℝ) (hε : 0 < ε) (s : ℕ)
    (a : Fin s → Fin k → ℂ) (ha : ∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re)
    (horder : (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N) :
    Real.sqrt (1 + ε ^ 2) / (2 * ε) ≤ s := by
  sorry

theorem stages_lower_arg (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (θ : ℝ) (hθ : 0 < θ)
    (hθ' : θ < Real.pi / 2) (s : ℕ) (a : Fin s → Fin k → ℂ)
    (ha : ∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ)
    (horder : (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N) :
    1 / (2 * Real.sin θ) ≤ s := by
  sorry

theorem stages_upper (n : ℕ) (hn : 3 ≤ n) :
    ∃ a : Fin (82 * n) → Fin 2 → ℂ,
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ 1536129812 / 10 ^ 9 / (82 * n) * (a i j).re) ∧
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 := by
  sorry

theorem stages_upper_eps (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : ℕ) (a : Fin s → Fin 2 → ℂ), (s : ℝ) ≤ 1536129812 / 10 ^ 9 / ε + 246 ∧
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 := by
  sorry

/-- For every number `k` of letters and every order `N`, methods of order `N` with every
coefficient in the sector of slope `ε` and at most `C (1 + 1 / ε)` stages. -/
theorem stages_upper_every (k N : ℕ) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∃ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (s : ℝ) ≤ C * (1 + 1 / ε) ∧
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N := by
  sorry

/-- A method of order `N ≥ 3` on `k ≥ 2` letters with every coefficient in the sector of
slope `ε` has at least `1/2 + 1.29713 (1 - 13.2727 K ε - 4.1144 ε^2) / (K ε)` stages,
`K = ε + √(1 + ε^2)`. -/
theorem stages_lower_two (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (ε : ℝ) (hε : 0 < ε) (s : ℕ)
    (a : Fin s → Fin k → ℂ) (ha : ∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re)
    (horder : (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N) :
    1 / 2 + 129713 / 100000 * (1 - 132727 / 10000 * (ε + Real.sqrt (1 + ε ^ 2)) * ε
      - 41144 / 10000 * ε ^ 2) / ((ε + Real.sqrt (1 + ε ^ 2)) * ε) ≤ s := by
  sorry

/-- Lower limit form: `liminf ε s(N, ε) ≥ 1.29713`. -/
theorem stages_liminf_two (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) →
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N →
      (129713 / 100000 - δ) / ε ≤ s := by
  sorry

/-- For small angles, order 3 methods on two letters with at most `(1.436745 + δ)/ε` stages
and every coefficient in the sector of slope `ε`: `limsup ε s(3, ε) ≤ 1.436745`. -/
theorem stages_upper_lim (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ (s : ℕ) (a : Fin s → Fin 2 → ℂ),
      (s : ℝ) ≤ (1436745 / 1000000 + δ) / ε ∧
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 := by
  sorry

/-- Angle form of `stages_liminf_two`: `liminf θ s(N, θ) ≥ 1.29713`. -/
theorem stages_liminf_two_arg (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (δ : ℝ) (hδ : 0 < δ) :
    ∃ θ₀ > 0, ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∀ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) →
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N →
      (129713 / 100000 - δ) / θ ≤ s := by
  sorry

/-- Angle form of `stages_upper_every`: methods of order `N` on `k` letters with every coefficient of
argument at most `θ` and at most `C / θ` stages. -/
theorem stages_upper_every_arg (k N : ℕ) :
    ∃ C : ℝ, ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 → ∃ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (s : ℝ) ≤ C / θ ∧
      (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) ∧
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N := by
  sorry

/-- Angle form of `stages_upper_lim`: `limsup θ s(3, θ) ≤ 1.436745`. -/
theorem stages_upper_lim_arg (δ : ℝ) (hδ : 0 < δ) :
    ∃ θ₀ > 0, ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ (s : ℕ) (a : Fin s → Fin 2 → ℂ),
      (s : ℝ) ≤ (1436745 / 1000000 + δ) / θ ∧
      (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) ∧
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 := by
  sorry

/-- Lemma 6.6: `∫₀¹ g² ≤ (3√2 - 4)/24` for 1-Lipschitz `g` with `g 0 = g 1 = 0`, `∫₀¹ g = 0`,
`∫₀¹ t g = 0`. -/
theorem integral_sq_le_of_moments (g : ℝ → ℝ) (hg : LipschitzWith 1 g) (h0 : g 0 = 0) (h1 : g 1 = 0)
    (hm0 : ∫ t in (0 : ℝ)..1, g t = 0) (hm1 : ∫ t in (0 : ℝ)..1, t * g t = 0) :
    ∫ t in (0 : ℝ)..1, g t ^ 2 ≤ (3 * Real.sqrt 2 - 4) / 24 := by
  sorry

/-- Lemma 6.6 is sharp: the bound is attained. -/
theorem integral_sq_attained :
    ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧ g 0 = 0 ∧ g 1 = 0 ∧
      ∫ t in (0 : ℝ)..1, g t = 0 ∧ ∫ t in (0 : ℝ)..1, t * g t = 0 ∧
      ∫ t in (0 : ℝ)..1, g t ^ 2 = (3 * Real.sqrt 2 - 4) / 24 := by
  sorry

/-- Theorem 6.7: `liminf ε s(N, ε) ≥ κ = 1/√(6√2 - 8)`. -/
theorem stages_liminf_kappa (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) →
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N →
      (1 / Real.sqrt (6 * Real.sqrt 2 - 8) - δ) / ε ≤ s := by
  sorry

/-- Theorem 1.1(ii), the angle form of Theorem 6.7: `liminf θ s(N, θ) ≥ κ = 1/√(6√2 - 8)`. -/
theorem stages_liminf_kappa_arg (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (δ : ℝ) (hδ : 0 < δ) :
    ∃ θ₀ > 0, ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∀ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) →
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N →
      (1 / Real.sqrt (6 * Real.sqrt 2 - 8) - δ) / θ ≤ s := by
  sorry

/-- Theorem 9.1: `limsup ε s(3, ε) ≤ κ = 1/√(6√2 - 8)`. -/
theorem stages_upper_kappa (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ (s : ℕ) (a : Fin s → Fin 2 → ℂ),
      (s : ℝ) ≤ (1 / Real.sqrt (6 * Real.sqrt 2 - 8) + δ) / ε ∧
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 := by
  sorry

/-- Angle form of `stages_upper_kappa`: `limsup θ s(3, θ) ≤ κ`. -/
theorem stages_upper_kappa_arg (δ : ℝ) (hδ : 0 < δ) :
    ∃ θ₀ > 0, ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ (s : ℕ) (a : Fin s → Fin 2 → ℂ),
      (s : ℝ) ≤ (1 / Real.sqrt (6 * Real.sqrt 2 - 8) + δ) / θ ∧
      (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) ∧
      (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 := by
  sorry

/-- Theorem 1.1(iv) (`θ s_1(3, θ) → κ = 1/√(6√2 - 8)`): for small `θ`, some
method of order 3 on two letters with every coefficient nonzero and `|arg| ≤ θ` has at most
`(κ + δ)/θ` stages, and every such method has at least `(κ - δ)/θ` stages. -/
theorem stages_kappa_arg (δ : ℝ) (hδ : 0 < δ) :
    ∃ θ₀ > 0, ∀ θ : ℝ, 0 < θ → θ < θ₀ →
      (∃ (s : ℕ) (a : Fin s → Fin 2 → ℂ),
        (s : ℝ) ≤ (1 / Real.sqrt (6 * Real.sqrt 2 - 8) + δ) / θ ∧
        (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) ∧
        (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3) ∧
      ∀ (s : ℕ) (a : Fin s → Fin 2 → ℂ),
        (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) →
        (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 →
        (1 / Real.sqrt (6 * Real.sqrt 2 - 8) - δ) / θ ≤ s := by
  sorry

end PositiveSplitting
