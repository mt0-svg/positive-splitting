/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.M1.Zig
public import PositiveSplitting.Stages.M1.Defs

@[expose] public section

/-!
# Lemma 6.6, part (a) of the proof: the zigzag of a slope sequence

For `N` cells `[k/N, (k+1)/N]` and slopes `σ k` (`|σ k| ≤ 1`), each cell gets the zigzag of
`M1.Zig` with `τ = (1 + σ k)/2`: switch `i` of the profile is in cell `i / 4`, at the relative
position `zw (i % 4) τ` (`za, zb, zc, 1`). `Dc p N σ` are the constraints `g(1)`, `∫ g`, `∫ t g`
of the piecewise affine function with slopes `σ` starting at `0`, written with the closed-form
polynomials `cpsi` of `M1.Defs` (`Dc p N σ = Σ_k σ_k (Ω_p((k+1)/N) - Ω_p(k/N))`,
`Ω = (x, x - x²/2, x/2 - x³/6)`). `sig1`, `sig2` are the slopes of the hats `b1` (height `1/2`)
and `b2` (heights `±1/4` on the halves) on `N = 4K` cells.
-/

namespace PositiveSplitting.M1

/-- The relative position of switch `r = 0, 1, 2, 3` of a cell with parameter `τ`. -/
noncomputable def zw (r : ℕ) (τ : ℝ) : ℝ :=
  if r = 0 then za τ else if r = 1 then zb τ else if r = 2 then zc τ else 1

/-- Switch `i` of the zigzag of the slopes `σ` on `N` cells. -/
noncomputable def zs (N : ℕ) (σ : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((i / 4 : ℕ) : ℝ) / N + zw (i % 4) ((1 + σ (i / 4)) / 2) / N

/-- The `4 N` switches of the zigzag. -/
noncomputable def zsf (N : ℕ) (σ : ℕ → ℝ) : Fin (4 * N) → ℝ := fun i => zs N σ i

/-- The closed-form constraint polynomials: `F_p = cpsi p 0 - c_p Σ_i (-1)^i cpsi p (s_i)`. -/
noncomputable def cpsi (p : Fin 3) (x : ℝ) : ℝ :=
  ![1 - x, (1 - x) ^ 2 / 2, (1 - x ^ 3) / 3 - x * (1 - x ^ 2) / 2] p

/-- The constraints of the piecewise affine function with slopes `σ` on `N` cells. -/
noncomputable def Dc (p : Fin 3) (N : ℕ) (σ : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, σ k * (cpsi p ((k : ℝ) / N) - cpsi p (((k : ℝ) + 1) / N))

/-- The slopes of the hat `b1`: `+1` on the first half, `-1` on the second. -/
noncomputable def sig1 (K : ℕ) (k : ℕ) : ℝ := if k < 2 * K then 1 else -1

/-- The slopes of `b2`: `+1, -1, -1, +1` on the four quarters. -/
noncomputable def sig2 (K : ℕ) (k : ℕ) : ℝ := if k < K then 1 else if k < 3 * K then -1 else 1

end PositiveSplitting.M1
