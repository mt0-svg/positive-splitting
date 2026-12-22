/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.M1.Density
public import PositiveSplitting.Stages.M1.Attain
public import PositiveSplitting.Stages.M1.L2mCore

@[expose] public section

/-!
# Lemma 6.6 and Theorem 6.7

What `PositiveSplitting.Stages.Main` uses for Lemma 6.6 and Theorem 6.7 of the paper:

* `m1_bound` (Lemma 6.6, module `Density`): the proof of the paper, by the density of
  feasible bang-bang profiles (`Density`), a maximiser with finitely many switches (`Max`),
  Lagrange multipliers (`B3`), the arcs (`Seq`, `Arcs`) and the profiles with three and four
  switches (`Small`);
* `m1_attained` (module `Attain`): the three-switch profile;
* `stages_liminf_kappa_main`: the proof of Theorem 6.1(ii) with Lemma 6.6 in place of the Rayleigh bound
  (`L2mFun`, `L2mCore`), at `κ = 1/√(6√2 - 8)`.
-/

namespace PositiveSplitting.M1

theorem stages_liminf_kappa_main (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) →
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N →
      (1 / Real.sqrt (6 * Real.sqrt 2 - 8) - δ) / ε ≤ s :=
  stages_liminf_kappa_aux (fun g hg h0 h1 hm0 hm1 => m1_bound g hg h0 h1 hm0 hm1) k N hk hN δ hδ

end PositiveSplitting.M1
