/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.Relax

@[expose] public section

/-!
# Composition of the substitutions `σ_μ`

`σ_a ∘ σ_b = σ_{ab}` on `TA k N` (`k ≠ 0`).
-/

namespace PositiveSplitting.UN

variable {k N : ℕ}

theorem sig_sig (hk : k ≠ 0) (a b : ℂ) (x : TA k N) :
    sig k N a (sig k N b x) = sig k N (a * b) x := by
  have h : (sig k N a).comp (sig k N b) = sig k N (a * b) := by
    apply Ideal.Quotient.algHom_ext
    apply FreeAlgebra.hom_ext
    funext j
    simp only [AlgHom.comp_apply, Function.comp_apply]
    change sig k N a (sig k N b (xl k N j)) = sig k N (a * b) (xl k N j)
    rw [sig_xl, sig_xl, sigImg, sigImg, map_add, map_smul, map_smul, sig_ysum hk, sig_zl hk]
    module
  exact AlgHom.congr_fun h x

end PositiveSplitting.UN
