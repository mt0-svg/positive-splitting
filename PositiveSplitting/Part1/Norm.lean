/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Part1.Model
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Algebra.Algebra.Bilinear

@[expose] public section

/-!
# A submultiplicative norm on the truncated algebra

`TA k N` is finite dimensional. Its left regular representation, written in coordinates, is an
injective algebra map `regRep k N` into the continuous endomorphisms of `CE k N = Fin n → ℂ`; the
operator norm pulled back along it makes `TA k N` a normed `ℂ`-algebra (`NormedRing.induced`,
`NormedAlgebra.induced`), so `‖x * y‖ ≤ ‖x‖ * ‖y‖`, with `‖1‖ = 1` and completeness.
-/

namespace PositiveSplitting

variable {k N : ℕ}

/-- The coordinate space of `TA k N`. -/
abbrev CE (k N : ℕ) := Fin (Module.finrank ℂ (TA k N)) → ℂ

/-- Coordinates of `TA k N` in some basis. -/
noncomputable def coordEquiv (k N : ℕ) : TA k N ≃ₗ[ℂ] CE k N :=
  (Module.finBasis ℂ (TA k N)).equivFun

/-- The left regular representation of `TA k N`, in coordinates. -/
noncomputable def regRep (k N : ℕ) : TA k N →ₐ[ℂ] (CE k N →L[ℂ] CE k N) :=
  (Module.End.toContinuousLinearMap (CE k N)).toAlgHom.comp
    (((coordEquiv k N).conjAlgEquiv ℂ).toAlgHom.comp (Algebra.lmul ℂ (TA k N)))

theorem regRep_apply_apply (x : TA k N) (v : CE k N) :
    regRep k N x v = coordEquiv k N (x * (coordEquiv k N).symm v) := by
  rfl

theorem regRep_injective : Function.Injective (regRep k N) := by
  intro x y h
  have := congrArg (fun T : CE k N →L[ℂ] CE k N => (coordEquiv k N).symm (T (coordEquiv k N 1))) h
  simpa [regRep_apply_apply] using this

noncomputable instance : NormedRing (TA k N) :=
  NormedRing.induced (TA k N) (CE k N →L[ℂ] CE k N) (regRep k N) regRep_injective

noncomputable instance : NormedAlgebra ℂ (TA k N) :=
  NormedAlgebra.induced ℂ (TA k N) (CE k N →L[ℂ] CE k N) (regRep k N)

theorem norm_def (x : TA k N) : ‖x‖ = ‖regRep k N x‖ := rfl

instance : Nontrivial (TA k N) :=
  ⟨⟨qb k N ⟨[], Nat.zero_le N⟩, 0, (qb k N).ne_zero _⟩⟩

theorem qb_nil : qb k N ⟨[], Nat.zero_le N⟩ = 1 := by
  rw [qb_apply, gword_nil, map_one]

instance : Nontrivial (CE k N) := by
  have : Nonempty (Fin (Module.finrank ℂ (TA k N))) := Fin.pos_iff_nonempty.1 Module.finrank_pos
  infer_instance

instance : NormOneClass (TA k N) :=
  ⟨by rw [norm_def, map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.norm_id]⟩

instance : CompleteSpace (TA k N) := FiniteDimensional.complete ℂ (TA k N)

theorem norm_mul_le' (x y : TA k N) : ‖x * y‖ ≤ ‖x‖ * ‖y‖ := norm_mul_le x y

end PositiveSplitting
