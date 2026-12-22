/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Flow.Defs
public import PositiveSplitting.Part1.Main
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

/-!
# Lie derivatives on smooth functions and the representation of the free algebra

* `smoothSub U`: the functions `E → E` smooth on `U`, a `ℂ`-module.
* `lieOp hU hg`: `h ↦ Dh · g` on `U` (zero off `U`), a linear endomorphism of `smoothSub U` when
  `U` is open and `g` smooth on `U`.
* `rhoT L T`: the algebra map from the free algebra to `End (smoothSub U)`, `X_j ↦ T • L j`;
  `rhoT_gword` (a word of length `n` gives `T ^ n`), `rhoT_gexpTrunc` (a truncated exponential
  gives the truncated exponential series of the operator).
* `tay n v t = ∑_{m < n} t ^ m / m! • v m` and its derivative `hasDerivAt_tay`.
-/

namespace PositiveSplitting

open Finset Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The functions `E → E` smooth on `U`. -/
def smoothSub (U : Set E) : Submodule ℂ (E → E) where
  carrier := {h | ContDiffOn ℂ ∞ h U}
  add_mem' := ContDiffOn.add
  zero_mem' := contDiffOn_const
  smul_mem' c _ hh := hh.const_smul c

open Classical in
/-- `h ↦ Dh · g` on `U`, zero off `U`. -/
noncomputable def lieD (U : Set E) (g h : E → E) : E → E :=
  fun x => if x ∈ U then fderiv ℂ h x (g x) else 0

theorem lieD_of_mem {U : Set E} {g h : E → E} {x : E} (hx : x ∈ U) :
    lieD U g h x = fderiv ℂ h x (g x) := by
  simp [lieD, hx]

theorem lieD_smooth {U : Set E} (hU : IsOpen U) {g h : E → E} (hg : ContDiffOn ℂ ∞ g U)
    (hh : ContDiffOn ℂ ∞ h U) : ContDiffOn ℂ ∞ (lieD U g h) U := by
  have h1 : ContDiffOn ℂ ∞ (fun x => fderiv ℂ h x) U := hh.fderiv_of_isOpen hU (by simp)
  exact (h1.clm_apply hg).congr fun x hx => lieD_of_mem hx

theorem differentiableAt_of_smooth {U : Set E} (hU : IsOpen U) {h : E → E}
    (hh : ContDiffOn ℂ ∞ h U) {x : E} (hx : x ∈ U) : DifferentiableAt ℂ h x :=
  (hh.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)

/-- The Lie derivative along `g` as an endomorphism of `smoothSub U`. -/
noncomputable def lieOp {U : Set E} (hU : IsOpen U) {g : E → E} (hg : ContDiffOn ℂ ∞ g U) :
    Module.End ℂ (smoothSub U) where
  toFun h := ⟨lieD U g h, lieD_smooth hU hg h.2⟩
  map_add' h₁ h₂ := by
    ext x
    simp only [Submodule.coe_add, Pi.add_apply, lieD]
    split_ifs with hx
    · rw [fderiv_add (differentiableAt_of_smooth hU h₁.2 hx)
        (differentiableAt_of_smooth hU h₂.2 hx)]
      rfl
    · simp
  map_smul' c h := by
    ext x
    simp only [Submodule.coe_smul, Pi.smul_apply, lieD, RingHom.id_apply]
    split_ifs with hx
    · rw [fderiv_const_smul (differentiableAt_of_smooth hU h.2 hx)]
      rfl
    · simp

theorem lieOp_apply {U : Set E} (hU : IsOpen U) {g : E → E} (hg : ContDiffOn ℂ ∞ g U)
    (h : smoothSub U) {x : E} (hx : x ∈ U) :
    (lieOp hU hg h : E → E) x = fderiv ℂ (h : E → E) x (g x) :=
  lieD_of_mem hx

/-- The representation of the free algebra, `X_j ↦ T • L j`. -/
noncomputable def rhoT {k : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (L : Fin k → Module.End ℂ M) (T : ℂ) : Alg k →ₐ[ℂ] Module.End ℂ M :=
  FreeAlgebra.lift ℂ fun j => T • L j

variable {k : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem rhoT_gen (L : Fin k → Module.End ℂ M) (T : ℂ) (j : Fin k) :
    rhoT L T (gen j) = T • L j := by
  simp [rhoT, gen]

theorem rhoT_gword (L : Fin k → Module.End ℂ M) (T : ℂ) (w : List (Fin k)) :
    rhoT L T (gword w) = T ^ w.length • rhoT L 1 (gword w) := by
  induction w with
  | nil => simp [gword_nil]
  | cons a w ih =>
    rw [gword_cons, map_mul, map_mul, ih, rhoT_gen, rhoT_gen, one_smul, List.length_cons,
      smul_mul_smul_comm, pow_succ']

theorem rhoT_gexpTrunc (L : Fin k → Module.End ℂ M) (T c : ℂ) (N : ℕ) (j : Fin k) :
    rhoT L T (gexpTrunc N (c • gen j)) =
      ∑ m ∈ range (N + 1), (((m.factorial : ℂ)⁻¹ * (c * T) ^ m)) • L j ^ m := by
  simp only [gexpTrunc, map_sum, map_smul, map_pow, rhoT_gen, smul_smul, smul_pow, mul_pow]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_assoc]

/-! ### Taylor polynomials -/

/-- `∑_{m < n} t ^ m / m! • v m`. -/
noncomputable def tay {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (n : ℕ) (v : ℕ → F)
    (t : ℂ) : F :=
  ∑ m ∈ range n, (((m.factorial : ℂ)⁻¹ * t ^ m)) • v m

theorem hasDerivAt_tay {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (n : ℕ)
    (v : ℕ → F) (t : ℂ) : HasDerivAt (tay (n + 1) v) (tay n (fun m => v (m + 1)) t) t := by
  have heq : tay (n + 1) v = fun t => v 0 +
      ∑ m ∈ range n, (((m + 1).factorial : ℂ)⁻¹ * t ^ (m + 1)) • v (m + 1) := by
    funext t
    rw [tay, sum_range_succ', add_comm]
    simp
  rw [heq, tay]
  have hsum : HasDerivAt
      (fun y => ∑ m ∈ range n, (((m + 1).factorial : ℂ)⁻¹ * y ^ (m + 1)) • v (m + 1))
      (∑ m ∈ range n, ((((m + 1).factorial : ℂ)⁻¹ * (((m + 1 : ℕ) : ℂ) * t ^ (m + 1 - 1)))) •
        v (m + 1)) t :=
    HasDerivAt.fun_sum fun m _ => ((hasDerivAt_pow (m + 1) t).const_mul _).smul_const (v (m + 1))
  convert (hasDerivAt_const t (v 0)).add hsum using 1
  rw [zero_add]
  refine sum_congr rfl fun m _ => ?_
  congr 1
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  field_simp

theorem tay_zero_arg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (n : ℕ) (v : ℕ → F) :
    tay (n + 1) v 0 = v 0 := by
  rw [tay, sum_range_succ']
  simp

end PositiveSplitting
