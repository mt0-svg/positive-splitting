/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

/-!
# Convex cones in a finite dimensional real space

`C` is a convex cone: `0 ∈ C`, closed under sums and under multiplication by reals `≥ 0`.

* `exists_dual_pos` (separation): if `-g` is not in the closure of `C`, a continuous linear form is
  `≥ 0` on `C` and `> 0` at `g`.
* `cone_decomp`: if `-g ∈ closure C` for every `g ∈ C` (`E` finite dimensional), then `C` is the
  whole span `W` of `C`, with continuous coefficients: there are finitely many `g i ∈ C` and
  continuous `t i ≥ 0`, `t i 0 = 0`, with `w = ∑ i, t i w • g i` for every `w ∈ W`. With the separation
  above, it shows that the cone of errors of the induction step is the space it spans, with
  coefficients that tend to `0` with `w`.
-/

namespace PositiveSplitting

open Finset Set

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex cone. -/
structure IsCvxCone (C : Set E) : Prop where
  zero_mem : (0 : E) ∈ C
  add_mem : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C
  smul_mem : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, t • x ∈ C

theorem IsCvxCone.convex {C : Set E} (hC : IsCvxCone C) : Convex ℝ C := by
  intro x hx y hy a b ha hb _
  exact hC.add_mem _ (hC.smul_mem a ha x hx) _ (hC.smul_mem b hb y hy)

theorem IsCvxCone.sum_mem {C : Set E} (hC : IsCvxCone C) {ι : Type*} (s : Finset ι)
    (f : ι → E) (hf : ∀ i ∈ s, f i ∈ C) : ∑ i ∈ s, f i ∈ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC.zero_mem
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact hC.add_mem _ (hf a (mem_insert_self a s)) _ (ih fun i hi => hf i (mem_insert_of_mem hi))

/-- Separation: if `-g` is outside the closure of the cone, a continuous linear form is
nonnegative on the cone and positive at `g`. -/
theorem exists_dual_pos {C : Set E} (hC : IsCvxCone C) {g : E} (hg : -g ∉ closure C) :
    ∃ f : StrongDual ℝ E, (∀ x ∈ C, 0 ≤ f x) ∧ 0 < f g := by
  obtain ⟨f, u, hfu, hb⟩ :=
    geometric_hahn_banach_point_closed hC.convex.closure isClosed_closure hg
  have hu : u < 0 := by simpa using hb 0 (subset_closure hC.zero_mem)
  refine ⟨f, fun x hx => ?_, by rw [map_neg] at hfu; linarith⟩
  by_contra hneg
  rw [not_le] at hneg
  have ht : 0 ≤ u / f x := div_nonneg_of_nonpos hu.le hneg.le
  have := hb _ (subset_closure (hC.smul_mem _ ht x hx))
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at this
  exact lt_irrefl _ this

variable [FiniteDimensional ℝ E]

/-- Coordinates on the span of a finite linearly independent family, extended to `E`. -/
theorem exists_coord {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → E} (hv : LinearIndependent ℝ v) :
    ∃ φ : ι → StrongDual ℝ E, (∀ w ∈ Submodule.span ℝ (Set.range v), w = ∑ i, φ i w • v i) ∧
      ∀ i j, φ i (v j) = if j = i then 1 else 0 := by
  classical
  set bs := Module.Basis.span hv
  have hext : ∀ i, ∃ g : E →ₗ[ℝ] ℝ, g.comp (Submodule.span ℝ (Set.range v)).subtype = bs.coord i :=
    fun i => LinearMap.exists_extend (bs.coord i)
  choose g hg using hext
  refine ⟨fun i => LinearMap.toContinuousLinearMap (g i), fun w hw => ?_, fun i j => ?_⟩
  · have hφ : ∀ i, (LinearMap.toContinuousLinearMap (g i)) w = bs.repr ⟨w, hw⟩ i := by
      intro i
      have := LinearMap.congr_fun (hg i) ⟨w, hw⟩
      simpa using this
    simp_rw [hφ]
    have := congrArg (Submodule.subtype _) (bs.sum_repr ⟨w, hw⟩)
    rw [map_sum] at this
    simp only [map_smul, Submodule.subtype_apply, bs, Module.Basis.span_apply] at this
    exact this.symm
  · have hvj : v j ∈ Submodule.span ℝ (Set.range v) := Submodule.subset_span ⟨j, rfl⟩
    have := LinearMap.congr_fun (hg i) ⟨v j, hvj⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coord_apply] at this
    simp only [LinearMap.coe_toContinuousLinearMap', this]
    have hb : (⟨v j, hvj⟩ : Submodule.span ℝ (Set.range v)) = bs j := by
      ext; simp [bs, Module.Basis.span_apply]
    rw [hb, Module.Basis.repr_self, Finsupp.single_apply]

theorem cone_decomp {C : Set E} (hC : IsCvxCone C) (hneg : ∀ g ∈ C, -g ∈ closure C) :
    ∃ (ι : Type u) (_ : Fintype ι) (g : ι → E) (t : ι → E → ℝ), (∀ i, g i ∈ C) ∧
      (∀ i, Continuous (t i)) ∧ (∀ i w, 0 ≤ t i w) ∧ (∀ i, t i 0 = 0) ∧
      ∀ w ∈ Submodule.span ℝ C, w = ∑ i, t i w • g i := by
  classical
  obtain ⟨b, hbC, hspan, hli⟩ := exists_linearIndependent ℝ C
  have hfin : b.Finite := hli.set_finite_of_isNoetherian
  have : Fintype b := hfin.fintype
  obtain ⟨φ, hφ, hφδ⟩ := exists_coord hli
  have hrange : Set.range ((↑) : b → E) = b := Subtype.range_coe
  rw [hrange, hspan] at hφ
  -- `-∑ b` is in the closure of `C`; a point of `C` near it has all coordinates `< -1/2`.
  set s : E := ∑ i : b, (i : E)
  have hsC : s ∈ C := hC.sum_mem _ _ fun i _ => hbC i.2
  have hφs : ∀ i, φ i (-s) = -1 := by
    intro i
    simp only [s, map_neg, map_sum, hφδ, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  set U : Set E := ⋂ i : b, {x | φ i x < -1 / 2}
  have hUo : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_lt (φ i).continuous continuous_const
  have hsU : -s ∈ U := Set.mem_iInter.2 fun i => by simp only [Set.mem_ofPred_eq, hφs]; norm_num
  obtain ⟨c, hcU, hcC⟩ := mem_closure_iff.1 (hneg s hsC) U hUo hsU
  have hφc : ∀ i, φ i c < -1 / 2 := fun i => Set.mem_iInter.1 hcU i
  have hcspan : c ∈ Submodule.span ℝ C := Submodule.subset_span hcC
  -- The coefficients.
  let β : E → ℝ := fun w => 2 * ∑ i : b, |φ i w|
  let g : Option b → E := fun o => o.elim c (fun i => (i : E))
  let t : Option b → E → ℝ := fun o w => o.elim (β w) (fun i => φ i w - β w * φ i c)
  have hβ0 : ∀ w, 0 ≤ β w := fun w =>
    mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => abs_nonneg _)
  refine ⟨Option b, inferInstance, g, t, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i)
    · exact hcC
    · exact hbC i.2
  · have hβc : Continuous β :=
      continuous_const.mul (continuous_finsetSum _ fun i _ => (φ i).continuous.abs)
    rintro (_ | i)
    · exact hβc
    · exact (φ i).continuous.sub (hβc.mul continuous_const)
  · rintro (_ | i) w
    · exact hβ0 w
    · show 0 ≤ φ i w - β w * φ i c
      have h1 : |φ i w| ≤ ∑ j : b, |φ j w| :=
        Finset.single_le_sum (f := fun j => |φ j w|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      have h2 := neg_abs_le (φ i w)
      have h3 := hφc i
      have h4 := hβ0 w
      simp only [β] at h4 ⊢
      nlinarith
  · rintro (_ | i)
    · simp [t, β]
    · simp [t, β]
  · intro w hw
    rw [Fintype.sum_option]
    simp only [g, t, Option.elim]
    have hw' := hφ w hw
    have hc' := hφ c hcspan
    simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ← hw', ← hc']
    abel

end PositiveSplitting
