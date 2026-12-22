/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Part1.Model

@[expose] public section

/-!
# Filtration, grading and graded substitutions of the truncated algebra

In `TA k N`:

* `xl k N j`, the letters; `tfil k N d` the span of the words of length at least `d` (a
  multiplicative filtration, `tfil_mul`, zero from `N + 1` on, `tfil_succ_eq_bot`); `tgr k N d`
  the span of the words of length `d` (`tgr_mul`).
* `proj k N d`, the projection on the degree `d` part along the others: `repr_proj`,
  `sum_proj`, `proj_of_mem_tgr`, `mem_tfil_iff_proj`, `sub_proj_mem_tfil`.
* `tsubst f hf`, the algebra endomorphism sending each letter `xl j` to an element `f j` of degree
  one; it preserves `tgr` and `tfil` and commutes with `proj` (`proj_tsubst`).
-/

namespace PositiveSplitting

open Submodule

variable {k N : ℕ}

/-- The letters of the truncated algebra. -/
noncomputable def xl (k N : ℕ) (j : Fin k) : TA k N := q k N (gen j)

/-- The span of the words of length at least `d`. -/
noncomputable def tfil (k N d : ℕ) : Submodule ℂ (TA k N) := (fil k d).map (q k N).toLinearMap

/-- The span of the words of length `d`. -/
noncomputable def tgr (k N d : ℕ) : Submodule ℂ (TA k N) := (hom k d).map (q k N).toLinearMap

theorem q_mem_tfil {d : ℕ} {x : Alg k} (h : x ∈ fil k d) : q k N x ∈ tfil k N d :=
  mem_map_of_mem h

theorem q_mem_tgr {d : ℕ} {x : Alg k} (h : x ∈ hom k d) : q k N x ∈ tgr k N d :=
  mem_map_of_mem h

theorem tfil_mul (d e : ℕ) : tfil k N d * tfil k N e ≤ tfil k N (d + e) := by
  rw [tfil, tfil, tfil, ← Submodule.map_mul]
  exact map_mono (fil_mul d e)

theorem tgr_mul (d e : ℕ) : tgr k N d * tgr k N e ≤ tgr k N (d + e) := by
  rw [tgr, tgr, tgr, ← Submodule.map_mul]
  exact map_mono (hom_mul d e)

theorem mul_mem_tfil {d e : ℕ} {x y : TA k N} (hx : x ∈ tfil k N d) (hy : y ∈ tfil k N e) :
    x * y ∈ tfil k N (d + e) :=
  tfil_mul d e (mul_mem_mul hx hy)

theorem mul_mem_tgr {d e : ℕ} {x y : TA k N} (hx : x ∈ tgr k N d) (hy : y ∈ tgr k N e) :
    x * y ∈ tgr k N (d + e) :=
  tgr_mul d e (mul_mem_mul hx hy)

theorem tfil_anti {d e : ℕ} (h : d ≤ e) : tfil k N e ≤ tfil k N d :=
  map_mono (fil_anti h)

theorem tfil_zero : tfil k N 0 = ⊤ := by
  rw [tfil, fil_zero, Submodule.map_top, LinearMap.range_eq_top]
  exact q_surjective N

theorem mem_tfil_zero (x : TA k N) : x ∈ tfil k N 0 := by rw [tfil_zero]; trivial

theorem tfil_succ_eq_bot : tfil k N (N + 1) = ⊥ := by
  rw [eq_bot_iff, tfil, Submodule.map_le_iff_le_comap]
  intro x hx
  simp only [mem_comap, AlgHom.toLinearMap_apply, mem_bot]
  rw [q_eq_zero_iff, ghighDeg_eq_fil]
  exact hx

theorem eq_zero_of_mem_tfil {d : ℕ} (hd : N < d) {x : TA k N} (hx : x ∈ tfil k N d) : x = 0 := by
  have := tfil_anti (k := k) (N := N) (show N + 1 ≤ d by omega) hx
  rwa [tfil_succ_eq_bot, mem_bot] at this

theorem xl_mem_tgr (j : Fin k) : xl k N j ∈ tgr k N 1 := by
  rw [xl, ← gword_singleton]
  exact q_mem_tgr (gword_mem_hom [j])

theorem tgr_le_tfil (d : ℕ) : tgr k N d ≤ tfil k N d :=
  map_mono (span_mono (Set.image_mono fun _ hw => le_of_eq (Eq.symm hw)))

/-! ### The spans in terms of the basis `qb` -/

theorem tfil_eq_span (d : ℕ) : tfil k N d = span ℂ (qb k N '' {w | d ≤ w.1.length}) := by
  apply le_antisymm
  · rw [tfil, fil, Submodule.map_span, span_le]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [AlgHom.toLinearMap_apply, q_gword]
    split_ifs with h
    · exact subset_span ⟨⟨w, h⟩, hw, rfl⟩
    · exact zero_mem _
  · rw [span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [qb_apply]
    exact q_mem_tfil (gword_mem_fil hw)

theorem tgr_eq_span (d : ℕ) : tgr k N d = span ℂ (qb k N '' {w | w.1.length = d}) := by
  apply le_antisymm
  · rw [tgr, hom, Submodule.map_span, span_le]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [AlgHom.toLinearMap_apply, q_gword]
    split_ifs with h
    · exact subset_span ⟨⟨w, h⟩, hw, rfl⟩
    · exact zero_mem _
  · rw [span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [qb_apply, ← show w.1.length = d from hw]
    exact q_mem_tgr (gword_mem_hom w.1)

theorem mem_tfil_iff {d : ℕ} {x : TA k N} :
    x ∈ tfil k N d ↔ ∀ w : SW k N, w.1.length < d → (qb k N).repr x w = 0 := by
  rw [tfil_eq_span, Module.Basis.mem_span_image]
  constructor
  · intro h w hw
    by_contra hne
    have := h (Finsupp.mem_support_iff.2 hne)
    simp only [Set.mem_ofPred_eq] at this
    omega
  · intro h w hw
    simp only [Set.mem_ofPred_eq]
    by_contra hlt
    exact Finsupp.mem_support_iff.1 hw (h w (by omega))

theorem mem_tgr_iff {d : ℕ} {x : TA k N} :
    x ∈ tgr k N d ↔ ∀ w : SW k N, w.1.length ≠ d → (qb k N).repr x w = 0 := by
  rw [tgr_eq_span, Module.Basis.mem_span_image]
  constructor
  · intro h w hw
    by_contra hne
    exact hw (h (Finsupp.mem_support_iff.2 hne))
  · intro h w hw
    by_contra hne
    exact Finsupp.mem_support_iff.1 hw (h w hne)

/-! ### The projections on the homogeneous parts -/

/-- The projection on the part of degree `d`. -/
noncomputable def proj (k N d : ℕ) : TA k N →ₗ[ℂ] TA k N :=
  (qb k N).constr ℂ fun w => if w.1.length = d then qb k N w else 0

theorem proj_qb (d : ℕ) (w : SW k N) :
    proj k N d (qb k N w) = if w.1.length = d then qb k N w else 0 := by
  simp [proj]

theorem repr_proj (d : ℕ) (x : TA k N) (w : SW k N) :
    (qb k N).repr (proj k N d x) w = if w.1.length = d then (qb k N).repr x w else 0 := by
  have h : ((qb k N).coord w).comp (proj k N d) =
      if w.1.length = d then (qb k N).coord w else 0 := by
    refine (qb k N).ext fun v => ?_
    rw [LinearMap.comp_apply, proj_qb]
    by_cases hw : w.1.length = d <;> by_cases hv : v.1.length = d
    · simp [hw, hv]
    · have hvw : v ≠ w := fun h => hv (h ▸ hw)
      simp [hw, hv, Module.Basis.coord_apply, hvw]
    · have hvw : v ≠ w := fun h => hw (h ▸ hv)
      simp [hw, hv, Module.Basis.coord_apply, hvw]
    · simp [hw, hv]
  have := LinearMap.congr_fun h x
  by_cases hw : w.1.length = d
  · simp only [hw, ite_true, LinearMap.comp_apply, Module.Basis.coord_apply] at this ⊢
    exact this
  · simp only [hw, ite_false, LinearMap.comp_apply, Module.Basis.coord_apply,
      LinearMap.zero_apply] at this ⊢
    exact this

theorem proj_mem_tgr (d : ℕ) (x : TA k N) : proj k N d x ∈ tgr k N d := by
  rw [mem_tgr_iff]
  intro w hw
  rw [repr_proj, ite_eq_right hw]

theorem sum_proj (x : TA k N) : ∑ d ∈ Finset.range (N + 1), proj k N d x = x := by
  rw [(qb k N).ext_elem_iff]
  intro w
  rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp_rw [repr_proj]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (by have := w.2; omega))]

theorem proj_of_mem_tgr {d e : ℕ} {y : TA k N} (hy : y ∈ tgr k N d) :
    proj k N e y = if e = d then y else 0 := by
  rw [(qb k N).ext_elem_iff]
  intro w
  rw [repr_proj, mem_tgr_iff] at *
  by_cases hed : e = d
  · subst hed
    by_cases hw : w.1.length = e
    · simp [hw]
    · simp [hw, hy w hw]
  · by_cases hw : w.1.length = e
    · simp [hw, hed, hy w (by omega)]
    · simp [hw, hed]

theorem proj_proj (d e : ℕ) (x : TA k N) :
    proj k N e (proj k N d x) = if e = d then proj k N d x else 0 :=
  proj_of_mem_tgr (proj_mem_tgr d x)

theorem proj_eq_zero_of_lt {d : ℕ} (hd : N < d) (x : TA k N) : proj k N d x = 0 := by
  rw [(qb k N).ext_elem_iff]
  intro w
  rw [repr_proj, ite_eq_right (by have := w.2; omega)]
  simp

theorem mem_tfil_iff_proj {d : ℕ} {x : TA k N} :
    x ∈ tfil k N d ↔ ∀ e < d, proj k N e x = 0 := by
  rw [mem_tfil_iff]
  constructor
  · intro h e he
    rw [(qb k N).ext_elem_iff]
    intro w
    rw [repr_proj]
    split_ifs with hw
    · simpa using h w (by omega)
    · simp
  · intro h w hw
    have := congrArg (fun y => (qb k N).repr y w) (h _ hw)
    simpa [repr_proj] using this

theorem proj_eq_zero_of_mem_tfil {d e : ℕ} {x : TA k N} (hx : x ∈ tfil k N d) (he : e < d) :
    proj k N e x = 0 :=
  mem_tfil_iff_proj.1 hx e he

theorem sub_proj_mem_tfil {d : ℕ} {x : TA k N} (hx : x ∈ tfil k N d) :
    x - proj k N d x ∈ tfil k N (d + 1) := by
  rw [mem_tfil_iff_proj]
  intro e he
  rw [map_sub, proj_proj]
  by_cases hed : e = d
  · rw [ite_eq_left hed, hed, sub_self]
  · rw [ite_eq_right hed, sub_zero]
    exact proj_eq_zero_of_mem_tfil hx (by omega)

theorem proj_eq_zero_of_mem_tfil_succ {d : ℕ} {x : TA k N} (hx : x ∈ tfil k N (d + 1)) :
    proj k N d x = 0 :=
  proj_eq_zero_of_mem_tfil hx (Nat.lt_succ_self d)

theorem mem_tfil_succ_of_proj_eq_zero {d : ℕ} {x : TA k N} (hx : x ∈ tfil k N d)
    (h : proj k N d x = 0) : x ∈ tfil k N (d + 1) := by
  simpa [h] using sub_proj_mem_tfil hx

/-! ### Graded substitutions -/

theorem q_gword_mem_tgr_of {f : TA k N →ₐ[ℂ] TA k N} (hf : ∀ j, f (xl k N j) ∈ tgr k N 1)
    (w : List (Fin k)) : f (q k N (gword w)) ∈ tgr k N w.length := by
  induction w with
  | nil =>
    rw [gword_nil, map_one, map_one, tgr_eq_span]
    by_cases hN : (0 : ℕ) ≤ N
    · have : qb k N ⟨[], Nat.zero_le N⟩ = 1 := by rw [qb_apply, gword_nil, map_one]
      rw [← this]; exact subset_span ⟨_, rfl, rfl⟩
    · omega
  | cons a w ih =>
    rw [gword_cons, map_mul, map_mul, List.length_cons, add_comm]
    exact mul_mem_tgr (hf a) ih

theorem map_tgr_le {f : TA k N →ₐ[ℂ] TA k N} (hf : ∀ j, f (xl k N j) ∈ tgr k N 1) (d : ℕ) :
    (tgr k N d).map f.toLinearMap ≤ tgr k N d := by
  conv_lhs => rw [tgr, hom, Submodule.map_span, Submodule.map_span]
  rw [span_le]
  rintro _ ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
  have := q_gword_mem_tgr_of hf w
  rw [show w.length = d from hw] at this
  exact this

theorem map_mem_tgr {f : TA k N →ₐ[ℂ] TA k N} (hf : ∀ j, f (xl k N j) ∈ tgr k N 1) {d : ℕ}
    {y : TA k N} (hy : y ∈ tgr k N d) : f y ∈ tgr k N d :=
  map_tgr_le hf d (mem_map_of_mem hy)

theorem proj_map {f : TA k N →ₐ[ℂ] TA k N} (hf : ∀ j, f (xl k N j) ∈ tgr k N 1) (d : ℕ)
    (x : TA k N) : proj k N d (f x) = f (proj k N d x) := by
  conv_lhs => rw [← sum_proj x, map_sum, map_sum]
  simp_rw [proj_of_mem_tgr (map_mem_tgr hf (proj_mem_tgr _ x))]
  rw [Finset.sum_ite_eq]
  split_ifs with hd
  · rfl
  · rw [proj_eq_zero_of_lt (by simpa using hd), map_zero]

theorem map_mem_tfil {f : TA k N →ₐ[ℂ] TA k N} (hf : ∀ j, f (xl k N j) ∈ tgr k N 1) {d : ℕ}
    {y : TA k N} (hy : y ∈ tfil k N d) : f y ∈ tfil k N d := by
  rw [mem_tfil_iff_proj] at *
  intro e he
  rw [proj_map hf, hy e he, map_zero]

theorem lift_eq_zero_of_mem_hiIdeal (f : Fin k → TA k N) (hf : ∀ j, f j ∈ tgr k N 1) :
    ∀ a : Alg k, a ∈ hiIdeal k N → FreeAlgebra.lift ℂ f a = 0 := by
    intro a ha
    rw [mem_hiIdeal] at ha
    have key : fil k (N + 1) ≤ LinearMap.ker (FreeAlgebra.lift ℂ f).toLinearMap := by
      rw [fil, span_le]
      rintro _ ⟨w, hw, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
      have hmem : FreeAlgebra.lift ℂ f (gword w) ∈ tgr k N w.length := by
        clear hw
        induction w with
        | nil =>
          rw [gword_nil, map_one, tgr_eq_span]
          have : qb k N ⟨[], Nat.zero_le N⟩ = 1 := by rw [qb_apply, gword_nil, map_one]
          rw [← this]; exact subset_span ⟨_, rfl, rfl⟩
        | cons a w ih =>
          rw [gword_cons, map_mul, List.length_cons, add_comm]
          exact mul_mem_tgr (by rw [gen, FreeAlgebra.lift_ι_apply]; exact hf a) ih
      exact eq_zero_of_mem_tfil hw (tgr_le_tfil _ hmem)
    exact key ha

/-- The algebra endomorphism of `TA k N` sending the letter `xl k N j` to `f j`, of degree one. -/
noncomputable def tsubst (f : Fin k → TA k N) (hf : ∀ j, f j ∈ tgr k N 1) :
    TA k N →ₐ[ℂ] TA k N :=
  Ideal.Quotient.liftₐ (hiIdeal k N) (FreeAlgebra.lift ℂ f) (lift_eq_zero_of_mem_hiIdeal f hf)

theorem tsubst_q (f : Fin k → TA k N) (hf : ∀ j, f j ∈ tgr k N 1) (a : Alg k) :
    tsubst f hf (q k N a) = FreeAlgebra.lift ℂ f a := by
  rfl

theorem tsubst_xl (f : Fin k → TA k N) (hf : ∀ j, f j ∈ tgr k N 1) (j : Fin k) :
    tsubst f hf (xl k N j) = f j := by
  rw [xl, tsubst_q, gen, FreeAlgebra.lift_ι_apply]

theorem tsubst_graded (f : Fin k → TA k N) (hf : ∀ j, f j ∈ tgr k N 1) (j : Fin k) :
    tsubst f hf (xl k N j) ∈ tgr k N 1 := by
  rw [tsubst_xl]; exact hf j

end PositiveSplitting
