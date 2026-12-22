/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Part1.Defs
public import Mathlib.LinearAlgebra.FreeAlgebra
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Set.Finite.List

@[expose] public section

/-!
# The truncated free algebra

`TA k N`, the free associative algebra over `ℂ` on `k` letters modulo the two-sided ideal
`ghighDeg k N` spanned by the words of length above `N` (the model `𝒜_N` of the notes). Main
results:

* `wbasis`: the words are a basis of `Alg k`; `mem_span_gword_iff`: a span of words is the set of
  elements supported on them.
* `ghighDeg_eq_fil`, `fil_mul`: the filtration by word length is multiplicative.
* `hiIdeal`: `ghighDeg k N` as a two-sided ideal; `TA k N` the quotient, `q` the quotient map,
  `q_eq_zero_iff`.
* `qb`: the images of the words of length at most `N` are a basis of `TA k N`; `qb_mul_qb`.
-/

namespace PositiveSplitting

open Submodule

variable {k : ℕ}

/-! ### Words in the free algebra -/

theorem gword_nil : gword ([] : List (Fin k)) = 1 := by simp [gword]

theorem gword_cons (a : Fin k) (w : List (Fin k)) : gword (a :: w) = gen a * gword w := by
  simp [gword]

theorem gword_append (u v : List (Fin k)) : gword (u ++ v) = gword u * gword v := by
  simp [gword, List.map_append, List.prod_append]

theorem gword_singleton (a : Fin k) : gword [a] = gen a := by simp [gword]

/-- The words are a basis of the free algebra. -/
noncomputable def wbasis (k : ℕ) : Module.Basis (List (Fin k)) ℂ (Alg k) :=
  (FreeAlgebra.basisFreeMonoid ℂ (Fin k)).reindex FreeMonoid.toList

theorem gword_eq_prod_ι (w : List (Fin k)) : gword w = (w.map (FreeAlgebra.ι ℂ)).prod := rfl

theorem wbasis_apply (w : List (Fin k)) : wbasis k w = gword w := by
  simp [wbasis, FreeAlgebra.basisFreeMonoid, gword_eq_prod_ι,
    FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.lift_single, FreeMonoid.lift_apply]

theorem coe_wbasis : ⇑(wbasis k) = gword := funext wbasis_apply

/-- A span of words is the set of elements whose coefficients vanish off these words. -/
theorem mem_span_gword_iff (S : Set (List (Fin k))) (x : Alg k) :
    x ∈ span ℂ (gword '' S) ↔ ∀ w, (wbasis k).repr x w ≠ 0 → w ∈ S := by
  rw [← coe_wbasis, Module.Basis.mem_span_image]
  exact ⟨fun h w hw => h (Finsupp.mem_support_iff.2 hw), fun h w hw =>
    h w (Finsupp.mem_support_iff.1 hw)⟩

/-! ### The filtration by word length -/

/-- The span of the words of length at least `d`. -/
noncomputable def fil (k d : ℕ) : Submodule ℂ (Alg k) :=
  span ℂ (gword '' {w | d ≤ w.length})

/-- The span of the words of length exactly `d`. -/
noncomputable def hom (k d : ℕ) : Submodule ℂ (Alg k) :=
  span ℂ (gword '' {w | w.length = d})

theorem gword_mem_fil {d : ℕ} {w : List (Fin k)} (h : d ≤ w.length) : gword w ∈ fil k d :=
  subset_span ⟨w, h, rfl⟩

theorem gword_mem_hom (w : List (Fin k)) : gword w ∈ hom k w.length :=
  subset_span ⟨w, rfl, rfl⟩

theorem ghighDeg_eq_fil (N : ℕ) : ghighDeg k N = fil k (N + 1) := by
  rw [ghighDeg, fil]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, by omega, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, by omega, rfl⟩

theorem fil_zero : fil k 0 = ⊤ := by
  rw [fil, eq_top_iff, ← (wbasis k).span_eq, coe_wbasis]
  exact span_mono (by rintro _ ⟨w, rfl⟩; exact ⟨w, Nat.zero_le _, rfl⟩)

theorem fil_mul (d e : ℕ) : fil k d * fil k e ≤ fil k (d + e) := by
  rw [fil, fil, span_mul_span]
  apply span_mono
  rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨u ++ v, by simp only [Set.mem_ofPred_eq] at hu hv ⊢; simp; omega, gword_append u v⟩

theorem hom_mul (d e : ℕ) : hom k d * hom k e ≤ hom k (d + e) := by
  rw [hom, hom, span_mul_span]
  apply span_mono
  rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨u ++ v, by simp only [Set.mem_ofPred_eq] at hu hv ⊢; simp; omega, gword_append u v⟩

theorem mul_mem_fil {d e : ℕ} {x y : Alg k} (hx : x ∈ fil k d) (hy : y ∈ fil k e) :
    x * y ∈ fil k (d + e) :=
  fil_mul d e (mul_mem_mul hx hy)

theorem mul_mem_hom {d e : ℕ} {x y : Alg k} (hx : x ∈ hom k d) (hy : y ∈ hom k e) :
    x * y ∈ hom k (d + e) :=
  hom_mul d e (mul_mem_mul hx hy)

theorem fil_anti {d e : ℕ} (h : d ≤ e) : fil k e ≤ fil k d :=
  span_mono (Set.image_mono fun _ hw => le_trans h hw)

/-! ### The ideal and the quotient -/

/-- `ghighDeg k N`, the span of the words of length above `N`, as a two-sided ideal. -/
noncomputable def hiIdeal (k N : ℕ) : Ideal (Alg k) where
  carrier := fil k (N + 1)
  add_mem' := (fil k (N + 1)).add_mem
  zero_mem' := (fil k (N + 1)).zero_mem
  smul_mem' c x hx := by
    have h := mul_mem_fil (show c ∈ fil k 0 by simp [fil_zero]) hx
    rwa [zero_add] at h

theorem mem_hiIdeal {N : ℕ} {x : Alg k} : x ∈ hiIdeal k N ↔ x ∈ fil k (N + 1) := Iff.rfl

instance (N : ℕ) : (hiIdeal k N).IsTwoSided :=
  ⟨fun b hx => by
    have h := mul_mem_fil (e := 0) (mem_hiIdeal.1 hx) (show b ∈ fil k 0 by simp [fil_zero])
    rwa [add_zero] at h⟩

/-- The truncated free algebra: words of length above `N` are killed. -/
abbrev TA (k N : ℕ) := Alg k ⧸ hiIdeal k N

/-- The quotient map. -/
noncomputable abbrev q (k N : ℕ) : Alg k →ₐ[ℂ] TA k N := Ideal.Quotient.mkₐ ℂ (hiIdeal k N)

theorem q_surjective (N : ℕ) : Function.Surjective (q k N) := Ideal.Quotient.mkₐ_surjective ℂ _

theorem q_eq_zero_iff {N : ℕ} {x : Alg k} : q k N x = 0 ↔ x ∈ ghighDeg k N := by
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, mem_hiIdeal, ghighDeg_eq_fil]

theorem q_gword_eq_zero {N : ℕ} {w : List (Fin k)} (h : N < w.length) : q k N (gword w) = 0 :=
  q_eq_zero_iff.2 (by rw [ghighDeg_eq_fil]; exact gword_mem_fil h)

/-! ### The basis of short words -/

/-- The words of length at most `N`. -/
abbrev SW (k N : ℕ) := {w : List (Fin k) // w.length ≤ N}

theorem qb_linearIndependent (N : ℕ) :
    LinearIndependent ℂ (fun w : SW k N => q k N (gword w.1)) := by
  have hli : LinearIndependent ℂ (fun w : SW k N => gword w.1) := by
    have := (wbasis k).linearIndependent.comp (fun w : SW k N => w.1) Subtype.val_injective
    simpa [Function.comp_def, coe_wbasis] using this
  refine hli.map (f := (q k N).toLinearMap) ?_
  rw [Submodule.disjoint_def]
  intro x hx hk
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, q_eq_zero_iff, ghighDeg_eq_fil] at hk
  have hS : Set.range (fun w : SW k N => gword w.1) = gword '' {w | w.length ≤ N} := by
    ext y; simp
  rw [hS, mem_span_gword_iff] at hx
  rw [fil, mem_span_gword_iff] at hk
  refine (wbasis k).repr.injective ?_
  ext w
  by_contra hw
  have h1 := hx w (by simpa using hw)
  have h2 := hk w (by simpa using hw)
  simp only [Set.mem_ofPred_eq] at h1 h2
  omega

theorem qb_span (N : ℕ) :
    ⊤ ≤ span ℂ (Set.range fun w : SW k N => q k N (gword w.1)) := by
  intro y _
  obtain ⟨x, rfl⟩ := q_surjective N y
  have hx : x ∈ span ℂ (Set.range (wbasis k)) := by rw [(wbasis k).span_eq]; trivial
  have := Submodule.mem_map_of_mem (f := (q k N).toLinearMap) hx
  rw [Submodule.map_span] at this
  refine span_le.2 ?_ this
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  rw [AlgHom.toLinearMap_apply, wbasis_apply]
  by_cases hw : w.length ≤ N
  · exact subset_span ⟨⟨w, hw⟩, rfl⟩
  · rw [q_gword_eq_zero (by omega)]; exact zero_mem _

/-- The images of the words of length at most `N`, a basis of `TA k N`. -/
noncomputable def qb (k N : ℕ) : Module.Basis (SW k N) ℂ (TA k N) :=
  Module.Basis.mk (qb_linearIndependent N) (qb_span N)

theorem qb_apply {N : ℕ} (w : SW k N) : qb k N w = q k N (gword w.1) := by
  simp [qb]

theorem q_gword {N : ℕ} (w : List (Fin k)) :
    q k N (gword w) = if h : w.length ≤ N then qb k N ⟨w, h⟩ else 0 := by
  split_ifs with h
  · rw [qb_apply]
  · exact q_gword_eq_zero (by omega)

instance (N : ℕ) : FiniteDimensional ℂ (TA k N) := by
  have : Finite (SW k N) := List.finite_length_le (Fin k) N |>.to_subtype
  exact Module.Finite.of_basis (qb k N)

end PositiveSplitting
