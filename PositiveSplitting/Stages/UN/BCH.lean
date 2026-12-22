/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.Deriv
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# (BCH-q): the logarithm of a product of exponentials of Lie elements is a Lie element

Let `𝓕 : NilFil A M` and `L ≤ 𝓕.F 1` a submodule closed under `[a, b] = a b - b a`. For
`x, y ∈ L`, `nlog M (nexp M x * nexp M y) ∈ L` (`nlog_nexp_mul_nexp_mem`), and the same for any
finite product (`nlog_prod_nexp_mem`).

Proof (Section 8 of the paper): in `A[t]`, `g = exp(x) exp(t y)` and `Z = log g`. Then
`g' = g y` and `g' = Φ(ad Z)(Z') g` (`derivative_nexp`), so `Φ(ad Z)(Z') = e^{ad Z} y`
(`NilFil.nexp_mul_mul_nexp_neg`). If the coefficients `z_0, …, z_r` of `Z` lie in `L`, the
polynomials whose coefficients of index `≤ r` lie in `L` form a subspace `W_r` stable under
`ad Z`, hence under every polynomial in `ad Z`; `Φ(ad Z) = 1 + K` with `K` nilpotent, so
`Z' ∈ W_r`, which gives `z_{r+1} ∈ L`. With `z_0 = log exp x = x`, every coefficient is in `L`,
and the value at `t = 1` is `log(exp x exp y)`.
-/

namespace PositiveSplitting.UN

open Finset Polynomial

variable {A : Type*} [Ring A] [Algebra ℂ A] {M : ℕ}

/-- A submodule closed under commutators. -/
def BrClosed (L : Submodule ℂ A) : Prop := ∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L

/-- The endomorphisms that preserve a submodule. -/
noncomputable def stabAlg {E : Type*} [AddCommGroup E] [Module ℂ E] (W : Submodule ℂ E) :
    Subalgebra ℂ (Module.End ℂ E) where
  carrier := {T | ∀ w ∈ W, T w ∈ W}
  mul_mem' hS hT w hw := hS _ (hT w hw)
  add_mem' hS hT w hw := W.add_mem (hS w hw) (hT w hw)
  algebraMap_mem' c w hw := by
    rw [Module.algebraMap_end_apply]; exact W.smul_mem c hw

theorem mem_stabAlg {E : Type*} [AddCommGroup E] [Module ℂ E] {W : Submodule ℂ E}
    {T : Module.End ℂ E} : T ∈ stabAlg W ↔ ∀ w ∈ W, T w ∈ W :=
  Iff.rfl

/-- Evaluation of `A[t]` at a central element, as a `ℂ`-algebra morphism. -/
noncomputable def evC (s : A) (hs : ∀ a, Commute a s) : Polynomial A →ₐ[ℂ] A :=
  { eval₂RingHom' (RingHom.id A) s hs with
    commutes' := fun c => by simp [Polynomial.algebraMap_apply] }

theorem evC_apply (s : A) (hs : ∀ a, Commute a s) (p : Polynomial A) :
    evC s hs p = p.eval s :=
  rfl

theorem evC_C (s : A) (hs : ∀ a, Commute a s) (a : A) : evC s hs (C a) = a := by
  simp [evC_apply]

theorem evC_X (s : A) (hs : ∀ a, Commute a s) : evC s hs X = s := by
  simp [evC_apply]

/-- The polynomials whose coefficients of index at most `r` lie in `L`. -/
noncomputable def lowL (L : Submodule ℂ A) (r : ℕ) : Submodule ℂ (Polynomial A) where
  carrier := {p | ∀ j ≤ r, p.coeff j ∈ L}
  add_mem' hp hq j hj := by rw [coeff_add]; exact L.add_mem (hp j hj) (hq j hj)
  zero_mem' j _ := by rw [coeff_zero]; exact L.zero_mem
  smul_mem' c p hp j hj := by rw [coeff_smul]; exact L.smul_mem c (hp j hj)

theorem ad_mem_lowL {L : Submodule ℂ A} (hL : BrClosed L) {r : ℕ} {Z w : Polynomial A}
    (hZ : ∀ j ≤ r, Z.coeff j ∈ L) (hw : w ∈ lowL L r) : ad Z w ∈ lowL L r := by
  intro j hj
  have hswap : ∑ p ∈ antidiagonal j, w.coeff p.1 * Z.coeff p.2 =
      ∑ p ∈ antidiagonal j, w.coeff p.2 * Z.coeff p.1 := by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    rfl
  rw [ad_apply, coeff_sub, coeff_mul, coeff_mul, hswap, ← sum_sub_distrib]
  refine sum_mem fun p hp => ?_
  have h := mem_antidiagonal.1 hp
  exact hL _ (hZ _ (by omega)) _ (hw _ (by omega))

theorem C_mem_lowL {L : Submodule ℂ A} {a : A} (ha : a ∈ L) (r : ℕ) : C a ∈ lowL L r := by
  intro j _
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact L.zero_mem

theorem commute_nexp_right {a b : A} (h : Commute a b) (K : ℕ) : Commute a (nexp K b) :=
  Commute.sum_right _ _ _ fun n _ => (h.pow_right n).smul_right _

/-- The coefficient of index `r + 1` from the derivative. -/
theorem coeff_succ_mem_of_derivative {L : Submodule ℂ A} {Z : Polynomial A} {r : ℕ}
    (h : (derivative Z).coeff r ∈ L) : Z.coeff (r + 1) ∈ L := by
  rw [coeff_derivative] at h
  have hc : ((r + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have he : Z.coeff (r + 1) * ((r : A) + 1) = ((r + 1 : ℕ) : ℂ) • Z.coeff (r + 1) := by
    rw [Algebra.smul_def, map_natCast, Nat.cast_succ]
    exact ((Nat.cast_commute r _).add_left (Commute.one_left _)).eq.symm
  rw [he] at h
  exact (Submodule.smul_mem_iff L hc).1 h

namespace NilFil

variable (𝓕 : NilFil A M)

/-- `Φ(ad u)` is invertible on every subspace stable under `ad u`: if `Φ(ad u) v` lies in a
subspace stable under `ad u`, so does `v`. -/
theorem mem_of_dexpOp_mem {u : A} (hu : u ∈ 𝓕.F 1) {W : Submodule ℂ A}
    (hW : ∀ w ∈ W, ad u w ∈ W) {v : A} (hv : dexpOp M u v ∈ W) : v ∈ W := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · rw [𝓕.subsingleton_of_zero hM v 0]; exact W.zero_mem
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
  set T : Module.End ℂ A := ad u with hT
  have hTs : T ∈ stabAlg W := hW
  set Kop : Module.End ℂ A := ∑ n ∈ range K, (((n + 1 + 1).factorial : ℂ)⁻¹) • T ^ n with hKop
  have hD : ∀ w, dexpOp (K + 1) u w = (1 + T * Kop) w := by
    intro w
    rw [dexpOp, sum_range_succ', hKop, mul_sum]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.one_apply,
      zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, one_smul, Module.End.mul_apply]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [pow_succ', Module.End.mul_apply, map_smul]
  have hcomm : Commute T Kop :=
    Commute.sum_right _ _ _ fun n _ => ((Commute.refl T).pow_right n).smul_right _
  have hnil : (T * Kop) ^ (K + 1) = 0 := by
    rw [hcomm.mul_pow, 𝓕.ad_pow_eq_zero hu, zero_mul]
  have hKs : Kop ∈ stabAlg W :=
    Subalgebra.sum_mem _ fun n _ => Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hTs n) _
  set Dinv : Module.End ℂ A := ∑ i ∈ range (K + 1), (-(T * Kop)) ^ i with hDinv
  have hDinvs : Dinv ∈ stabAlg W :=
    Subalgebra.sum_mem _ fun i _ => Subalgebra.pow_mem _ (Subalgebra.neg_mem _
      (Subalgebra.mul_mem _ hTs hKs)) i
  have hinv : Dinv * (1 + T * Kop) = 1 := by
    have h := geom_sum_mul_neg (-(T * Kop)) (K + 1)
    have h2 : (-(T * Kop)) ^ (K + 1) = 0 :=
      (neg_pow (T * Kop) (K + 1)).trans (by rw [hnil, mul_zero])
    have h3 : (1 : Module.End ℂ A) - -(T * Kop) = 1 + T * Kop := sub_neg_eq_add 1 (T * Kop)
    rw [h2, sub_zero, h3] at h
    exact h
  have hv' : v = Dinv (dexpOp (K + 1) u v) := by
    rw [hD, ← Module.End.mul_apply, hinv, Module.End.one_apply]
  rw [hv']
  exact hDinvs _ hv

/-- **(BCH-q)**, two factors. -/
theorem nlog_nexp_mul_nexp_mem {L : Submodule ℂ A} (hL : BrClosed L) (hL1 : L ≤ 𝓕.F 1)
    {x y : A} (hx : x ∈ L) (hy : y ∈ L) : nlog M (nexp M x * nexp M y) ∈ L := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · rw [𝓕.subsingleton_of_zero hM (nlog M _) 0]; exact L.zero_mem
  have hx1 := hL1 hx
  have hy1 := hL1 hy
  -- the curve `g(t) = exp(x) exp(t y)` and `Z = log g`
  set yt : Polynomial A := C y * X with hyt
  have hyt1 : yt ∈ 𝓕.poly.F 1 := C_mul_X_mem_polyF 𝓕 hy1
  set g : Polynomial A := C (nexp M x) * nexp M yt with hg
  have hg1 : g - 1 ∈ 𝓕.poly.F 1 := by
    have ha : C (nexp M x) - 1 ∈ 𝓕.poly.F 1 := by
      rw [← C_1, ← C_sub]; exact C_mem_polyF 𝓕 (𝓕.nexp_sub_one_mem hM hx1)
    have hb : nexp M yt - 1 ∈ 𝓕.poly.F 1 := 𝓕.poly.nexp_sub_one_mem hM hyt1
    have e : g - 1 = (C (nexp M x) - 1) * (nexp M yt - 1) + (C (nexp M x) - 1) +
        (nexp M yt - 1) := by
      rw [hg]; noncomm_ring
    rw [e]
    exact add_mem (add_mem (𝓕.poly.anti (by norm_num) (𝓕.poly.mul_mem ha hb)) ha) hb
  set Z : Polynomial A := nlog M g with hZ
  have hZ1 : Z ∈ 𝓕.poly.F 1 := 𝓕.poly.nlog_mem hg1
  have hgZ : nexp M Z = g := nexp_nlog' (𝓕.poly.pow_eq_zero hg1)
  -- `g' = g y`
  have hdyt : derivative yt = C y := by
    rw [hyt, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X, mul_one]
  have hcomm : Commute (C y) yt := (Commute.refl (C y)).mul_right (commute_X (C y)).symm
  have hdexp : dexpOp M yt (C y) = C y := by
    rw [dexpOp, sum_eq_single 0]
    · simp
    · intro n _ hn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [pow_succ, Module.End.mul_apply, ad_apply, hcomm.symm.eq, sub_self, map_zero, smul_zero]
    · intro h; exact absurd (mem_range.2 hM) h
  have hderg : derivative g = g * C y := by
    rw [hg, derivative_mul, derivative_C, zero_mul, zero_add, derivative_nexp 𝓕 hyt1, hdyt,
      hdexp, (commute_nexp_right hcomm M).eq, mul_assoc]
  have hderZ : derivative g = dexpOp M Z (derivative Z) * g := by
    rw [← hgZ]; exact derivative_nexp 𝓕 hZ1
  -- `Φ(ad Z)(Z') = e^{ad Z} y`
  have hD : dexpOp M Z (derivative Z) = nexp M (ad Z) (C y) := by
    have h1 : dexpOp M Z (derivative Z) * g * nexp M (-Z) = g * C y * nexp M (-Z) := by
      rw [← hderZ, hderg]
    rw [mul_assoc, ← hgZ, nexp_mul_nexp_neg (𝓕.poly.pow_eq_zero hZ1), mul_one, hgZ] at h1
    rw [h1, ← hgZ]
    exact 𝓕.poly.nexp_mul_mul_nexp_neg hZ1 (C y)
  -- the coefficients of `Z`
  have hZ0 : Z.coeff 0 = x := by
    have hs : ∀ a : A, Commute a 0 := fun a => Commute.zero_right a
    have h := map_nlog (evC 0 hs) M g
    rw [coeff_zero_eq_eval_zero, ← evC_apply 0 hs, h, hg, map_mul, map_nexp, evC_C, hyt,
      map_mul, evC_C, evC_X, mul_zero, nexp_zero hM, mul_one]
    exact nlog_nexp (𝓕.pow_eq_zero hx1)
  have key : ∀ r, ∀ j ≤ r, Z.coeff j ∈ L := by
    intro r
    induction r with
    | zero =>
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [hZ0]; exact hx
    | succ r ih =>
      intro j hj
      rcases Nat.lt_or_ge j (r + 1) with hj' | hj'
      · exact ih j (by omega)
      obtain rfl : j = r + 1 := by omega
      have hW : ∀ w ∈ lowL L r, ad Z w ∈ lowL L r := fun w hw => ad_mem_lowL hL ih hw
      have hE : nexp M (ad Z) (C y) ∈ lowL L r := by
        have hs : nexp M (ad Z) ∈ stabAlg (lowL L r) :=
          Subalgebra.sum_mem _ fun n _ => Subalgebra.smul_mem _
            (Subalgebra.pow_mem _ (show ad Z ∈ stabAlg (lowL L r) from hW) n) _
        exact hs _ (C_mem_lowL hy r)
      rw [← hD] at hE
      have hZ' := 𝓕.poly.mem_of_dexpOp_mem hZ1 hW hE
      exact coeff_succ_mem_of_derivative (hZ' r le_rfl)
  -- the value at `t = 1`
  have hs1 : ∀ a : A, Commute a 1 := fun a => Commute.one_right a
  have h := map_nlog (evC 1 hs1) M g
  rw [hg, map_mul, map_nexp, evC_C, hyt, map_mul, evC_C, evC_X, mul_one] at h
  rw [← h, ← hZ, evC_apply, eval_eq_sum_range]
  exact sum_mem fun i _ => by rw [one_pow, mul_one]; exact key i i le_rfl

/-- A finite product of exponentials of elements of `F 1` is in `1 + F 1`. -/
theorem prod_nexp_sub_one_mem (hM : 0 < M) (l : List A) (hl : ∀ x ∈ l, x ∈ 𝓕.F 1) :
    (l.map (nexp M)).prod - 1 ∈ 𝓕.F 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    have ha := 𝓕.nexp_sub_one_mem hM (hl a (by simp))
    have hb := ih fun x hx => hl x (by simp [hx])
    have e : nexp M a * (l.map (nexp M)).prod - 1 = (nexp M a - 1) * ((l.map (nexp M)).prod - 1) +
        (nexp M a - 1) + ((l.map (nexp M)).prod - 1) := by noncomm_ring
    rw [e]
    exact add_mem (add_mem (𝓕.anti (by norm_num) (𝓕.mul_mem ha hb)) ha) hb

/-- **(BCH-q)**: the logarithm of a finite product of exponentials of elements of `L`. -/
theorem nlog_prod_nexp_mem {L : Submodule ℂ A} (hL : BrClosed L) (hL1 : L ≤ 𝓕.F 1)
    (l : List A) (hl : ∀ x ∈ l, x ∈ L) : nlog M (l.map (nexp M)).prod ∈ L := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · rw [𝓕.subsingleton_of_zero hM (nlog M _) 0]; exact L.zero_mem
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, nlog]
    refine sum_mem fun n _ => ?_
    rw [sub_self]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [zero_pow hn.ne', smul_zero]; exact L.zero_mem
  | cons a l ih =>
    have hz := ih fun x hx => hl x (by simp [hx])
    have hP := 𝓕.prod_nexp_sub_one_mem hM l fun x hx => hL1 (hl x (by simp [hx]))
    rw [List.map_cons, List.prod_cons, ← nexp_nlog' (𝓕.pow_eq_zero hP)]
    exact 𝓕.nlog_nexp_mul_nexp_mem hL hL1 (hl a (by simp)) hz

end NilFil

end PositiveSplitting.UN
