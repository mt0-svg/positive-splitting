/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Part1.Exp

@[expose] public section

/-!
# Order, time and error

In `TA k N`, with `Y = ∑ j, xl j` (`ysum`): `P` has order `m` and time `c` (`HasOrder m c P`) when
`P - texp (c • Y)` has no term of degree below `m + 1`; its error `err m c P` is the degree `m + 1`
part of `P - texp (c • Y)`.

* `hasOrder_succ_iff`: order `m + 1` is order `m` with error `0`.
* `hasOrder_mul`, `err_mul` (errors add): orders add up, times add up, errors add up.
* `prod_texp_sub_one_sub_sum_mem`: a product of exponentials of elements without constant term
  is `1 + (sum of them)` up to degree `2`; so its order-one time is read on the degree one part
  (`hasOrder_one_iff`).
-/

namespace PositiveSplitting

open Finset

variable {k N : ℕ}

/-- `Y = X_1 + ... + X_k` in `TA k N`. -/
noncomputable def ysum (k N : ℕ) : TA k N := ∑ j, xl k N j

theorem ysum_mem_tgr : ysum k N ∈ tgr k N 1 := sum_mem fun j _ => xl_mem_tgr j

theorem mem_tfil_one_of_mem_tgr_one {x : TA k N} (hx : x ∈ tgr k N 1) : x ∈ tfil k N 1 :=
  tgr_le_tfil 1 hx

theorem ysum_mem_tfil : ysum k N ∈ tfil k N 1 := mem_tfil_one_of_mem_tgr_one ysum_mem_tgr

theorem smul_ysum_mem_tfil (c : ℂ) : c • ysum k N ∈ tfil k N 1 :=
  Submodule.smul_mem _ c ysum_mem_tfil

/-- `P` agrees with `texp (c • Y)` up to degree `m`. -/
def HasOrder (m : ℕ) (c : ℂ) (P : TA k N) : Prop :=
  P - texp k N (c • ysum k N) ∈ tfil k N (m + 1)

/-- The degree `m + 1` part of `P - texp (c • Y)`. -/
noncomputable def err (m : ℕ) (c : ℂ) (P : TA k N) : TA k N :=
  proj k N (m + 1) (P - texp k N (c • ysum k N))

theorem err_mem_tgr (m : ℕ) (c : ℂ) (P : TA k N) : err m c P ∈ tgr k N (m + 1) :=
  proj_mem_tgr _ _

theorem hasOrder_succ_iff {m : ℕ} {c : ℂ} {P : TA k N} :
    HasOrder (m + 1) c P ↔ HasOrder m c P ∧ err m c P = 0 := by
  constructor
  · intro h
    exact ⟨tfil_anti (Nat.le_succ _) h, proj_eq_zero_of_mem_tfil_succ h⟩
  · rintro ⟨h, h0⟩
    exact mem_tfil_succ_of_proj_eq_zero h h0

theorem HasOrder.mono {m m' : ℕ} (h : m' ≤ m) {c : ℂ} {P : TA k N} (hP : HasOrder m c P) :
    HasOrder m' c P :=
  tfil_anti (by omega) hP

theorem texp_sub_one_mem {x : TA k N} (hx : x ∈ tfil k N 1) : texp k N x - 1 ∈ tfil k N 1 := by
  have h := add_mem (tfil_anti (by norm_num) (texp_sub_one_sub_mem hx)) hx
  rwa [sub_add_cancel] at h

theorem texp_add_ysum (c c' : ℂ) :
    texp k N ((c + c') • ysum k N) = texp k N (c • ysum k N) * texp k N (c' • ysum k N) := by
  rw [add_smul]
  exact texp_add_of_commute (smul_ysum_mem_tfil c) (smul_ysum_mem_tfil c')
    ((Commute.refl _).smul_left c |>.smul_right c')

/-- The decomposition behind (errors add). -/
theorem mul_sub_texp_eq {m : ℕ} {c c' : ℂ} {P Q : TA k N} (hP : HasOrder m c P)
    (hQ : HasOrder m c' Q) :
    ∃ r ∈ tfil k N (m + 2), P * Q - texp k N ((c + c') • ysum k N) =
      (P - texp k N (c • ysum k N)) + (Q - texp k N (c' • ysum k N)) + r := by
  set E := texp k N (c • ysum k N)
  set E' := texp k N (c' • ysum k N)
  set D := P - E
  set D' := Q - E'
  have hE : E - 1 ∈ tfil k N 1 := texp_sub_one_mem (smul_ysum_mem_tfil c)
  have hE' : E' - 1 ∈ tfil k N 1 := texp_sub_one_mem (smul_ysum_mem_tfil c')
  refine ⟨(E - 1) * D' + D * (E' - 1) + D * D', ?_, ?_⟩
  · refine add_mem (add_mem ?_ ?_) ?_
    · have := mul_mem_tfil (d := 1) (e := m + 1) hE hQ
      rwa [show 1 + (m + 1) = m + 2 by omega] at this
    · exact mul_mem_tfil (d := m + 1) (e := 1) hP hE'
    · exact tfil_anti (by omega) (mul_mem_tfil hP hQ)
  · rw [texp_add_ysum]
    have hPe : P = E + D := by simp [D]
    have hQe : Q = E' + D' := by simp [D']
    rw [hPe, hQe]
    noncomm_ring

/-- (errors add), orders. -/
theorem HasOrder.mul {m : ℕ} {c c' : ℂ} {P Q : TA k N} (hP : HasOrder m c P)
    (hQ : HasOrder m c' Q) : HasOrder m (c + c') (P * Q) := by
  obtain ⟨r, hr, h⟩ := mul_sub_texp_eq hP hQ
  rw [HasOrder, h]
  exact add_mem (add_mem hP hQ) (tfil_anti (by omega) hr)

/-- (errors add), errors. -/
theorem err_mul {m : ℕ} {c c' : ℂ} {P Q : TA k N} (hP : HasOrder m c P)
    (hQ : HasOrder m c' Q) : err m (c + c') (P * Q) = err m c P + err m c' Q := by
  obtain ⟨r, hr, h⟩ := mul_sub_texp_eq hP hQ
  rw [err, h, map_add, map_add, proj_eq_zero_of_mem_tfil_succ hr, add_zero]
  rfl

theorem hasOrder_one_texp_ysum (c : ℂ) (m : ℕ) : HasOrder m c (texp k N (c • ysum k N)) := by
  rw [HasOrder, sub_self]; exact zero_mem _

theorem err_texp_ysum (c : ℂ) (m : ℕ) : err m c (texp k N (c • ysum k N)) = 0 := by
  rw [err, sub_self, map_zero]

theorem mul_sub_one_sub_add_eq {R : Type*} [Ring R] (a b x s : R) :
    a * b - 1 - (x + s) = (a - 1 - x) + (b - 1 - s) + (a - 1) * (b - 1) := by noncomm_ring

/-- A product of exponentials is `1` plus the sum of the exponents, up to degree `2`. -/
theorem prod_texp_sub_one_sub_sum_mem (L : List (TA k N)) (hL : ∀ x ∈ L, x ∈ tfil k N 1) :
    (L.map (texp k N)).prod - 1 - L.sum ∈ tfil k N 2 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx := hL x (by simp)
    have hL' : ∀ y ∈ L, y ∈ tfil k N 1 := fun y hy => hL y (by simp [hy])
    have h1 := texp_sub_one_sub_mem hx
    have h2 := ih hL'
    have hS : L.sum ∈ tfil k N 1 := list_sum_mem (fun y hy => hL' y hy)
    have hP : (L.map (texp k N)).prod - 1 ∈ tfil k N 1 := by
      have := add_mem (tfil_anti (by norm_num) h2) hS
      rwa [sub_add_cancel] at this
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have key : texp k N x * (L.map (texp k N)).prod - 1 - (x + L.sum) =
        (texp k N x - 1 - x) + ((L.map (texp k N)).prod - 1 - L.sum) +
          (texp k N x - 1) * ((L.map (texp k N)).prod - 1) := mul_sub_one_sub_add_eq _ _ _ _
    have h3 : (texp k N x - 1) * ((L.map (texp k N)).prod - 1) ∈ tfil k N (1 + 1) :=
      mul_mem_tfil (d := 1) (e := 1) (texp_sub_one_mem hx) hP
    rw [key]
    exact add_mem (add_mem h1 h2) h3

/-- Order one is read on the degree one part. -/
theorem hasOrder_one_iff {c : ℂ} {P : TA k N} {s : TA k N}
    (hP : P - 1 - s ∈ tfil k N 2) : HasOrder 1 c P ↔ s - c • ysum k N ∈ tfil k N 2 := by
  have hE := texp_sub_one_sub_mem (smul_ysum_mem_tfil (k := k) (N := N) c)
  have key : P - texp k N (c • ysum k N) =
      (P - 1 - s) - (texp k N (c • ysum k N) - 1 - c • ysum k N) + (s - c • ysum k N) := by
    abel
  rw [HasOrder, key]
  constructor
  · intro h
    have := sub_mem h (sub_mem hP hE)
    rwa [add_sub_cancel_left] at this
  · intro h
    exact add_mem (sub_mem hP hE) h

end PositiveSplitting
