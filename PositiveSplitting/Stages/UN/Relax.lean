/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.Lie
public import PositiveSplitting.Part1.Induction

@[expose] public section

/-!
# The relaxed system and Lemma 8.4 (Section 8 of the paper)

A piece is `exp(μ X(w))`, `X(w) = Y + ∑_j w_j Z_j`, with a time `μ ∈ ℕ` (integer
times) and values `w ∈ ℂ^k`. A relaxed product is a list of pieces.

* `sig_xw`, `sig_rprod`: `σ_ν` maps the piece `(μ, w)` to `(μ, ν w)`; `rprod_sigL_zero`:
  `σ_0` of a relaxed product of time `c` is `exp(c Y)`.
* `hasOrder_rootL` (Lemma 8.4, Section 8 of the paper, Section 8 of the paper): the product
  of the `m + 2` images `σ_{ω^j}(P)`, `ω = exp(2πi/(m+2))`, of an element `P` of order `m` has order
  `m + 1`. This is one round of Prop:a0 of Beauchard, Laurent, Marbach (arXiv 2407.02127, Sec. 5.4).
-/

namespace PositiveSplitting.UN

open Finset

variable {k N : ℕ}

/-- `∑_j δ_j Z_j`. -/
noncomputable def xz (k N : ℕ) (δ : Fin k → ℂ) : TA k N := ∑ j, δ j • zl k N j

/-- `X(w) = Y + ∑_j w_j Z_j`. -/
noncomputable def xw (k N : ℕ) (w : Fin k → ℂ) : TA k N := ysum k N + xz k N w

/-- A piece: a time and values. -/
abbrev Piece (k : ℕ) := ℕ × (Fin k → ℂ)

/-- `exp(μ X(w))`. -/
noncomputable def piece (k N : ℕ) (q : Piece k) : TA k N := texp k N ((q.1 : ℂ) • xw k N q.2)

/-- The relaxed product of a list of pieces. -/
noncomputable def rprod (k N : ℕ) (Q : List (Piece k)) : TA k N := (Q.map (piece k N)).prod

/-- The time of a list of pieces. -/
def rtime (Q : List (Piece k)) : ℕ := (Q.map Prod.fst).sum

/-- `σ_ν` on a list of pieces. -/
def sigL (ν : ℂ) (Q : List (Piece k)) : List (Piece k) := Q.map fun q => (q.1, ν • q.2)

theorem xz_mem_lieI (δ : Fin k → ℂ) : xz k N δ ∈ lieI k N :=
  sum_mem fun j _ => Submodule.smul_mem _ _ (zl_mem_lieI j)

theorem xz_mem_lieL (δ : Fin k → ℂ) : xz k N δ ∈ lieL k N := lieI_le_lieL (xz_mem_lieI δ)

theorem xw_mem_lieL (w : Fin k → ℂ) : xw k N w ∈ lieL k N :=
  add_mem ysum_mem_lieL (xz_mem_lieL w)

theorem xw_mem_tfil (w : Fin k → ℂ) : xw k N w ∈ tfil k N 1 := lieL_le_tfil (xw_mem_lieL w)

theorem xz_zero : xz k N 0 = 0 := by simp [xz]

theorem xw_zero : xw k N 0 = ysum k N := by simp [xw, xz_zero]

theorem xz_add (δ δ' : Fin k → ℂ) : xz k N (δ + δ') = xz k N δ + xz k N δ' := by
  simp [xz, add_smul, sum_add_distrib]

theorem xz_smul (c : ℂ) (δ : Fin k → ℂ) : xz k N (c • δ) = c • xz k N δ := by
  simp [xz, smul_sum, smul_smul]

theorem rprod_nil : rprod k N [] = 1 := by simp [rprod]

theorem rprod_cons (q : Piece k) (Q : List (Piece k)) :
    rprod k N (q :: Q) = piece k N q * rprod k N Q := by simp [rprod]

theorem rprod_append (Q Q' : List (Piece k)) :
    rprod k N (Q ++ Q') = rprod k N Q * rprod k N Q' := by simp [rprod]

theorem rtime_append (Q Q' : List (Piece k)) : rtime (Q ++ Q') = rtime Q + rtime Q' := by
  simp [rtime]

theorem rprod_flatMap {α : Type*} (l : List α) (f : α → List (Piece k)) :
    rprod k N (l.flatMap f) = (l.map fun a => rprod k N (f a)).prod := by
  induction l with
  | nil => simp [rprod_nil]
  | cons a l ih => rw [List.flatMap_cons, rprod_append, ih, List.map_cons, List.prod_cons]

theorem rtime_flatMap {α : Type*} (l : List α) (f : α → List (Piece k)) :
    rtime (l.flatMap f) = (l.map fun a => rtime (f a)).sum := by
  induction l with
  | nil => simp [rtime]
  | cons a l ih => rw [List.flatMap_cons, rtime_append, ih, List.map_cons, List.sum_cons]

theorem rtime_sigL (ν : ℂ) (Q : List (Piece k)) : rtime (sigL ν Q) = rtime Q := by
  simp [rtime, sigL, Function.comp_def]

theorem sigL_one (Q : List (Piece k)) : sigL 1 Q = Q := by
  simp [sigL]

/-! ### `σ_ν` on pieces -/

theorem sig_zl (hk : k ≠ 0) (ν : ℂ) (j : Fin k) : sig k N ν (zl k N j) = ν • zl k N j := by
  rw [zl, map_sub, map_smul, sig_xl, sig_ysum hk, sigImg, add_sub_cancel_left]
  rfl

theorem sig_xz (hk : k ≠ 0) (ν : ℂ) (δ : Fin k → ℂ) :
    sig k N ν (xz k N δ) = xz k N (ν • δ) := by
  simp only [xz, map_sum, map_smul, sig_zl hk, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem sig_xw (hk : k ≠ 0) (ν : ℂ) (w : Fin k → ℂ) :
    sig k N ν (xw k N w) = xw k N (ν • w) := by
  rw [xw, map_add, sig_ysum hk, sig_xz hk, xw]

theorem sig_piece (hk : k ≠ 0) (ν : ℂ) (q : Piece k) :
    sig k N ν (piece k N q) = piece k N (q.1, ν • q.2) := by
  rw [piece, map_texp, map_smul, sig_xw hk, piece]

theorem sig_rprod (hk : k ≠ 0) (ν : ℂ) (Q : List (Piece k)) :
    sig k N ν (rprod k N Q) = rprod k N (sigL ν Q) := by
  rw [rprod, map_list_prod, List.map_map, rprod, sigL, List.map_map]
  congr 1
  exact List.map_congr_left fun q _ => sig_piece hk ν q

theorem rprod_sigL_zero (Q : List (Piece k)) :
    rprod k N (sigL 0 Q) = texp k N ((rtime Q : ℂ) • ysum k N) := by
  have h1 : rprod k N (sigL 0 Q) =
      ((Q.map fun q => (q.1 : ℂ)).map fun a => texp k N (a • ysum k N)).prod := by
    simp [rprod, sigL, piece, xw_zero, List.map_map, Function.comp_def]
  have h2 : (rtime Q : ℂ) = (Q.map fun q => (q.1 : ℂ)).sum := by
    simp [rtime, Nat.cast_list_sum, List.map_map, Function.comp_def]
  rw [h1, h2, prod_texp_smul_ysum]

/-! ### Lemma 8.4 -/

/-- One round: `σ_{ω^0}(Q) ⋯ σ_{ω^{m+1}}(Q)`, `ω = exp(2πi/(m+2))`. -/
noncomputable def rootL (m : ℕ) (Q : List (Piece k)) : List (Piece k) :=
  (List.finRange (m + 2)).flatMap fun j : Fin (m + 2) => sigL (omega (m + 2) ^ (j : ℕ)) Q

theorem rootL_eq_append (m : ℕ) (Q : List (Piece k)) :
    ∃ R, rootL m Q = Q ++ R := by
  refine ⟨(List.map Fin.succ (List.finRange (m + 1))).flatMap
    fun j : Fin (m + 2) => sigL (omega (m + 2) ^ (j : ℕ)) Q, ?_⟩
  rw [rootL, List.finRange_succ, List.flatMap_cons, Fin.val_zero, pow_zero, sigL_one]

theorem rtime_rootL (m : ℕ) (Q : List (Piece k)) : rtime (rootL m Q) = (m + 2) * rtime Q := by
  rw [rootL, rtime_flatMap]
  simp [rtime_sigL, List.sum_replicate, List.length_finRange]

theorem rprod_rootL (hk : k ≠ 0) (m : ℕ) (Q : List (Piece k)) :
    rprod k N (rootL m Q) =
      ((List.finRange (m + 2)).map fun j : Fin (m + 2) =>
        sig k N (omega (m + 2) ^ (j : ℕ)) (rprod k N Q)).prod := by
  rw [rootL, rprod_flatMap]
  congr 1
  exact List.map_congr_left fun j _ => (sig_rprod hk _ Q).symm

/-- **Lemma 8.4**: one round raises the order by one. -/
theorem hasOrder_rootL (hk : k ≠ 0) {m : ℕ} {Q : List (Piece k)}
    (hQ : HasOrder m (rtime Q : ℂ) (rprod k N Q)) :
    HasOrder (m + 1) (rtime (rootL m Q) : ℂ) (rprod k N (rootL m Q)) := by
  set P := rprod k N Q with hP
  set c : ℂ := (rtime Q : ℂ) with hc
  obtain ⟨h1, h2⟩ := hasOrder_list_prod (m := m) (List.finRange (m + 2))
    (fun j : Fin (m + 2) => sig k N (omega (m + 2) ^ (j : ℕ)) P) (fun _ => c)
    fun j _ => hQ.sig hk _
  have htime : ((List.finRange (m + 2)).map fun _ => c).sum = (rtime (rootL m Q) : ℂ) := by
    rw [rtime_rootL, List.map_const', List.sum_replicate, List.length_finRange, nsmul_eq_mul, hc]
    push_cast; ring
  rw [htime] at h1 h2
  rw [rprod_rootL hk, hasOrder_succ_iff]
  refine ⟨h1, ?_⟩
  rw [h2]
  have hsum : ((List.finRange (m + 2)).map fun j : Fin (m + 2) =>
      err m c (sig k N (omega (m + 2) ^ (j : ℕ)) P)).sum =
      ∑ j ∈ range (m + 2), sig k N (1 * omega (m + 2) ^ j) (err m c P) := by
    rw [← List.ofFn_eq_map, List.sum_ofFn, Fin.sum_univ_eq_sum_range
      (fun j => err m c (sig k N (omega (m + 2) ^ j) P)) (m + 2)]
    refine sum_congr rfl fun j _ => ?_
    rw [err_sig hk, one_mul]
  rw [hsum, (isPolyFn_sig (err_mem_tgr m c P)).sum_roots (by omega) 1, ← err_sig hk,
    sig_rprod hk, rprod_sigL_zero, err_texp_ysum, smul_zero]

end PositiveSplitting.UN
