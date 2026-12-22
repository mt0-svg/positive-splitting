/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Lemma 6.6, part (d) of the proof, on the arc sequences

A bang-bang profile with `n` switches has the arcs `j = 0, ..., n` of lengths `ℓ j` and slopes
`uu j = (-1)^j`. `sgm`, `gg`, `GG`, `MM` are the switch times, the values of `g`, of `G = ∫₀ g`
and of `∫₀ t g` at the start of each arc; `JJ ℓ n = Σ_j Jarc ℓ j` is `∫₀¹ g²` arc by arc
(`M1.Arcs` identifies them with the integrals). With the quadratic `Q = A + B t + C t²`,
`psi j = Q(σ_j) - G_j` and `dd j = Q'(σ_j) - g_j` (the `ψ = q - G` of part (d) of the proof of Lemma 6.6):

* `arc_step`: `Jarc j - contrib j = Phi (j+1) - Phi j`, so that
  `JJ = Σ_j contrib j` when `g = G = ∫ t g = 0` at the end (`JJ_eq_sum_contrib`);
* when `ψ` vanishes at the switches, `uu j * dd j = v` is the same at every switch
  (`e_const`), every arc contributes `v ℓ²/2 - (1/2 - u C) ℓ³/3` (`contrib_eq`), and interior
  arcs have `(1/2 - u C) ℓ = v`;
* `b4_main`: `JJ ≤ (3/32) x y` with `x = ℓ 2`, `y = ℓ 1`, from the per-arc bound
  `contrib ≤ (3/16) v L ℓ` (the difference is `(a ℓ/3)(ℓ - 3L/4)²`); `b4_five`: `JJ ≤ 3/512` for
  `n ≥ 5`; `arcs_eq_four`: `ℓ 1 = ℓ 3` for `n = 4`.
-/

namespace PositiveSplitting.M1

open Finset

noncomputable section

/-- The slope `(-1)^j` of arc `j`. -/
def uu (j : ℕ) : ℝ := (-1) ^ j

def sgm (ℓ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => sgm ℓ j + ℓ j

def gg (ℓ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => gg ℓ j + uu j * ℓ j

def GG (ℓ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => GG ℓ j + gg ℓ j * ℓ j + uu j * ℓ j ^ 2 / 2

def MM (ℓ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => MM ℓ j + sgm ℓ j * (gg ℓ j * ℓ j + uu j * ℓ j ^ 2 / 2) + gg ℓ j * ℓ j ^ 2 / 2 +
      uu j * ℓ j ^ 3 / 3

/-- `∫ g²` over arc `j`. -/
def Jarc (ℓ : ℕ → ℝ) (j : ℕ) : ℝ := gg ℓ j ^ 2 * ℓ j + uu j * gg ℓ j * ℓ j ^ 2 + ℓ j ^ 3 / 3

def JJ (ℓ : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (n + 1), Jarc ℓ j

def psi (ℓ : ℕ → ℝ) (A B C : ℝ) (j : ℕ) : ℝ :=
  A + B * sgm ℓ j + C * sgm ℓ j ^ 2 - GG ℓ j

def dd (ℓ : ℕ → ℝ) (B C : ℝ) (j : ℕ) : ℝ := B + 2 * C * sgm ℓ j - gg ℓ j

/-- `u_j ∫_{arc j} ψ`. -/
def contrib (ℓ : ℕ → ℝ) (A B C : ℝ) (j : ℕ) : ℝ :=
  uu j * (psi ℓ A B C j * ℓ j + dd ℓ B C j * ℓ j ^ 2 / 2 + (2 * C - uu j) * ℓ j ^ 3 / 6)

/-- The telescoping potential `G g - g Q + G Q' - 2 C (σ G - ∫ t g)`. -/
def Phi (ℓ : ℕ → ℝ) (A B C : ℝ) (j : ℕ) : ℝ :=
  GG ℓ j * gg ℓ j - gg ℓ j * (A + B * sgm ℓ j + C * sgm ℓ j ^ 2) +
    GG ℓ j * (B + 2 * C * sgm ℓ j) - 2 * C * (sgm ℓ j * GG ℓ j - MM ℓ j)

end

theorem uu_zero : uu 0 = 1 := by simp [uu]

theorem uu_succ (j : ℕ) : uu (j + 1) = -uu j := by simp [uu, pow_succ]

theorem uu_sq (j : ℕ) : uu j ^ 2 = 1 := by
  rw [uu, ← pow_mul, mul_comm, pow_mul]; simp

theorem uu_one : uu 1 = -1 := by simp [uu]

theorem uu_add_two (j : ℕ) : uu (j + 2) = uu j := by rw [uu_succ, uu_succ, neg_neg]

theorem sgm_eq_sum (ℓ : ℕ → ℝ) (k : ℕ) : sgm ℓ k = ∑ j ∈ range k, ℓ j := by
  induction k with
  | zero => simp [sgm]
  | succ k ih => rw [sgm, ih, sum_range_succ]

theorem gg_eq_sum (ℓ : ℕ → ℝ) (k : ℕ) : gg ℓ k = ∑ j ∈ range k, uu j * ℓ j := by
  induction k with
  | zero => simp [gg]
  | succ k ih => rw [gg, ih, sum_range_succ]

theorem arc_step (ℓ : ℕ → ℝ) (A B C : ℝ) (j : ℕ) :
    Jarc ℓ j - contrib ℓ A B C j = Phi ℓ A B C (j + 1) - Phi ℓ A B C j := by
  simp only [Jarc, contrib, Phi, psi, dd, sgm, gg, GG, MM]
  linear_combination (-ℓ j ^ 3 / 3) * uu_sq j

theorem JJ_eq_sum_contrib (ℓ : ℕ → ℝ) (A B C : ℝ) (n : ℕ) (hg : gg ℓ (n + 1) = 0)
    (hG : GG ℓ (n + 1) = 0) (hM : MM ℓ (n + 1) = 0) :
    JJ ℓ n = ∑ j ∈ range (n + 1), contrib ℓ A B C j := by
  have h := sum_range_sub (Phi ℓ A B C) (n + 1)
  have h0 : Phi ℓ A B C 0 = 0 := by simp [Phi, GG, gg, sgm, MM]
  have h1 : Phi ℓ A B C (n + 1) = 0 := by simp [Phi, hg, hG, hM]
  have e : ∑ j ∈ range (n + 1), (Jarc ℓ j - contrib ℓ A B C j) =
      ∑ j ∈ range (n + 1), (Phi ℓ A B C (j + 1) - Phi ℓ A B C j) :=
    sum_congr rfl fun j _ => arc_step ℓ A B C j
  rw [sum_sub_distrib, h, h0, h1] at e
  unfold JJ
  linarith

theorem psi_succ (ℓ : ℕ → ℝ) (A B C : ℝ) (j : ℕ) :
    psi ℓ A B C (j + 1) =
      psi ℓ A B C j + dd ℓ B C j * ℓ j + (C - uu j / 2) * ℓ j ^ 2 := by
  simp only [psi, dd, sgm, GG]; ring

theorem dd_succ (ℓ : ℕ → ℝ) (B C : ℝ) (j : ℕ) :
    dd ℓ B C (j + 1) = dd ℓ B C j + (2 * C - uu j) * ℓ j := by
  simp only [dd, sgm, gg]; ring

/-- On an interior arc (`ψ = 0` at both ends) `dd = (u/2 - C) ℓ`. -/
theorem dd_interior (ℓ : ℕ → ℝ) (A B C : ℝ) (j : ℕ) (hℓ : 0 < ℓ j)
    (h0 : psi ℓ A B C j = 0) (h1 : psi ℓ A B C (j + 1) = 0) :
    dd ℓ B C j = (uu j / 2 - C) * ℓ j := by
  rw [psi_succ, h0] at h1
  have h2 : (dd ℓ B C j - (uu j / 2 - C) * ℓ j) * ℓ j = 0 := by linear_combination h1
  have h3 := (mul_eq_zero.1 h2).resolve_right hℓ.ne'
  linarith

theorem e_const (ℓ : ℕ → ℝ) (A B C : ℝ) (n : ℕ) (hℓ : ∀ j ≤ n, 0 < ℓ j)
    (hint : ∀ j, 1 ≤ j → j ≤ n → psi ℓ A B C j = 0) :
    ∀ j, 1 ≤ j → j ≤ n → uu j * dd ℓ B C j = uu 1 * dd ℓ B C 1 := by
  intro j hj hjn
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rfl
    · have hd := dd_interior ℓ A B C k (hℓ k (by omega)) (hint k hk (by omega))
        (hint (k + 1) (by omega) hjn)
      rw [← ih hk (by omega), uu_succ, dd_succ]
      linear_combination (-2 * uu k) * hd

/-- Every arc contributes `v ℓ²/2 - (1/2 - u C) ℓ³/3`, `v = -dd 1`. -/
theorem contrib_eq (ℓ : ℕ → ℝ) (A B C : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : ∀ j ≤ n, 0 < ℓ j)
    (hint : ∀ j, 1 ≤ j → j ≤ n → psi ℓ A B C j = 0) (j : ℕ) (hj : j ≤ n) :
    contrib ℓ A B C j = -dd ℓ B C 1 * ℓ j ^ 2 / 2 - (1 / 2 - uu j * C) * ℓ j ^ 3 / 3 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h1 := hint 1 le_rfl hn
    rw [psi_succ, uu_zero] at h1
    have hd := dd_succ ℓ B C 0
    rw [uu_zero] at hd
    simp only [contrib, uu_zero]
    linear_combination ℓ 0 * h1 + (ℓ 0 ^ 2 / 2) * hd
  · have he := e_const ℓ A B C n hℓ hint j hj0 hj
    rw [uu_one] at he
    have hp := hint j hj0 hj
    simp only [contrib, hp]
    linear_combination (ℓ j ^ 2 / 2) * he + (-ℓ j ^ 3 / 6) * uu_sq j

/-- On an interior arc, `(1/2 - u C) ℓ = v`. -/
theorem interior_len (ℓ : ℕ → ℝ) (A B C : ℝ) (n : ℕ) (hℓ : ∀ j ≤ n, 0 < ℓ j)
    (hint : ∀ j, 1 ≤ j → j ≤ n → psi ℓ A B C j = 0) (j : ℕ) (hj : 1 ≤ j) (hjn : j + 1 ≤ n) :
    (1 / 2 - uu j * C) * ℓ j = -dd ℓ B C 1 := by
  have he := e_const ℓ A B C n hℓ hint j hj (by omega)
  rw [uu_one] at he
  have hd := dd_interior ℓ A B C j (hℓ j (by omega)) (hint j hj (by omega))
    (hint (j + 1) (by omega) hjn)
  linear_combination he + (-uu j) * hd + (-ℓ j / 2) * uu_sq j

theorem uu_eq_one_or (j : ℕ) : uu j = 1 ∨ uu j = -1 := by
  rcases Nat.even_or_odd j with h | h
  · left; simp [uu, h.neg_one_pow]
  · right; simp [uu, h.neg_one_pow]

/-- The two interior lengths `x = ℓ 2`, `y = ℓ 1`: `(1/2 - C) x = (1/2 + C) y = v > 0`. -/
theorem b4_setup (ℓ : ℕ → ℝ) (A B C : ℝ) (n : ℕ) (hn : 3 ≤ n) (hℓ : ∀ j ≤ n, 0 < ℓ j)
    (hint : ∀ j, 1 ≤ j → j ≤ n → psi ℓ A B C j = 0) :
    (1 / 2 - C) * ℓ 2 = -dd ℓ B C 1 ∧ (1 / 2 + C) * ℓ 1 = -dd ℓ B C 1 ∧
      -dd ℓ B C 1 * (ℓ 2 + ℓ 1) = ℓ 2 * ℓ 1 ∧ 0 < -dd ℓ B C 1 ∧ 0 < 1 / 2 - C ∧
      0 < 1 / 2 + C := by
  have h1 := interior_len ℓ A B C n hℓ hint 1 le_rfl (by omega)
  have h2 := interior_len ℓ A B C n hℓ hint 2 (by omega) (by omega)
  have hu2 : uu 2 = 1 := by simp [uu]
  rw [uu_one] at h1
  rw [hu2] at h2
  have e1 : (1 / 2 + C) * ℓ 1 = -dd ℓ B C 1 := by linear_combination h1
  have e2 : (1 / 2 - C) * ℓ 2 = -dd ℓ B C 1 := by linear_combination h2
  have hx0 := hℓ 2 (by omega)
  have hy0 := hℓ 1 (by omega)
  have hvxy : -dd ℓ B C 1 * (ℓ 2 + ℓ 1) = ℓ 2 * ℓ 1 := by
    linear_combination (-ℓ 1) * e2 + (-ℓ 2) * e1
  have hv0 : 0 < -dd ℓ B C 1 := by
    by_contra hc
    push_neg at hc
    have := mul_nonpos_of_nonpos_of_nonneg hc (add_pos hx0 hy0).le
    linarith [mul_pos hx0 hy0]
  have ha2 : 0 < 1 / 2 - C := by
    by_contra hc
    push_neg at hc
    have := mul_nonpos_of_nonpos_of_nonneg hc hx0.le
    linarith
  have ha1 : 0 < 1 / 2 + C := by
    by_contra hc
    push_neg at hc
    have := mul_nonpos_of_nonpos_of_nonneg hc hy0.le
    linarith
  exact ⟨e2, e1, hvxy, hv0, ha2, ha1⟩

theorem half_sub_pos (ℓ : ℕ → ℝ) (A B C : ℝ) (n : ℕ) (hn : 3 ≤ n) (hℓ : ∀ j ≤ n, 0 < ℓ j)
    (hint : ∀ j, 1 ≤ j → j ≤ n → psi ℓ A B C j = 0) (j : ℕ) : 0 < 1 / 2 - uu j * C := by
  obtain ⟨-, -, -, -, ha2, ha1⟩ := b4_setup ℓ A B C n hn hℓ hint
  rcases uu_eq_one_or j with h | h <;> rw [h] <;> linarith

/-- Part (d): `∫ g² ≤ (3/32) x y`, `x = ℓ 2`, `y = ℓ 1` the interior arc lengths. -/
theorem b4_main (ℓ : ℕ → ℝ) (A B C : ℝ) (n : ℕ) (hn : 3 ≤ n) (hℓ : ∀ j ≤ n, 0 < ℓ j)
    (hσ : sgm ℓ (n + 1) = 1) (hg : gg ℓ (n + 1) = 0) (hG : GG ℓ (n + 1) = 0)
    (hM : MM ℓ (n + 1) = 0) (hint : ∀ j, 1 ≤ j → j ≤ n → psi ℓ A B C j = 0) :
    JJ ℓ n ≤ 3 / 32 * (ℓ 2 * ℓ 1) := by
  obtain ⟨e2, e1, hvxy, hv0, -, -⟩ := b4_setup ℓ A B C n hn hℓ hint
  have hbound : ∀ j ≤ n, contrib ℓ A B C j ≤
      3 / 16 * -dd ℓ B C 1 * ((ℓ 2 + ℓ 1) / 2 + uu j * (ℓ 2 - ℓ 1) / 2) * ℓ j := by
    intro j hj
    rw [contrib_eq ℓ A B C n (by omega) hℓ hint j hj]
    have ha := half_sub_pos ℓ A B C n hn hℓ hint j
    have haL : (1 / 2 - uu j * C) * ((ℓ 2 + ℓ 1) / 2 + uu j * (ℓ 2 - ℓ 1) / 2) = -dd ℓ B C 1 := by
      linear_combination ((1 + uu j) / 2) * e2 + ((1 - uu j) / 2) * e1 +
        (-C * (ℓ 2 - ℓ 1) / 2) * uu_sq j
    have hℓj := (hℓ j hj).le
    have key : 3 / 16 * -dd ℓ B C 1 * ((ℓ 2 + ℓ 1) / 2 + uu j * (ℓ 2 - ℓ 1) / 2) * ℓ j -
        (-dd ℓ B C 1 * ℓ j ^ 2 / 2 - (1 / 2 - uu j * C) * ℓ j ^ 3 / 3) =
        ((1 / 2 - uu j * C) * ℓ j / 3) *
          (ℓ j - 3 * ((ℓ 2 + ℓ 1) / 2 + uu j * (ℓ 2 - ℓ 1) / 2) / 4) ^ 2 := by
      rw [← haL]; ring
    have : 0 ≤ ((1 / 2 - uu j * C) * ℓ j / 3) *
        (ℓ j - 3 * ((ℓ 2 + ℓ 1) / 2 + uu j * (ℓ 2 - ℓ 1) / 2) / 4) ^ 2 := by positivity
    linarith
  rw [JJ_eq_sum_contrib ℓ A B C n hg hG hM]
  calc ∑ j ∈ range (n + 1), contrib ℓ A B C j
      ≤ ∑ j ∈ range (n + 1),
          3 / 16 * -dd ℓ B C 1 * ((ℓ 2 + ℓ 1) / 2 + uu j * (ℓ 2 - ℓ 1) / 2) * ℓ j :=
        sum_le_sum fun j hj => hbound j (by have := mem_range.1 hj; omega)
    _ = 3 / 16 * -dd ℓ B C 1 * ((ℓ 2 + ℓ 1) / 2 * ∑ j ∈ range (n + 1), ℓ j +
          (ℓ 2 - ℓ 1) / 2 * ∑ j ∈ range (n + 1), uu j * ℓ j) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ = 3 / 32 * (ℓ 2 * ℓ 1) := by
        rw [← sgm_eq_sum, ← gg_eq_sum, hσ, hg]
        linear_combination (3 / 32) * hvxy

/-- Interior arcs of the same type have the same length. -/
theorem interior_eq (ℓ : ℕ → ℝ) (A B C : ℝ) (n : ℕ) (hn : 3 ≤ n) (hℓ : ∀ j ≤ n, 0 < ℓ j)
    (hint : ∀ j, 1 ≤ j → j ≤ n → psi ℓ A B C j = 0) (j : ℕ) (hj : 1 ≤ j) (hjn : j + 3 ≤ n) :
    ℓ (j + 2) = ℓ j := by
  have h1 := interior_len ℓ A B C n hℓ hint j hj (by omega)
  have h2 := interior_len ℓ A B C n hℓ hint (j + 2) (by omega) (by omega)
  rw [uu_add_two, ← h1] at h2
  exact mul_left_cancel₀ (half_sub_pos ℓ A B C n hn hℓ hint j).ne' h2

theorem b4_five (ℓ : ℕ → ℝ) (A B C : ℝ) (n : ℕ) (hn : 5 ≤ n) (hℓ : ∀ j ≤ n, 0 < ℓ j)
    (hσ : sgm ℓ (n + 1) = 1) (hg : gg ℓ (n + 1) = 0) (hG : GG ℓ (n + 1) = 0)
    (hM : MM ℓ (n + 1) = 0) (hint : ∀ j, 1 ≤ j → j ≤ n → psi ℓ A B C j = 0) :
    JJ ℓ n ≤ 3 / 512 := by
  have hJ := b4_main ℓ A B C n (by omega) hℓ hσ hg hG hM hint
  have h3 := interior_eq ℓ A B C n (by omega) hℓ hint 1 le_rfl (by omega)
  have h4 := interior_eq ℓ A B C n (by omega) hℓ hint 2 (by omega) (by omega)
  have hsub : ({1, 2, 3, 4} : Finset ℕ) ⊆ range (n + 1) := by
    intro j hj; simp only [mem_insert, mem_singleton] at hj; rw [mem_range]; omega
  have hsum := sum_le_sum_of_subset_of_nonneg hsub fun j hj _ =>
    (hℓ j (by have := mem_range.1 hj; omega)).le
  rw [← sgm_eq_sum, hσ] at hsum
  have h4s : ∑ j ∈ ({1, 2, 3, 4} : Finset ℕ), ℓ j = ℓ 1 + ℓ 2 + ℓ 3 + ℓ 4 := by
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    ring
  rw [h4s, h3, h4] at hsum
  have hx0 := hℓ 2 (by omega)
  have hy0 := hℓ 1 (by omega)
  nlinarith [sq_nonneg (ℓ 2 - ℓ 1)]

theorem arcs_eq_four (ℓ : ℕ → ℝ) (A B C : ℝ) (hℓ : ∀ j ≤ 4, 0 < ℓ j)
    (hint : ∀ j, 1 ≤ j → j ≤ 4 → psi ℓ A B C j = 0) : ℓ 3 = ℓ 1 :=
  interior_eq ℓ A B C 4 (by omega) hℓ hint 1 le_rfl le_rfl

end PositiveSplitting.M1
