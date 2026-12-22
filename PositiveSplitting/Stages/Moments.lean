/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Seg
public import PositiveSplitting.Stages.CS
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The moment errors of L2, segment by segment

Section 6 of the paper, "The two moment conditions on f, with errors", written with the closed
forms `segI` of `Stages.CS` (no integral). Segment `m` has length `x m`, slope `±1` for `Re D`
(`dr` at its start), slope `sg m * τ m` for `Im D` (`di`), slope `τ m` for `Im U` (`vi`), slope `1`
for `ρ` (`rh`); `P = Σ segP`, `R = Σ segR`.

* `moment0_bound`: `|Σ τ_m ∫_m Re D| ≤ T √2 √P` (the error `ε0 = ∫ Im D`).
* `moment1_bound`: `|Σ (∫_m Im U Re D + τ_m ∫_m ρ Re D - τ_m ∫_m Im U Im D)| ≤ √(8/3) T (2 √P + T √R)`
  (the error `ε1 = ∫ ρ Im D`), from `|Im U| ≤ T ρ` and `Σ ∫_m ρ^2 = 8/3`.
-/

namespace PositiveSplitting.Stages

open Finset

/-- `Im U` at node `k`. -/
noncomputable def vi (x τ : ℕ → ℝ) (k : ℕ) : ℝ := ∑ m ∈ range k, x m * τ m

theorem segP_eq_segI (x : ℕ → ℝ) (m : ℕ) :
    segP x m = segI (x m) (dr x m) (sg m) (dr x m) (sg m) := by
  unfold segP segI
  linear_combination (-(x m ^ 3 / 3)) * sg_sq m

theorem segR_eq_segI (x τ : ℕ → ℝ) (m : ℕ) :
    segR x τ m = segI (x m) (di x τ m) (sg m * τ m) (di x τ m) (sg m * τ m) := by
  unfold segR segI
  linear_combination (-(τ m ^ 2 * x m ^ 3 / 3)) * sg_sq m

theorem mom_segI_one (y : ℝ) : segI y 1 0 1 0 = y := by
  unfold segI
  ring

theorem mom_segP_nonneg (x : ℕ → ℝ) (m : ℕ) (hx : 0 ≤ x m) : 0 ≤ segP x m := by
  rw [segP_eq_segI]
  exact segI_self_nonneg _ _ _ hx

theorem mom_segR_nonneg (x τ : ℕ → ℝ) (m : ℕ) (hx : 0 ≤ x m) : 0 ≤ segR x τ m := by
  rw [segR_eq_segI]
  exact segI_self_nonneg _ _ _ hx

theorem mom_vi_succ (x τ : ℕ → ℝ) (k : ℕ) : vi x τ (k + 1) = vi x τ k + x k * τ k := by
  unfold vi
  rw [sum_range_succ]

/-- Cauchy-Schwarz on a finset for the square roots of nonnegative terms. -/
theorem mom_cs (s : Finset ℕ) (f g : ℕ → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, Real.sqrt (f i) * Real.sqrt (g i) ≤
      Real.sqrt (∑ i ∈ s, f i) * Real.sqrt (∑ i ∈ s, g i) := by
  have e1 : ∑ i ∈ s, Real.sqrt (f i) ^ 2 = ∑ i ∈ s, f i :=
    Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hf i hi))
  have e2 : ∑ i ∈ s, Real.sqrt (g i) ^ 2 = ∑ i ∈ s, g i :=
    Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hg i hi))
  have h : ∑ i ∈ s, Real.sqrt (f i) * Real.sqrt (g i) ≤
      Real.sqrt (∑ i ∈ s, Real.sqrt (f i) ^ 2) * Real.sqrt (∑ i ∈ s, Real.sqrt (g i) ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt s (fun i => Real.sqrt (f i)) (fun i => Real.sqrt (g i))
  rw [e1, e2] at h
  exact h

/-- Segment bound: `segI x v τ v τ ≤ T^2 * segI x r 1 r 1` when `|v| ≤ T r` and
`|v + x τ| ≤ T (r + x)`. -/
theorem mom_seg_bound (x τ v r T : ℝ) (hx : 0 ≤ x) (hT : 0 ≤ T) (hr : 0 ≤ r)
    (hv : |v| ≤ T * r) (hv' : |v + x * τ| ≤ T * (r + x)) :
    segI x v τ v τ ≤ T ^ 2 * segI x r 1 r 1 := by
  have e1 : segI x v τ v τ = x / 3 * (v ^ 2 + v * (v + x * τ) + (v + x * τ) ^ 2) := by
    unfold segI
    ring
  have e2 : segI x r 1 r 1 = x / 3 * (r ^ 2 + r * (r + x) + (r + x) ^ 2) := by
    unfold segI
    ring
  have h1 : v ^ 2 ≤ (T * r) ^ 2 := sq_le_sq' (abs_le.mp hv).1 (abs_le.mp hv).2
  have h2 : (v + x * τ) ^ 2 ≤ (T * (r + x)) ^ 2 :=
    sq_le_sq' (abs_le.mp hv').1 (abs_le.mp hv').2
  have h3 : v * (v + x * τ) ≤ T * r * (T * (r + x)) :=
    le_trans (le_abs_self _) (by
      rw [abs_mul]
      exact mul_le_mul hv hv' (abs_nonneg _) (mul_nonneg hT hr))
  have key : v ^ 2 + v * (v + x * τ) + (v + x * τ) ^ 2 ≤
      T ^ 2 * (r ^ 2 + r * (r + x) + (r + x) ^ 2) := by
    nlinarith [h1, h2, h3]
  have hx3 : 0 ≤ x / 3 := div_nonneg hx (by norm_num)
  rw [e1, e2]
  calc x / 3 * (v ^ 2 + v * (v + x * τ) + (v + x * τ) ^ 2)
      ≤ x / 3 * (T ^ 2 * (r ^ 2 + r * (r + x) + (r + x) ^ 2)) :=
        mul_le_mul_of_nonneg_left key hx3
    _ = T ^ 2 * (x / 3 * (r ^ 2 + r * (r + x) + (r + x) ^ 2)) := by ring

theorem mom_vi_bound (M : ℕ) (x τ : ℕ → ℝ) (T : ℝ) (hx : ∀ m < M, 0 < x m)
    (hτ : ∀ m < M, |τ m| ≤ T) :
    ∀ k, k ≤ M → |vi x τ k| ≤ T * rh x k ∧ 0 ≤ rh x k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [vi, rh]
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hxk : 0 < x k := hx k (by omega)
    have hτk : |τ k| ≤ T := hτ k (by omega)
    rw [mom_vi_succ, rh_succ]
    refine ⟨?_, by linarith⟩
    calc |vi x τ k + x k * τ k| ≤ |vi x τ k| + |x k * τ k| := abs_add_le _ _
      _ ≤ T * rh x k + x k * T := by
        apply add_le_add h1
        rw [abs_mul, abs_of_pos hxk]
        exact mul_le_mul_of_nonneg_left hτk hxk.le
      _ = T * (rh x k + x k) := by ring

theorem mom_abs3 (a b c : ℝ) : |a + b - c| ≤ |a| + |b| + |c| := by
  rw [abs_le]
  constructor <;>
    linarith [neg_abs_le a, neg_abs_le b, neg_abs_le c, le_abs_self a, le_abs_self b,
      le_abs_self c, neg_le_abs a, neg_le_abs b, neg_le_abs c]

theorem moment0_bound (M : ℕ) (x τ : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T) (hx : ∀ m < M, 0 < x m)
    (hτ : ∀ m < M, |τ m| ≤ T) (hsum : rh x M = 2) :
    |∑ m ∈ range M, τ m * segI (x m) (dr x m) (sg m) 1 0| ≤
      T * Real.sqrt 2 * Real.sqrt (∑ m ∈ range M, segP x m) := by
  have hxsum : ∑ m ∈ range M, x m = 2 := hsum
  have hA : ∀ m ∈ range M, |τ m * segI (x m) (dr x m) (sg m) 1 0| ≤
      T * (Real.sqrt (segP x m) * Real.sqrt (x m)) := by
    intro m hm
    have hm' : m < M := mem_range.mp hm
    have h1 := abs_segI_le (x m) (dr x m) (sg m) 1 0 (hx m hm').le
    rw [← segP_eq_segI x m, mom_segI_one] at h1
    rw [abs_mul]
    exact mul_le_mul (hτ m hm') h1 (abs_nonneg _) hT
  have hcs : ∑ m ∈ range M, Real.sqrt (segP x m) * Real.sqrt (x m) ≤
      Real.sqrt (∑ m ∈ range M, segP x m) * Real.sqrt (∑ m ∈ range M, x m) :=
    mom_cs (range M) (segP x) x
      (fun i hi => mom_segP_nonneg x i (hx i (mem_range.mp hi)).le)
      (fun i hi => (hx i (mem_range.mp hi)).le)
  calc |∑ m ∈ range M, τ m * segI (x m) (dr x m) (sg m) 1 0|
      ≤ ∑ m ∈ range M, |τ m * segI (x m) (dr x m) (sg m) 1 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ range M, T * (Real.sqrt (segP x m) * Real.sqrt (x m)) :=
        Finset.sum_le_sum hA
    _ = T * ∑ m ∈ range M, Real.sqrt (segP x m) * Real.sqrt (x m) := by
        rw [Finset.mul_sum]
    _ ≤ T * (Real.sqrt (∑ m ∈ range M, segP x m) * Real.sqrt (∑ m ∈ range M, x m)) :=
        mul_le_mul_of_nonneg_left hcs hT
    _ = T * Real.sqrt 2 * Real.sqrt (∑ m ∈ range M, segP x m) := by
        rw [hxsum]
        ring

theorem moment1_bound (M : ℕ) (x τ : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T) (hx : ∀ m < M, 0 < x m)
    (hτ : ∀ m < M, |τ m| ≤ T) (hsum : rh x M = 2) :
    |∑ m ∈ range M, (segI (x m) (vi x τ m) (τ m) (dr x m) (sg m) +
        τ m * segI (x m) (rh x m) 1 (dr x m) (sg m) -
        τ m * segI (x m) (vi x τ m) (τ m) (di x τ m) (sg m * τ m))| ≤
      Real.sqrt (8 / 3) * T * (2 * Real.sqrt (∑ m ∈ range M, segP x m) +
        T * Real.sqrt (∑ m ∈ range M, segR x τ m)) := by
  have hvb := mom_vi_bound M x τ T hx hτ
  have hρsum : ∑ m ∈ range M, segI (x m) (rh x m) 1 (rh x m) 1 = 8 / 3 := by
    have hρ : ∀ m, segI (x m) (rh x m) 1 (rh x m) 1 =
        (rh x (m + 1) ^ 3 - rh x m ^ 3) / 3 := by
      intro m
      rw [rh_succ]
      unfold segI
      ring
    have htel : ∑ m ∈ range M, (rh x (m + 1) ^ 3 - rh x m ^ 3) = rh x M ^ 3 - rh x 0 ^ 3 :=
      Finset.sum_range_sub (fun m => rh x m ^ 3) M
    simp only [hρ]
    rw [← Finset.sum_div, htel, hsum, rh_zero]
    norm_num
  have hVV_le : ∀ m ∈ range M, segI (x m) (vi x τ m) (τ m) (vi x τ m) (τ m) ≤
      T ^ 2 * segI (x m) (rh x m) 1 (rh x m) 1 := by
    intro m hm
    have hm' : m < M := mem_range.mp hm
    have h2 := (hvb (m + 1) (by omega)).1
    rw [mom_vi_succ, rh_succ] at h2
    exact mom_seg_bound (x m) (τ m) (vi x τ m) (rh x m) T (hx m hm').le hT
      (hvb m (by omega)).2 (hvb m (by omega)).1 h2
  have hVV_sum : ∑ m ∈ range M, segI (x m) (vi x τ m) (τ m) (vi x τ m) (τ m) ≤
      T ^ 2 * (8 / 3) := by
    rw [← hρsum, Finset.mul_sum]
    exact Finset.sum_le_sum hVV_le
  have hVV_sqrt : Real.sqrt (∑ m ∈ range M, segI (x m) (vi x τ m) (τ m) (vi x τ m) (τ m)) ≤
      T * Real.sqrt (8 / 3) := by
    calc Real.sqrt (∑ m ∈ range M, segI (x m) (vi x τ m) (τ m) (vi x τ m) (τ m))
        ≤ Real.sqrt (T ^ 2 * (8 / 3)) := Real.sqrt_le_sqrt hVV_sum
      _ = Real.sqrt (T ^ 2) * Real.sqrt (8 / 3) := Real.sqrt_mul (sq_nonneg T) _
      _ = T * Real.sqrt (8 / 3) := by rw [Real.sqrt_sq hT]
  have hfVV : ∀ i ∈ range M, 0 ≤ segI (x i) (vi x τ i) (τ i) (vi x τ i) (τ i) :=
    fun i hi => segI_self_nonneg _ _ _ (hx i (mem_range.mp hi)).le
  have hfRR : ∀ i ∈ range M, 0 ≤ segI (x i) (rh x i) 1 (rh x i) 1 :=
    fun i hi => segI_self_nonneg _ _ _ (hx i (mem_range.mp hi)).le
  have hfP : ∀ i ∈ range M, 0 ≤ segP x i :=
    fun i hi => mom_segP_nonneg x i (hx i (mem_range.mp hi)).le
  have hfR : ∀ i ∈ range M, 0 ≤ segR x τ i :=
    fun i hi => mom_segR_nonneg x τ i (hx i (mem_range.mp hi)).le
  have hcsA : ∑ m ∈ range M, Real.sqrt (segI (x m) (vi x τ m) (τ m) (vi x τ m) (τ m)) *
      Real.sqrt (segP x m) ≤
      T * Real.sqrt (8 / 3) * Real.sqrt (∑ m ∈ range M, segP x m) := by
    have h := mom_cs (range M) (fun m => segI (x m) (vi x τ m) (τ m) (vi x τ m) (τ m))
      (segP x) hfVV hfP
    exact le_trans h (mul_le_mul_of_nonneg_right hVV_sqrt (Real.sqrt_nonneg _))
  have hcsB : ∑ m ∈ range M, Real.sqrt (segI (x m) (rh x m) 1 (rh x m) 1) *
      Real.sqrt (segP x m) ≤
      Real.sqrt (8 / 3) * Real.sqrt (∑ m ∈ range M, segP x m) := by
    have h := mom_cs (range M) (fun m => segI (x m) (rh x m) 1 (rh x m) 1) (segP x) hfRR hfP
    rw [hρsum] at h
    exact h
  have hcsC : ∑ m ∈ range M, Real.sqrt (segI (x m) (vi x τ m) (τ m) (vi x τ m) (τ m)) *
      Real.sqrt (segR x τ m) ≤
      T * Real.sqrt (8 / 3) * Real.sqrt (∑ m ∈ range M, segR x τ m) := by
    have h := mom_cs (range M) (fun m => segI (x m) (vi x τ m) (τ m) (vi x τ m) (τ m))
      (segR x τ) hfVV hfR
    exact le_trans h (mul_le_mul_of_nonneg_right hVV_sqrt (Real.sqrt_nonneg _))
  have hterm : ∀ m ∈ range M,
      |segI (x m) (vi x τ m) (τ m) (dr x m) (sg m) +
        τ m * segI (x m) (rh x m) 1 (dr x m) (sg m) -
        τ m * segI (x m) (vi x τ m) (τ m) (di x τ m) (sg m * τ m)| ≤
      Real.sqrt (segI (x m) (vi x τ m) (τ m) (vi x τ m) (τ m)) * Real.sqrt (segP x m) +
        T * (Real.sqrt (segI (x m) (rh x m) 1 (rh x m) 1) * Real.sqrt (segP x m)) +
        T * (Real.sqrt (segI (x m) (vi x τ m) (τ m) (vi x τ m) (τ m)) *
          Real.sqrt (segR x τ m)) := by
    intro m hm
    have hm' : m < M := mem_range.mp hm
    have hxm : 0 ≤ x m := (hx m hm').le
    have hA := abs_segI_le (x m) (vi x τ m) (τ m) (dr x m) (sg m) hxm
    have hB := abs_segI_le (x m) (rh x m) 1 (dr x m) (sg m) hxm
    have hC := abs_segI_le (x m) (vi x τ m) (τ m) (di x τ m) (sg m * τ m) hxm
    rw [← segP_eq_segI x m] at hA hB
    rw [← segR_eq_segI x τ m] at hC
    have hB' : |τ m * segI (x m) (rh x m) 1 (dr x m) (sg m)| ≤
        T * (Real.sqrt (segI (x m) (rh x m) 1 (rh x m) 1) * Real.sqrt (segP x m)) := by
      rw [abs_mul]
      exact mul_le_mul (hτ m hm') hB (abs_nonneg _) hT
    have hC' : |τ m * segI (x m) (vi x τ m) (τ m) (di x τ m) (sg m * τ m)| ≤
        T * (Real.sqrt (segI (x m) (vi x τ m) (τ m) (vi x τ m) (τ m)) *
          Real.sqrt (segR x τ m)) := by
      rw [abs_mul]
      exact mul_le_mul (hτ m hm') hC (abs_nonneg _) hT
    exact le_trans (mom_abs3 _ _ _) (add_le_add (add_le_add hA hB') hC')
  calc |∑ m ∈ range M, (segI (x m) (vi x τ m) (τ m) (dr x m) (sg m) +
        τ m * segI (x m) (rh x m) 1 (dr x m) (sg m) -
        τ m * segI (x m) (vi x τ m) (τ m) (di x τ m) (sg m * τ m))|
      ≤ ∑ m ∈ range M, |segI (x m) (vi x τ m) (τ m) (dr x m) (sg m) +
        τ m * segI (x m) (rh x m) 1 (dr x m) (sg m) -
        τ m * segI (x m) (vi x τ m) (τ m) (di x τ m) (sg m * τ m)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ range M, (Real.sqrt (segI (x m) (vi x τ m) (τ m) (vi x τ m) (τ m)) *
          Real.sqrt (segP x m) +
        T * (Real.sqrt (segI (x m) (rh x m) 1 (rh x m) 1) * Real.sqrt (segP x m)) +
        T * (Real.sqrt (segI (x m) (vi x τ m) (τ m) (vi x τ m) (τ m)) *
          Real.sqrt (segR x τ m))) :=
        Finset.sum_le_sum hterm
    _ = (∑ m ∈ range M, Real.sqrt (segI (x m) (vi x τ m) (τ m) (vi x τ m) (τ m)) *
          Real.sqrt (segP x m)) +
        T * (∑ m ∈ range M, Real.sqrt (segI (x m) (rh x m) 1 (rh x m) 1) *
          Real.sqrt (segP x m)) +
        T * (∑ m ∈ range M, Real.sqrt (segI (x m) (vi x τ m) (τ m) (vi x τ m) (τ m)) *
          Real.sqrt (segR x τ m)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ T * Real.sqrt (8 / 3) * Real.sqrt (∑ m ∈ range M, segP x m) +
        T * (Real.sqrt (8 / 3) * Real.sqrt (∑ m ∈ range M, segP x m)) +
        T * (T * Real.sqrt (8 / 3) * Real.sqrt (∑ m ∈ range M, segR x τ m)) :=
        add_le_add (add_le_add hcsA (mul_le_mul_of_nonneg_left hcsB hT))
          (mul_le_mul_of_nonneg_left hcsC hT)
    _ = Real.sqrt (8 / 3) * T * (2 * Real.sqrt (∑ m ∈ range M, segP x m) +
        T * Real.sqrt (∑ m ∈ range M, segR x τ m)) := by
        ring

end PositiveSplitting.Stages
