/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.M1.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

/-!
# Lemma 6.6, part (b) of the proof: fewer switches, and the Lipschitz bound

A profile whose switches `i` and `i + 1` coincide is the profile without them (`prof_remove2`);
a first switch at `0` changes the sign of the rest on `[0, ∞)` (`prof_tail`); a last switch at `1`
is invisible on `(-∞, 1]` (`prof_init`). The same for the closed-form constraints (`Fc_remove2`,
`Fc_tail`, `Fc_init`), through the alternating sums `altsum_remove2`, `altsum_tail`,
`altsum_init`. For increasing switches the profile is 1-Lipschitz (`lipschitz_prof`): between
`t' ≤ t`, `max (t - s_i) 0 - max (t' - s_i) 0` is a nonincreasing sequence in `[0, t - t']`, whose
alternating sum lies in `[0, t - t']`.
-/

namespace PositiveSplitting.M1

/-- The switches without `i` and `i + 1`. -/
def remove2 {n : ℕ} (s : Fin (n + 2) → ℝ) (i : ℕ) : Fin n → ℝ :=
  fun j => if (j : ℕ) < i then s ⟨j, by omega⟩ else s ⟨j + 2, by omega⟩

/-- Helper: the alternating sum over `range (n + 2)` with a cancelling pair at `i, i + 1`
equals the one with the pair removed. -/
theorem red_aux_range (n : ℕ) : ∀ (i : ℕ) (a : ℕ → ℝ), i ≤ n → a i + a (i + 1) = 0 →
    ∑ k ∈ Finset.range (n + 2), a k =
      ∑ j ∈ Finset.range n, (if j < i then a j else a (j + 2)) := by
  induction n with
  | zero =>
    intro i a hi hc
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [Finset.sum_range_succ, Finset.sum_range_zero] using hc
  | succ n ih =>
    intro i a hi hc
    rcases Nat.lt_or_ge n i with h | h
    · have hi1 : i = n + 1 := by omega
      subst hi1
      have hR : ∑ j ∈ Finset.range (n + 1), (if j < n + 1 then a j else a (j + 2))
          = ∑ j ∈ Finset.range (n + 1), a j :=
        Finset.sum_congr rfl (fun j hj => if_pos (Finset.mem_range.mp hj))
      rw [hR]
      show ∑ k ∈ Finset.range (n + 1 + 1 + 1), a k = ∑ j ∈ Finset.range (n + 1), a j
      rw [Finset.sum_range_succ a (n + 1 + 1), Finset.sum_range_succ a (n + 1)]
      linarith
    · have ih' := ih i a h hc
      have e : n + 1 + 2 = (n + 2) + 1 := by omega
      rw [e, Finset.sum_range_succ a (n + 2), ih',
        Finset.sum_range_succ (fun j => if j < i then a j else a (j + 2)) n]
      have hni : ¬ n < i := by omega
      simp [hni]

/-- Helper: `max a 0 - max b 0` lies in `[0, a - b]` when `b ≤ a`. -/
theorem red_aux_clip (a b : ℝ) (hab : b ≤ a) :
    0 ≤ max a 0 - max b 0 ∧ max a 0 - max b 0 ≤ a - b := by
  simp only [max_def]
  constructor <;> split_ifs <;> linarith

/-- Helper: `z ↦ max (x - z) 0 - max (y - z) 0` is nonincreasing when `y ≤ x`. -/
theorem red_aux_clip_anti (x y z z' : ℝ) (hyx : y ≤ x) (hz : z ≤ z') :
    max (x - z') 0 - max (y - z') 0 ≤ max (x - z) 0 - max (y - z) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

/-- Helper: an alternating sum of a nonincreasing nonnegative sequence lies in `[0, c 0]`. -/
theorem red_aux_alt (m : ℕ) : ∀ (c : ℕ → ℝ), (∀ i, c (i + 1) ≤ c i) → (∀ i, 0 ≤ c i) →
    0 ≤ ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * c i ∧
      ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * c i ≤ c 0 := by
  induction m with
  | zero =>
    intro c _ hc
    refine ⟨by simp, ?_⟩
    simpa using hc 0
  | succ m ih =>
    intro c hmono hc
    have e : ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * c i
        = c 0 - ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * c (i + 1) := by
      rw [Finset.sum_range_succ', pow_zero, one_mul]
      have h2 : ∑ i ∈ Finset.range m, (-1 : ℝ) ^ (i + 1) * c (i + 1)
          = -∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * c (i + 1) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [h2]
      ring
    have ih' := ih (fun i => c (i + 1)) (fun i => hmono (i + 1)) (fun i => hc (i + 1))
    have h1 : 0 ≤ ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * c (i + 1) := ih'.1
    have h2 : ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * c (i + 1) ≤ c 1 := ih'.2
    have h3 : c 1 ≤ c 0 := hmono 0
    rw [e]
    constructor <;> linarith

theorem altsum_remove2 {n : ℕ} (f : ℝ → ℝ) (s : Fin (n + 2) → ℝ) (i : ℕ) (hi : i + 1 < n + 2)
    (heq : s ⟨i, by omega⟩ = s ⟨i + 1, hi⟩) :
    ∑ k : Fin (n + 2), (-1 : ℝ) ^ (k : ℕ) * f (s k) =
      ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * f (remove2 s i j) := by
  have hi' : i ≤ n := by omega
  have ha : ∀ m : ℕ, ∀ hm : m < n + 2,
      (if h : m < n + 2 then (-1 : ℝ) ^ m * f (s ⟨m, h⟩) else 0)
        = (-1 : ℝ) ^ m * f (s ⟨m, hm⟩) :=
    fun m hm => dif_pos hm
  have hb : ∀ j : ℕ, ∀ hj : j < n,
      (if h : j < n then (-1 : ℝ) ^ j * f (remove2 s i ⟨j, h⟩) else 0)
        = (-1 : ℝ) ^ j * f (remove2 s i ⟨j, hj⟩) :=
    fun j hj => dif_pos hj
  have hcancel : (if h : i < n + 2 then (-1 : ℝ) ^ i * f (s ⟨i, h⟩) else 0)
      + (if h : i + 1 < n + 2 then (-1 : ℝ) ^ (i + 1) * f (s ⟨i + 1, h⟩) else 0) = 0 := by
    rw [dif_pos (by omega : i < n + 2), dif_pos hi, pow_succ, heq]
    ring
  have key := red_aux_range n i
    (fun k => if h : k < n + 2 then (-1 : ℝ) ^ k * f (s ⟨k, h⟩) else 0) hi' hcancel
  have hL : ∑ k : Fin (n + 2), (-1 : ℝ) ^ (k : ℕ) * f (s k) =
      ∑ k ∈ Finset.range (n + 2), (if h : k < n + 2 then (-1 : ℝ) ^ k * f (s ⟨k, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k => if h : k < n + 2 then (-1 : ℝ) ^ k * f (s ⟨k, h⟩) else 0) (n + 2)]
    apply Finset.sum_congr rfl
    intro k _
    rw [dif_pos k.isLt]
  have hR : ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * f (remove2 s i j) =
      ∑ j ∈ Finset.range n, (if h : j < n then (-1 : ℝ) ^ j * f (remove2 s i ⟨j, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => if h : j < n then (-1 : ℝ) ^ j * f (remove2 s i ⟨j, h⟩) else 0) n]
    apply Finset.sum_congr rfl
    intro j _
    rw [dif_pos j.isLt]
  rw [hL, hR, key]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < n := Finset.mem_range.mp hj
  rw [hb j hjn]
  by_cases hji : j < i
  · have hr : remove2 s i ⟨j, hjn⟩ = s ⟨j, by omega⟩ := by simp [remove2, hji]
    rw [if_pos hji, ha j (by omega), hr]
  · have hr : remove2 s i ⟨j, hjn⟩ = s ⟨j + 2, by omega⟩ := by simp [remove2, hji]
    rw [if_neg hji, ha (j + 2) (by omega), hr]
    ring

theorem altsum_tail {n : ℕ} (f : ℝ → ℝ) (s : Fin (n + 1) → ℝ) :
    ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) * f (s k) =
      f (s 0) - ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * f (Fin.tail s j) := by
  rw [Fin.sum_univ_succ]
  have h : ∀ j : Fin n, (-1 : ℝ) ^ ((j.succ : Fin (n + 1)) : ℕ) * f (s j.succ)
      = -((-1 : ℝ) ^ (j : ℕ) * f (Fin.tail s j)) := by
    intro j
    simp only [Fin.tail, Fin.val_succ, pow_succ]
    ring
  simp only [h, Finset.sum_neg_distrib, Fin.val_zero, pow_zero, one_mul]
  ring

theorem altsum_init {n : ℕ} (f : ℝ → ℝ) (s : Fin (n + 1) → ℝ) :
    ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) * f (s k) =
      ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * f (Fin.init s j) + (-1 : ℝ) ^ n * f (s (Fin.last n)) := by
  rw [Fin.sum_univ_castSucc, Fin.val_last]
  congr 1

theorem prof_remove2 {n : ℕ} (s : Fin (n + 2) → ℝ) (i : ℕ) (hi : i + 1 < n + 2)
    (heq : s ⟨i, by omega⟩ = s ⟨i + 1, hi⟩) (t : ℝ) : prof s t = prof (remove2 s i) t := by
  have key : ∑ k : Fin (n + 2), (-1 : ℝ) ^ (k : ℕ) * max (t - s k) 0
      = ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * max (t - remove2 s i j) 0 :=
    altsum_remove2 (fun x => max (t - x) 0) s i hi heq
  unfold prof
  rw [key]

theorem Fc_remove2 {n : ℕ} (s : Fin (n + 2) → ℝ) (i : ℕ) (hi : i + 1 < n + 2)
    (heq : s ⟨i, by omega⟩ = s ⟨i + 1, hi⟩) (p : Fin 3) : Fc p s = Fc p (remove2 s i) := by
  have k0 : ∑ k : Fin (n + 2), (-1 : ℝ) ^ (k : ℕ) * (1 - s k)
      = ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * (1 - remove2 s i j) :=
    altsum_remove2 (fun x => 1 - x) s i hi heq
  have k1 : ∑ k : Fin (n + 2), (-1 : ℝ) ^ (k : ℕ) * (1 - s k) ^ 2
      = ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * (1 - remove2 s i j) ^ 2 :=
    altsum_remove2 (fun x => (1 - x) ^ 2) s i hi heq
  have k2 : ∑ k : Fin (n + 2), (-1 : ℝ) ^ (k : ℕ) * ((1 - s k ^ 3) / 3 - s k * (1 - s k ^ 2) / 2)
      = ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ)
          * ((1 - remove2 s i j ^ 3) / 3 - remove2 s i j * (1 - remove2 s i j ^ 2) / 2) :=
    altsum_remove2 (fun x => (1 - x ^ 3) / 3 - x * (1 - x ^ 2) / 2) s i hi heq
  fin_cases p
  · show F0 s = F0 (remove2 s i)
    unfold F0
    rw [k0]
  · show F1 s = F1 (remove2 s i)
    unfold F1
    rw [k1]
  · show F2 s = F2 (remove2 s i)
    unfold F2
    rw [k2]

theorem prof_tail {n : ℕ} (s : Fin (n + 1) → ℝ) (h0 : s 0 = 0) (t : ℝ) (ht : 0 ≤ t) :
    prof s t = -prof (Fin.tail s) t := by
  have key : ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) * max (t - s k) 0
      = max (t - s 0) 0 - ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * max (t - Fin.tail s j) 0 :=
    altsum_tail (fun x => max (t - x) 0) s
  have hz : max (t - s 0) 0 = t := by
    rw [h0, sub_zero]
    exact max_eq_left ht
  unfold prof
  rw [key, hz]
  ring

theorem Fc_tail {n : ℕ} (s : Fin (n + 1) → ℝ) (h0 : s 0 = 0) (p : Fin 3) :
    Fc p s = -Fc p (Fin.tail s) := by
  have k0 : ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) * (1 - s k)
      = (1 - s 0) - ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * (1 - Fin.tail s j) :=
    altsum_tail (fun x => 1 - x) s
  have k1 : ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) * (1 - s k) ^ 2
      = (1 - s 0) ^ 2 - ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * (1 - Fin.tail s j) ^ 2 :=
    altsum_tail (fun x => (1 - x) ^ 2) s
  have k2 : ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) * ((1 - s k ^ 3) / 3 - s k * (1 - s k ^ 2) / 2)
      = ((1 - s 0 ^ 3) / 3 - s 0 * (1 - s 0 ^ 2) / 2)
        - ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ)
          * ((1 - Fin.tail s j ^ 3) / 3 - Fin.tail s j * (1 - Fin.tail s j ^ 2) / 2) :=
    altsum_tail (fun x => (1 - x ^ 3) / 3 - x * (1 - x ^ 2) / 2) s
  rw [h0] at k0 k1 k2
  fin_cases p
  · show F0 s = -F0 (Fin.tail s)
    unfold F0
    rw [k0]
    ring
  · show F1 s = -F1 (Fin.tail s)
    unfold F1
    rw [k1]
    ring
  · show F2 s = -F2 (Fin.tail s)
    unfold F2
    rw [k2]
    ring

theorem prof_init {n : ℕ} (s : Fin (n + 1) → ℝ) (h1 : s (Fin.last n) = 1) (t : ℝ) (ht : t ≤ 1) :
    prof s t = prof (Fin.init s) t := by
  have key : ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) * max (t - s k) 0
      = ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * max (t - Fin.init s j) 0
        + (-1 : ℝ) ^ n * max (t - s (Fin.last n)) 0 :=
    altsum_init (fun x => max (t - x) 0) s
  have hz : max (t - s (Fin.last n)) 0 = 0 := by
    rw [h1]
    exact max_eq_right (by linarith)
  unfold prof
  rw [key, hz]
  ring

theorem Fc_init {n : ℕ} (s : Fin (n + 1) → ℝ) (h1 : s (Fin.last n) = 1) (p : Fin 3) :
    Fc p s = Fc p (Fin.init s) := by
  have k0 : ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) * (1 - s k)
      = ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * (1 - Fin.init s j)
        + (-1 : ℝ) ^ n * (1 - s (Fin.last n)) :=
    altsum_init (fun x => 1 - x) s
  have k1 : ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) * (1 - s k) ^ 2
      = ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * (1 - Fin.init s j) ^ 2
        + (-1 : ℝ) ^ n * (1 - s (Fin.last n)) ^ 2 :=
    altsum_init (fun x => (1 - x) ^ 2) s
  have k2 : ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) * ((1 - s k ^ 3) / 3 - s k * (1 - s k ^ 2) / 2)
      = ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ)
          * ((1 - Fin.init s j ^ 3) / 3 - Fin.init s j * (1 - Fin.init s j ^ 2) / 2)
        + (-1 : ℝ) ^ n
          * ((1 - s (Fin.last n) ^ 3) / 3 - s (Fin.last n) * (1 - s (Fin.last n) ^ 2) / 2) :=
    altsum_init (fun x => (1 - x ^ 3) / 3 - x * (1 - x ^ 2) / 2) s
  rw [h1] at k0 k1 k2
  fin_cases p
  · show F0 s = F0 (Fin.init s)
    unfold F0
    rw [k0]
    ring
  · show F1 s = F1 (Fin.init s)
    unfold F1
    rw [k1]
    ring
  · show F2 s = F2 (Fin.init s)
    unfold F2
    rw [k2]
    ring

theorem monotone_remove2 {n : ℕ} (s : Fin (n + 2) → ℝ) (hs : Monotone s) (i : ℕ) :
    Monotone (remove2 s i) := by
  intro j j' hjj'
  have hle : (j : ℕ) ≤ (j' : ℕ) := hjj'
  simp only [remove2]
  split_ifs <;> exact hs (Fin.mk_le_mk.mpr (by omega))

theorem mem_remove2 {n : ℕ} (s : Fin (n + 2) → ℝ) (i : ℕ) (A : Set ℝ) (hs : ∀ k, s k ∈ A)
    (j : Fin n) : remove2 s i j ∈ A := by
  simp only [remove2]
  split_ifs <;> exact hs _

/-- Helper: the profile difference of `x`, `y` with `y ≤ x` is bounded by `x - y`. -/
theorem red_aux_lip {n : ℕ} (s : Fin n → ℝ) (hs : Monotone s) (y x : ℝ) (hyx : y ≤ x) :
    |prof s x - prof s y| ≤ x - y := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ k, c k =
      if h : k < n then max (x - s ⟨k, h⟩) 0 - max (y - s ⟨k, h⟩) 0 else 0 :=
    ⟨fun k => if h : k < n then max (x - s ⟨k, h⟩) 0 - max (y - s ⟨k, h⟩) 0 else 0, fun k => rfl⟩
  have hnn : ∀ k, 0 ≤ c k := by
    intro k
    rw [hc k]
    split_ifs with h
    · exact (red_aux_clip (x - s ⟨k, h⟩) (y - s ⟨k, h⟩) (by linarith)).1
    · exact le_refl 0
  have hup : ∀ k, c k ≤ x - y := by
    intro k
    rw [hc k]
    split_ifs with h
    · have := (red_aux_clip (x - s ⟨k, h⟩) (y - s ⟨k, h⟩) (by linarith)).2
      linarith
    · linarith
  have hmono : ∀ k, c (k + 1) ≤ c k := by
    intro k
    by_cases h1 : k + 1 < n
    · rw [hc (k + 1), hc k, dif_pos h1, dif_pos (by omega : k < n)]
      have hle : s ⟨k, by omega⟩ ≤ s ⟨k + 1, h1⟩ := hs (Fin.mk_le_mk.mpr (Nat.le_succ k))
      exact red_aux_clip_anti x y _ _ hyx hle
    · rw [hc (k + 1), dif_neg h1]
      exact hnn k
  have hsumC : ∑ i : Fin n, (-1 : ℝ) ^ (i : ℕ) * (max (x - s i) 0 - max (y - s i) 0)
      = ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * c k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => (-1 : ℝ) ^ k * c k) n]
    apply Finset.sum_congr rfl
    intro i _
    simp [hc]
  have hA : ∑ i : Fin n, (-1 : ℝ) ^ (i : ℕ) * (max (x - s i) 0 - max (y - s i) 0)
      = ∑ i : Fin n, (-1 : ℝ) ^ (i : ℕ) * max (x - s i) 0
        - ∑ i : Fin n, (-1 : ℝ) ^ (i : ℕ) * max (y - s i) 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  obtain ⟨hC0, hC1⟩ := red_aux_alt n c hmono hnn
  have hS1 : ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * c k ≤ x - y := le_trans hC1 (hup 0)
  unfold prof
  rw [abs_le]
  constructor <;> linarith

theorem lipschitz_prof {n : ℕ} (s : Fin n → ℝ) (hs : Monotone s) : LipschitzWith 1 (prof s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  simp only [NNReal.coe_one, one_mul]
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact red_aux_lip s hs y x h
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm (prof s x) (prof s y)]
    exact red_aux_lip s hs x y h

end PositiveSplitting.M1
