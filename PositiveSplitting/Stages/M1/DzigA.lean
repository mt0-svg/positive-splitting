/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.M1.DDefs

@[expose] public section

/-!
# Lemma 6.6, part (a) of the proof: the zigzag switches are monotone in `[0, 1]`, and the zigzag
profile takes at the grid points the values of the piecewise affine function

`zsf_monotone`, `zsf_mem`: the `4 N` switches `zs N σ i = (i/4)/N + zw (i % 4) τ / N` are
nondecreasing and in `[0, 1]` (`zig_order`). `prof_zsf_grid`: at `k/N` the profile is
`(σ 0 + ... + σ (k-1))/N`, since switches `4j, ..., 4j + 3` of cell `j < k` lie left of `k/N`,
the others right of it, and each cell adds `(-a + b - c + 1)/N = (1 - τ)/N` to the sum
(`zig_pow1`).
-/

namespace PositiveSplitting.M1

theorem dza_aux_div_le (a b N : ℝ) (hN : 0 ≤ N) (h : a ≤ b) : a / N ≤ b / N :=
  div_le_div_of_nonneg_right h hN

theorem dza_aux_tau (N : ℕ) (σ : ℕ → ℝ) (hσ : ∀ k < N, |σ k| ≤ 1) (k : ℕ) (hk : k < N) :
    0 ≤ (1 + σ k) / 2 ∧ (1 + σ k) / 2 ≤ 1 := by
  have h := abs_le.1 (hσ k hk)
  constructor <;> linarith [h.1, h.2]

theorem dza_aux_zw0 (τ : ℝ) : zw 0 τ = za τ := by simp [zw]

theorem dza_aux_zw1 (τ : ℝ) : zw 1 τ = zb τ := by simp [zw]

theorem dza_aux_zw2 (τ : ℝ) : zw 2 τ = zc τ := by simp [zw]

theorem dza_aux_zw3 (τ : ℝ) : zw 3 τ = 1 := by simp [zw]

theorem dza_aux_zw_mem (r : ℕ) (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    0 ≤ zw r τ ∧ zw r τ ≤ 1 := by
  obtain ⟨a1, a2, a3, a4⟩ := zig_order τ h0 h1
  unfold zw
  split_ifs <;> constructor <;> linarith

theorem dza_aux_zw_le (r : ℕ) (hr : r < 3) (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    zw r τ ≤ zw (r + 1) τ := by
  obtain ⟨a1, a2, a3, a4⟩ := zig_order τ h0 h1
  interval_cases r <;> simp [zw] <;> linarith

theorem dza_aux_step (N : ℕ) (σ : ℕ → ℝ) (hσ : ∀ k < N, |σ k| ≤ 1) (i : ℕ)
    (hi : i + 1 < 4 * N) : zs N σ i ≤ zs N σ (i + 1) := by
  have hNr : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rcases (by omega : i % 4 < 3 ∨ i % 4 = 3) with h | h
  · have e1 : (i + 1) / 4 = i / 4 := by omega
    have e2 : (i + 1) % 4 = i % 4 + 1 := by omega
    obtain ⟨t0, t1⟩ := dza_aux_tau N σ hσ (i / 4) (by omega)
    have hw := dza_aux_zw_le (i % 4) h ((1 + σ (i / 4)) / 2) t0 t1
    have hd := dza_aux_div_le _ _ _ hNr hw
    unfold zs
    rw [e1, e2]
    linarith
  · have e1 : (i + 1) / 4 = i / 4 + 1 := by omega
    have e2 : (i + 1) % 4 = 0 := by omega
    obtain ⟨t0, t1⟩ := dza_aux_tau N σ hσ (i / 4 + 1) (by omega)
    have hza := (zig_order _ t0 t1).1
    have hc : ((i / 4 + 1 : ℕ) : ℝ) = ((i / 4 : ℕ) : ℝ) + 1 := Nat.cast_succ _
    have hd := div_nonneg hza hNr
    unfold zs
    rw [e1, e2, h, dza_aux_zw3, dza_aux_zw0, hc, add_div (((i / 4 : ℕ) : ℝ)) 1 (N : ℝ)]
    linarith

theorem dza_aux_nat_mono (N : ℕ) (σ : ℕ → ℝ) (hσ : ∀ k < N, |σ k| ≤ 1) (i : ℕ) :
    ∀ d : ℕ, i + d < 4 * N → zs N σ i ≤ zs N σ (i + d) := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have h1 : i + d < 4 * N := by omega
    have h2 := ih h1
    have h3 := dza_aux_step N σ hσ (i + d) (by omega)
    have e : i + (d + 1) = i + d + 1 := by omega
    rw [e]
    linarith

theorem dza_aux_zs_mem (N : ℕ) (hN : 0 < N) (σ : ℕ → ℝ) (hσ : ∀ k < N, |σ k| ≤ 1) (i : ℕ)
    (hi : i < 4 * N) : zs N σ i ∈ Set.Icc (0 : ℝ) 1 := by
  have hq : i / 4 < N := by omega
  obtain ⟨t0, t1⟩ := dza_aux_tau N σ hσ (i / 4) hq
  obtain ⟨w0, w1⟩ := dza_aux_zw_mem (i % 4) _ t0 t1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hqr : ((i / 4 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
    exact_mod_cast (show i / 4 + 1 ≤ N by omega)
  have hq0 : (0 : ℝ) ≤ ((i / 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold zs
  rw [Set.mem_Icc, ← add_div]
  constructor
  · exact div_nonneg (by linarith) hNr.le
  · rw [div_le_one₀ hNr]
    linarith

theorem dza_aux_zs_hi (N k : ℕ) (σ : ℕ → ℝ) (hσ : ∀ k < N, |σ k| ≤ 1) (hk : k ≤ N) (i : ℕ)
    (hi : i < 4 * k) : zs N σ i ≤ (k : ℝ) / N := by
  have hq : i / 4 < N := by omega
  obtain ⟨t0, t1⟩ := dza_aux_tau N σ hσ (i / 4) hq
  obtain ⟨w0, w1⟩ := dza_aux_zw_mem (i % 4) _ t0 t1
  have hqr : ((i / 4 : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
    exact_mod_cast (show i / 4 + 1 ≤ k by omega)
  unfold zs
  rw [← add_div]
  exact dza_aux_div_le _ _ _ (Nat.cast_nonneg N) (by linarith)

theorem dza_aux_zs_lo (N k : ℕ) (σ : ℕ → ℝ) (hσ : ∀ k < N, |σ k| ≤ 1) (i : ℕ)
    (hi : i < 4 * N) (hik : 4 * k ≤ i) : (k : ℝ) / N ≤ zs N σ i := by
  have hq : i / 4 < N := by omega
  obtain ⟨t0, t1⟩ := dza_aux_tau N σ hσ (i / 4) hq
  obtain ⟨w0, w1⟩ := dza_aux_zw_mem (i % 4) _ t0 t1
  have hqr : (k : ℝ) ≤ ((i / 4 : ℕ) : ℝ) := by
    exact_mod_cast (show k ≤ i / 4 by omega)
  unfold zs
  rw [← add_div]
  exact dza_aux_div_le _ _ _ (Nat.cast_nonneg N) (by linarith)

theorem dza_aux_sign0 (j : ℕ) : (-1 : ℝ) ^ (4 * j) = 1 := by
  rw [pow_mul]
  norm_num

theorem dza_aux_sign1 (j : ℕ) : (-1 : ℝ) ^ (4 * j + 1) = -1 := by
  rw [pow_add, pow_mul]
  norm_num

theorem dza_aux_sign2 (j : ℕ) : (-1 : ℝ) ^ (4 * j + 2) = 1 := by
  rw [pow_add, pow_mul]
  norm_num

theorem dza_aux_sign3 (j : ℕ) : (-1 : ℝ) ^ (4 * j + 3) = -1 := by
  rw [pow_add, pow_mul]
  norm_num

theorem dza_aux_zs0 (N : ℕ) (σ : ℕ → ℝ) (j : ℕ) :
    zs N σ (4 * j) = (j : ℝ) / N + za ((1 + σ j) / 2) / N := by
  have e1 : 4 * j / 4 = j := by omega
  have e2 : 4 * j % 4 = 0 := by omega
  unfold zs
  rw [e1, e2, dza_aux_zw0]

theorem dza_aux_zs1 (N : ℕ) (σ : ℕ → ℝ) (j : ℕ) :
    zs N σ (4 * j + 1) = (j : ℝ) / N + zb ((1 + σ j) / 2) / N := by
  have e1 : (4 * j + 1) / 4 = j := by omega
  have e2 : (4 * j + 1) % 4 = 1 := by omega
  unfold zs
  rw [e1, e2, dza_aux_zw1]

theorem dza_aux_zs2 (N : ℕ) (σ : ℕ → ℝ) (j : ℕ) :
    zs N σ (4 * j + 2) = (j : ℝ) / N + zc ((1 + σ j) / 2) / N := by
  have e1 : (4 * j + 2) / 4 = j := by omega
  have e2 : (4 * j + 2) % 4 = 2 := by omega
  unfold zs
  rw [e1, e2, dza_aux_zw2]

theorem dza_aux_zs3 (N : ℕ) (σ : ℕ → ℝ) (j : ℕ) :
    zs N σ (4 * j + 3) = (j : ℝ) / N + 1 / N := by
  have e1 : (4 * j + 3) / 4 = j := by omega
  have e2 : (4 * j + 3) % 4 = 3 := by omega
  unfold zs
  rw [e1, e2, dza_aux_zw3]

theorem dza_aux_cell (N : ℕ) (σ : ℕ → ℝ) (hσ : ∀ k < N, |σ k| ≤ 1) (j : ℕ) (hj : j < N)
    (x : ℝ) :
    ∑ i ∈ Finset.range (4 * j + 4), (-1 : ℝ) ^ i * (x - zs N σ i) =
      ∑ i ∈ Finset.range (4 * j), (-1 : ℝ) ^ i * (x - zs N σ i) + (1 - (1 + σ j) / 2) / N := by
  obtain ⟨t0, t1⟩ := dza_aux_tau N σ hσ j hj
  have hz := zig_pow1 ((1 + σ j) / 2) t0 t1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ]
  rw [dza_aux_sign0, dza_aux_sign1, dza_aux_sign2, dza_aux_sign3]
  rw [dza_aux_zs0, dza_aux_zs1, dza_aux_zs2, dza_aux_zs3]
  linear_combination (-1 / (N : ℝ)) * hz

theorem dza_aux_grid_sum (N : ℕ) (σ : ℕ → ℝ) (hσ : ∀ k < N, |σ k| ≤ 1) (x : ℝ) (c : ℕ) :
    c ≤ N → ∑ i ∈ Finset.range (4 * c), (-1 : ℝ) ^ i * (x - zs N σ i) =
      ∑ j ∈ Finset.range c, (1 - (1 + σ j) / 2) / N := by
  induction c with
  | zero => intro _; simp
  | succ c ih =>
    intro hc
    rw [show 4 * (c + 1) = 4 * c + 4 by ring, dza_aux_cell N σ hσ c (by omega) x,
      ih (by omega), Finset.sum_range_succ]

theorem zsf_monotone (N : ℕ) (σ : ℕ → ℝ) (hσ : ∀ k < N, |σ k| ≤ 1) : Monotone (zsf N σ) := by
  intro a b hab
  have hab' : (a : ℕ) ≤ (b : ℕ) := hab
  have hb : (b : ℕ) < 4 * N := b.isLt
  have h := dza_aux_nat_mono N σ hσ (a : ℕ) ((b : ℕ) - (a : ℕ)) (by omega)
  have e : (a : ℕ) + ((b : ℕ) - (a : ℕ)) = (b : ℕ) := by omega
  rw [e] at h
  exact h

theorem zsf_mem (N : ℕ) (hN : 0 < N) (σ : ℕ → ℝ) (hσ : ∀ k < N, |σ k| ≤ 1) (i : Fin (4 * N)) :
    zsf N σ i ∈ Set.Icc (0 : ℝ) 1 := by
  exact dza_aux_zs_mem N hN σ hσ i i.isLt

theorem prof_zsf_grid (N : ℕ) (hN : 0 < N) (σ : ℕ → ℝ) (hσ : ∀ k < N, |σ k| ≤ 1) (k : ℕ)
    (hk : k ≤ N) : prof (zsf N σ) ((k : ℝ) / N) = (∑ j ∈ Finset.range k, σ j) / N := by
  have hS1 : ∑ i : Fin (4 * N), (-1 : ℝ) ^ (i : ℕ) * max ((k : ℝ) / N - zsf N σ i) 0 =
      ∑ i ∈ Finset.range (4 * N), (-1 : ℝ) ^ i * max ((k : ℝ) / N - zs N σ i) 0 :=
    Fin.sum_univ_eq_sum_range (fun i => (-1 : ℝ) ^ i * max ((k : ℝ) / N - zs N σ i) 0) (4 * N)
  have hB : ∑ i ∈ Finset.Ico (4 * k) (4 * N), (-1 : ℝ) ^ i * max ((k : ℝ) / N - zs N σ i) 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_Ico] at hi
    have h1 := dza_aux_zs_lo N k σ hσ i hi.2 hi.1
    rw [max_eq_right (show (k : ℝ) / N - zs N σ i ≤ 0 by linarith), mul_zero]
  have hA : ∑ i ∈ Finset.range (4 * k), (-1 : ℝ) ^ i * max ((k : ℝ) / N - zs N σ i) 0 =
      ∑ i ∈ Finset.range (4 * k), (-1 : ℝ) ^ i * ((k : ℝ) / N - zs N σ i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 := dza_aux_zs_hi N k σ hσ hk i hi
    rw [max_eq_left (show 0 ≤ (k : ℝ) / N - zs N σ i by linarith)]
  have hS2 : ∑ i ∈ Finset.range (4 * N), (-1 : ℝ) ^ i * max ((k : ℝ) / N - zs N σ i) 0 =
      ∑ i ∈ Finset.range (4 * k), (-1 : ℝ) ^ i * ((k : ℝ) / N - zs N σ i) := by
    rw [← Finset.sum_range_add_sum_Ico _ (show 4 * k ≤ 4 * N by omega), hB, add_zero, hA]
  have hk2 : (k : ℝ) / N = ∑ j ∈ Finset.range k, (1 : ℝ) / N := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
  unfold prof
  rw [hS1, hS2, dza_aux_grid_sum N σ hσ ((k : ℝ) / N) k hk, hk2, Finset.sum_div,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

end PositiveSplitting.M1
