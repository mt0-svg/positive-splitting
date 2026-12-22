/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.M1.DDefs

@[expose] public section

/-!
# Lemma 6.6, part (a) of the proof: the constraints of the zigzag

`Fc_zsf`: the closed-form constraints of the zigzag of the slopes `σ` are those of the piecewise
affine function with the same slopes. Grouping the alternating sum by cells (four switches per
cell, signs `+, -, +, -`), `cell_psi0` to `cell_psi2` turn each cell into
`(1 - τ_k)(cpsi p (k/N) - cpsi p ((k+1)/N))`, and `cpsi p 0 = Σ_k (cpsi p (k/N) - cpsi p ((k+1)/N))`
(telescoping, `cpsi p 1 = 0`); `1 - 2 (1 - τ) = σ`.
-/

namespace PositiveSplitting.M1

theorem dzb_aux_range4 (g : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (4 * N), g i =
      ∑ k ∈ Finset.range N, (g (4 * k) + g (4 * k + 1) + g (4 * k + 2) + g (4 * k + 3)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ _ n, ← ih, show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega,
      Finset.sum_range_succ _ (4 * n + 1 + 1 + 1), Finset.sum_range_succ _ (4 * n + 1 + 1),
      Finset.sum_range_succ _ (4 * n + 1), Finset.sum_range_succ _ (4 * n),
      show 4 * n + 1 + 1 + 1 = 4 * n + 3 by omega, show 4 * n + 1 + 1 = 4 * n + 2 by omega]
    ring

theorem dzb_aux_sign4 (k : ℕ) :
    (-1 : ℝ) ^ (4 * k) = 1 ∧ (-1 : ℝ) ^ (4 * k + 1) = -1 ∧
      (-1 : ℝ) ^ (4 * k + 2) = 1 ∧ (-1 : ℝ) ^ (4 * k + 3) = -1 := by
  have e0 : (-1 : ℝ) ^ (4 * k) = 1 := by
    rw [pow_mul]
    norm_num
  refine ⟨e0, ?_, ?_, ?_⟩ <;> rw [pow_add, e0] <;> norm_num

theorem dzb_aux_group (N : ℕ) (f : ℕ → ℝ) :
    ∑ i : Fin (4 * N), (-1 : ℝ) ^ (i : ℕ) * f i =
      ∑ k ∈ Finset.range N, (f (4 * k) - f (4 * k + 1) + f (4 * k + 2) - f (4 * k + 3)) := by
  have hA := Fin.sum_univ_eq_sum_range (fun i => (-1 : ℝ) ^ i * f i) (4 * N)
  refine hA.trans ((dzb_aux_range4 (fun i => (-1 : ℝ) ^ i * f i) N).trans ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  obtain ⟨e0, e1, e2, e3⟩ := dzb_aux_sign4 k
  simp only [e0, e1, e2, e3]
  ring

theorem dzb_aux_tele_gen (c : ℝ → ℝ) (N n : ℕ) :
    ∑ k ∈ Finset.range n, (c ((k : ℝ) / N) - c (((k : ℝ) + 1) / N)) = c 0 - c ((n : ℝ) / N) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem dzb_aux_cpsi_0 (x : ℝ) : cpsi 0 x = 1 - x := rfl

theorem dzb_aux_cpsi_1 (x : ℝ) : cpsi 1 x = (1 - x) ^ 2 / 2 := rfl

theorem dzb_aux_cpsi_2 (x : ℝ) : cpsi 2 x = (1 - x ^ 3) / 3 - x * (1 - x ^ 2) / 2 := rfl

theorem dzb_aux_cpsi_one0 : cpsi 0 1 = 0 := by
  simp [dzb_aux_cpsi_0]

theorem dzb_aux_cpsi_one1 : cpsi 1 1 = 0 := by
  simp [dzb_aux_cpsi_1]

theorem dzb_aux_cpsi_one2 : cpsi 2 1 = 0 := by
  norm_num [dzb_aux_cpsi_2]

theorem dzb_aux_cpsi_one (p : Fin 3) : cpsi p 1 = 0 := by
  fin_cases p
  · exact dzb_aux_cpsi_one0
  · exact dzb_aux_cpsi_one1
  · exact dzb_aux_cpsi_one2

theorem dzb_aux_Fc0 {m : ℕ} (s : Fin m → ℝ) :
    Fc 0 s = cpsi 0 0 - 2 * ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * cpsi 0 (s i) := by
  have hF : Fc 0 s = F0 s := rfl
  rw [hF]
  simp only [F0, dzb_aux_cpsi_0]
  ring

theorem dzb_aux_Fc1 {m : ℕ} (s : Fin m → ℝ) :
    Fc 1 s = cpsi 1 0 - 2 * ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * cpsi 1 (s i) := by
  have hF : Fc 1 s = F1 s := rfl
  have hS : ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * cpsi 1 (s i) =
      (1 / 2) * ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * (1 - s i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [dzb_aux_cpsi_1]
    ring
  rw [hF, hS]
  simp only [F1, dzb_aux_cpsi_1]
  ring

theorem dzb_aux_Fc2 {m : ℕ} (s : Fin m → ℝ) :
    Fc 2 s = cpsi 2 0 - 2 * ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * cpsi 2 (s i) := by
  have hF : Fc 2 s = F2 s := rfl
  rw [hF]
  simp only [F2, dzb_aux_cpsi_2]
  ring

theorem dzb_aux_Fc {m : ℕ} (p : Fin 3) (s : Fin m → ℝ) :
    Fc p s = cpsi p 0 - 2 * ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * cpsi p (s i) := by
  fin_cases p
  · exact dzb_aux_Fc0 s
  · exact dzb_aux_Fc1 s
  · exact dzb_aux_Fc2 s

theorem dzb_aux_cell0 (x0 h τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    cpsi 0 (x0 + h * za τ) - cpsi 0 (x0 + h * zb τ) + cpsi 0 (x0 + h * zc τ) - cpsi 0 (x0 + h) =
      (1 - τ) * (cpsi 0 x0 - cpsi 0 (x0 + h)) := by
  simp only [dzb_aux_cpsi_0]
  linear_combination cell_psi0 x0 h (za τ) (zb τ) (zc τ) τ (zig_pow1 τ h0 h1)

theorem dzb_aux_cell1 (x0 h τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    cpsi 1 (x0 + h * za τ) - cpsi 1 (x0 + h * zb τ) + cpsi 1 (x0 + h * zc τ) - cpsi 1 (x0 + h) =
      (1 - τ) * (cpsi 1 x0 - cpsi 1 (x0 + h)) := by
  simp only [dzb_aux_cpsi_1]
  linear_combination (1 / 2 : ℝ) * cell_psi1 x0 h (za τ) (zb τ) (zc τ) τ
    (zig_pow1 τ h0 h1) (zig_pow2 τ h0 h1)

theorem dzb_aux_cell2 (x0 h τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    cpsi 2 (x0 + h * za τ) - cpsi 2 (x0 + h * zb τ) + cpsi 2 (x0 + h * zc τ) - cpsi 2 (x0 + h) =
      (1 - τ) * (cpsi 2 x0 - cpsi 2 (x0 + h)) := by
  simp only [dzb_aux_cpsi_2]
  linear_combination cell_psi2 x0 h (za τ) (zb τ) (zc τ) τ (zig_pow1 τ h0 h1)
    (zig_pow2 τ h0 h1) (zig_pow3 τ h0 h1)

theorem dzb_aux_cell (p : Fin 3) (x0 h τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    cpsi p (x0 + h * za τ) - cpsi p (x0 + h * zb τ) + cpsi p (x0 + h * zc τ) - cpsi p (x0 + h) =
      (1 - τ) * (cpsi p x0 - cpsi p (x0 + h)) := by
  fin_cases p
  · exact dzb_aux_cell0 x0 h τ h0 h1
  · exact dzb_aux_cell1 x0 h τ h0 h1
  · exact dzb_aux_cell2 x0 h τ h0 h1

theorem dzb_aux_zw0 (τ : ℝ) : zw 0 τ = za τ := by
  simp [zw]

theorem dzb_aux_zw1 (τ : ℝ) : zw 1 τ = zb τ := by
  simp [zw]

theorem dzb_aux_zw2 (τ : ℝ) : zw 2 τ = zc τ := by
  simp [zw]

theorem dzb_aux_zw3 (τ : ℝ) : zw 3 τ = 1 := by
  simp [zw]

theorem dzb_aux_zs_gen (N k i r : ℕ) (σ : ℕ → ℝ) (hi : i / 4 = k) (hr : i % 4 = r) :
    zs N σ i = (k : ℝ) / N + zw r ((1 + σ k) / 2) / N := by
  unfold zs
  rw [hi, hr]

theorem dzb_aux_cellzs (p : Fin 3) (N k : ℕ) (σ : ℕ → ℝ) (hσ : |σ k| ≤ 1) :
    cpsi p (zs N σ (4 * k)) - cpsi p (zs N σ (4 * k + 1)) + cpsi p (zs N σ (4 * k + 2)) -
        cpsi p (zs N σ (4 * k + 3)) =
      (1 - (1 + σ k) / 2) * (cpsi p ((k : ℝ) / N) - cpsi p (((k : ℝ) + 1) / N)) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hσ
  have h0 : 0 ≤ (1 + σ k) / 2 := by linarith
  have h1 : (1 + σ k) / 2 ≤ 1 := by linarith
  have e0 : zs N σ (4 * k) = (k : ℝ) / N + (1 / N) * za ((1 + σ k) / 2) := by
    rw [dzb_aux_zs_gen N k (4 * k) 0 σ (by omega) (by omega), dzb_aux_zw0]
    ring
  have e1 : zs N σ (4 * k + 1) = (k : ℝ) / N + (1 / N) * zb ((1 + σ k) / 2) := by
    rw [dzb_aux_zs_gen N k (4 * k + 1) 1 σ (by omega) (by omega), dzb_aux_zw1]
    ring
  have e2 : zs N σ (4 * k + 2) = (k : ℝ) / N + (1 / N) * zc ((1 + σ k) / 2) := by
    rw [dzb_aux_zs_gen N k (4 * k + 2) 2 σ (by omega) (by omega), dzb_aux_zw2]
    ring
  have e3 : zs N σ (4 * k + 3) = ((k : ℝ) + 1) / N := by
    rw [dzb_aux_zs_gen N k (4 * k + 3) 3 σ (by omega) (by omega), dzb_aux_zw3]
    ring
  have key := dzb_aux_cell p ((k : ℝ) / N) (1 / N) ((1 + σ k) / 2) h0 h1
  have ex : (k : ℝ) / N + 1 / N = ((k : ℝ) + 1) / N := by ring
  rw [ex] at key
  rw [e0, e1, e2, e3]
  linear_combination key

theorem Fc_zsf (N : ℕ) (hN : 0 < N) (σ : ℕ → ℝ) (hσ : ∀ k < N, |σ k| ≤ 1) (p : Fin 3) :
    Fc p (zsf N σ) = Dc p N σ := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htel : ∑ k ∈ Finset.range N, (cpsi p ((k : ℝ) / N) - cpsi p (((k : ℝ) + 1) / N)) =
      cpsi p 0 := by
    rw [dzb_aux_tele_gen (cpsi p) N N, div_self hNr, dzb_aux_cpsi_one, sub_zero]
  have hG : ∑ i : Fin (4 * N), (-1 : ℝ) ^ (i : ℕ) * cpsi p (zsf N σ i) =
      ∑ k ∈ Finset.range N, (cpsi p (zs N σ (4 * k)) - cpsi p (zs N σ (4 * k + 1)) +
        cpsi p (zs N σ (4 * k + 2)) - cpsi p (zs N σ (4 * k + 3))) :=
    dzb_aux_group N (fun i => cpsi p (zs N σ i))
  have hC : ∑ k ∈ Finset.range N, (cpsi p (zs N σ (4 * k)) - cpsi p (zs N σ (4 * k + 1)) +
        cpsi p (zs N σ (4 * k + 2)) - cpsi p (zs N σ (4 * k + 3))) =
      ∑ k ∈ Finset.range N, (1 - (1 + σ k) / 2) *
        (cpsi p ((k : ℝ) / N) - cpsi p (((k : ℝ) + 1) / N)) :=
    Finset.sum_congr rfl (fun k hk => dzb_aux_cellzs p N k σ (hσ k (Finset.mem_range.mp hk)))
  rw [dzb_aux_Fc, hG, hC]
  unfold Dc
  rw [← htel, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)

end PositiveSplitting.M1
