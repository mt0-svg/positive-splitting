/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.M1.DDefs

@[expose] public section

/-!
# Lemma 6.6, part (a) of the proof: the constraints of the two hats

On `N = 4K` cells, `Dc p N σ = Σ_k σ_k (Ω_p((k+1)/N) - Ω_p(k/N))` with `Ω_p = cpsi p 0 - cpsi p`;
for slopes constant on the halves or quarters the sum telescopes on each block:
`Dc (sig1 K) = (0, 1/4, 1/8)` and `Dc (sig2 K) = (0, 0, -1/32)` (the integrals of the hats
`b1`, `b2` against `1`, `1 - t`, `(1 - t²)/2`).
-/

namespace PositiveSplitting.M1

/-- The values of `cpsi` at the three indices. -/
theorem dst_aux_cpsi0 (x : ℝ) : cpsi 0 x = 1 - x := rfl

theorem dst_aux_cpsi1 (x : ℝ) : cpsi 1 x = (1 - x) ^ 2 / 2 := rfl

theorem dst_aux_cpsi2 (x : ℝ) :
    cpsi 2 x = (1 - x ^ 3) / 3 - x * (1 - x ^ 2) / 2 := rfl

/-- Telescoping of the block `[a, b)` of the constraint sum. -/
theorem dst_aux_block (p : Fin 3) (N a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (cpsi p ((k : ℝ) / N) - cpsi p (((k : ℝ) + 1) / N))
      = cpsi p ((a : ℝ) / N) - cpsi p ((b : ℝ) / N) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    push_cast
    ring

/-- A block of the constraint sum where the slope is the constant `c`. -/
theorem dst_aux_const (p : Fin 3) (N a b : ℕ) (c : ℝ) (σ : ℕ → ℝ) (hab : a ≤ b)
    (hσ : ∀ k ∈ Finset.Ico a b, σ k = c) :
    ∑ k ∈ Finset.Ico a b, σ k * (cpsi p ((k : ℝ) / N) - cpsi p (((k : ℝ) + 1) / N))
      = c * (cpsi p ((a : ℝ) / N) - cpsi p ((b : ℝ) / N)) := by
  have h : ∀ k ∈ Finset.Ico a b,
      σ k * (cpsi p ((k : ℝ) / N) - cpsi p (((k : ℝ) + 1) / N))
        = c * (cpsi p ((k : ℝ) / N) - cpsi p (((k : ℝ) + 1) / N)) :=
    fun k hk => by rw [hσ k hk]
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, dst_aux_block p N a b hab]

theorem dst_aux_sig1_pos (K k : ℕ) (hk : k ∈ Finset.Ico 0 (2 * K)) : sig1 K k = 1 := by
  rw [Finset.mem_Ico] at hk
  have h : k < 2 * K := hk.2
  simp [sig1, h]

theorem dst_aux_sig1_neg (K k : ℕ) (hk : k ∈ Finset.Ico (2 * K) (4 * K)) :
    sig1 K k = -1 := by
  rw [Finset.mem_Ico] at hk
  have h : ¬ (k < 2 * K) := by omega
  simp [sig1, h]

theorem dst_aux_sig2_a (K k : ℕ) (hk : k ∈ Finset.Ico 0 K) : sig2 K k = 1 := by
  rw [Finset.mem_Ico] at hk
  have h : k < K := hk.2
  simp [sig2, h]

theorem dst_aux_sig2_b (K k : ℕ) (hk : k ∈ Finset.Ico K (3 * K)) : sig2 K k = -1 := by
  rw [Finset.mem_Ico] at hk
  have h1 : ¬ (k < K) := by omega
  have h2 : k < 3 * K := hk.2
  simp [sig2, h1, h2]

theorem dst_aux_sig2_c (K k : ℕ) (hk : k ∈ Finset.Ico (3 * K) (4 * K)) : sig2 K k = 1 := by
  rw [Finset.mem_Ico] at hk
  have h1 : ¬ (k < K) := by omega
  have h2 : ¬ (k < 3 * K) := by omega
  simp [sig2, h1, h2]

/-- The constraints of `b1` on `4K` cells, by telescoping on its two halves. -/
theorem dst_aux_sig1 (p : Fin 3) (K : ℕ) (hK : 0 < K) :
    Dc p (4 * K) (sig1 K) = (cpsi p 0 - cpsi p (1 / 2)) - (cpsi p (1 / 2) - cpsi p 1) := by
  have hpos : (0 : ℝ) < ((4 * K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA : ((2 * K : ℕ) : ℝ) / ((4 * K : ℕ) : ℝ) = 1 / 2 := by
    rw [div_eq_iff hpos.ne']
    push_cast
    ring
  have hB : ((4 * K : ℕ) : ℝ) / ((4 * K : ℕ) : ℝ) = 1 := div_self hpos.ne'
  have hC : ((0 : ℕ) : ℝ) / ((4 * K : ℕ) : ℝ) = 0 := by simp
  unfold Dc
  rw [Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (2 * K)) (by omega : 2 * K ≤ 4 * K)]
  rw [dst_aux_const p (4 * K) 0 (2 * K) 1 (sig1 K) (Nat.zero_le _)
      (fun k hk => dst_aux_sig1_pos K k hk),
    dst_aux_const p (4 * K) (2 * K) (4 * K) (-1) (sig1 K) (by omega)
      (fun k hk => dst_aux_sig1_neg K k hk)]
  rw [hA, hB, hC]
  ring

/-- The constraints of `b2` on `4K` cells, by telescoping on its four quarters. -/
theorem dst_aux_sig2 (p : Fin 3) (K : ℕ) (hK : 0 < K) :
    Dc p (4 * K) (sig2 K)
      = (cpsi p 0 - cpsi p (1 / 4)) - (cpsi p (1 / 4) - cpsi p (3 / 4))
        + (cpsi p (3 / 4) - cpsi p 1) := by
  have hpos : (0 : ℝ) < ((4 * K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA : ((K : ℕ) : ℝ) / ((4 * K : ℕ) : ℝ) = 1 / 4 := by
    rw [div_eq_iff hpos.ne']
    push_cast
    ring
  have hB : ((3 * K : ℕ) : ℝ) / ((4 * K : ℕ) : ℝ) = 3 / 4 := by
    rw [div_eq_iff hpos.ne']
    push_cast
    ring
  have hC : ((4 * K : ℕ) : ℝ) / ((4 * K : ℕ) : ℝ) = 1 := div_self hpos.ne'
  have hD : ((0 : ℕ) : ℝ) / ((4 * K : ℕ) : ℝ) = 0 := by simp
  unfold Dc
  rw [Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le K) (by omega : K ≤ 4 * K),
    ← Finset.sum_Ico_consecutive _ (by omega : K ≤ 3 * K) (by omega : 3 * K ≤ 4 * K)]
  rw [dst_aux_const p (4 * K) 0 K 1 (sig2 K) (Nat.zero_le _)
      (fun k hk => dst_aux_sig2_a K k hk),
    dst_aux_const p (4 * K) K (3 * K) (-1) (sig2 K) (by omega)
      (fun k hk => dst_aux_sig2_b K k hk),
    dst_aux_const p (4 * K) (3 * K) (4 * K) 1 (sig2 K) (by omega)
      (fun k hk => dst_aux_sig2_c K k hk)]
  rw [hA, hB, hC, hD]
  ring

theorem abs_sig1_le (K k : ℕ) : |sig1 K k| ≤ 1 := by
  unfold sig1
  split_ifs <;> norm_num

theorem abs_sig2_le (K k : ℕ) : |sig2 K k| ≤ 1 := by
  unfold sig2
  split_ifs <;> norm_num

theorem Dc_sig1 (K : ℕ) (hK : 0 < K) :
    Dc 0 (4 * K) (sig1 K) = 0 ∧ Dc 1 (4 * K) (sig1 K) = 1 / 4 ∧ Dc 2 (4 * K) (sig1 K) = 1 / 8 := by
  rw [dst_aux_sig1 0 K hK, dst_aux_sig1 1 K hK, dst_aux_sig1 2 K hK]
  simp only [dst_aux_cpsi0, dst_aux_cpsi1, dst_aux_cpsi2]
  norm_num

theorem Dc_sig2 (K : ℕ) (hK : 0 < K) :
    Dc 0 (4 * K) (sig2 K) = 0 ∧ Dc 1 (4 * K) (sig2 K) = 0 ∧ Dc 2 (4 * K) (sig2 K) = -1 / 32 := by
  rw [dst_aux_sig2 0 K hK, dst_aux_sig2 1 K hK, dst_aux_sig2 2 K hK]
  simp only [dst_aux_cpsi0, dst_aux_cpsi1, dst_aux_cpsi2]
  norm_num

end PositiveSplitting.M1
