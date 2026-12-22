/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.M1.Arcs
public import PositiveSplitting.Stages.M1.Reduce

@[expose] public section

/-!
# Lemma 6.6 is attained

The three-switch profile `prof s` with `s = ((2 - √2)/4, 1/2, (2 + √2)/4)` (slopes `+1, -1, +1, -1`)
is 1-Lipschitz (`lipschitz_prof`), vanishes at `0` and `1`, has `∫₀¹ g = ∫₀¹ t g = 0` (the closed
forms `F0`, `F1`, `F2`) and `∫₀¹ g² = (3√2 - 4)/24` (the arcs `a, 1/2 - a, 1/2 - a, a`,
`a = (2 - √2)/4`, through `JJ_larc`).
-/

namespace PositiveSplitting.M1

/-- The arc lengths of the three-switch profile with switches `x, y, z` (ends `0, x, y, z, 1`). -/
theorem att_aux_larc (x y z : ℝ) :
    larc ![x, y, z] 0 = x ∧ larc ![x, y, z] 1 = y - x ∧
      larc ![x, y, z] 2 = z - y ∧ larc ![x, y, z] 3 = 1 - z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show x - 0 = x
    ring
  · rfl
  · rfl
  · rfl

/-- The energy `JJ ℓ 3 = ∫ g²` of a three-switch profile with arcs `x, 1/2 - x, 1/2 - x, x`. -/
theorem att_aux_energy (ℓ : ℕ → ℝ) (x : ℝ) (h0 : ℓ 0 = x) (h1 : ℓ 1 = 1 / 2 - x)
    (h2 : ℓ 2 = 1 / 2 - x) (h3 : ℓ 3 = x) :
    JJ ℓ 3 = 2 * x ^ 3 / 3 + 2 * x ^ 2 * (1 / 2 - x) - 2 * x * (1 / 2 - x) ^ 2 +
      2 * (1 / 2 - x) ^ 3 / 3 := by
  unfold JJ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Jarc, gg, uu, h0, h1, h2, h3]
  ring

theorem m1_attained :
    ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧ g 0 = 0 ∧ g 1 = 0 ∧
      ∫ t in (0 : ℝ)..1, g t = 0 ∧ ∫ t in (0 : ℝ)..1, t * g t = 0 ∧
      ∫ t in (0 : ℝ)..1, g t ^ 2 = (3 * Real.sqrt 2 - 4) / 24 := by
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr2lt : Real.sqrt 2 < 2 := by nlinarith
  obtain ⟨s, hsdef⟩ : ∃ s : Fin 3 → ℝ,
      s = ![(2 - Real.sqrt 2) / 4, 1 / 2, 1 - (2 - Real.sqrt 2) / 4] := ⟨_, rfl⟩
  have hs0 : s 0 = (2 - Real.sqrt 2) / 4 := by subst hsdef; rfl
  have hs1 : s 1 = 1 / 2 := by subst hsdef; rfl
  have hs2 : s 2 = 1 - (2 - Real.sqrt 2) / 4 := by subst hsdef; rfl
  have hmono : StrictMono s := by
    refine Fin.strictMono_iff_lt_succ.2 (fun i => ?_)
    fin_cases i
    · show s 0 < s 1
      rw [hs0, hs1]; linarith
    · show s 1 < s 2
      rw [hs1, hs2]; linarith
  have hsI : ∀ i, s i ∈ Set.Ioo (0 : ℝ) 1 := by
    have m0 : s 0 ∈ Set.Ioo (0 : ℝ) 1 := by rw [hs0]; exact ⟨by linarith, by linarith⟩
    have m1 : s 1 ∈ Set.Ioo (0 : ℝ) 1 := by rw [hs1]; exact ⟨by norm_num, by norm_num⟩
    have m2 : s 2 ∈ Set.Ioo (0 : ℝ) 1 := by rw [hs2]; exact ⟨by linarith, by linarith⟩
    intro i
    fin_cases i
    · exact m0
    · exact m1
    · exact m2
  have hsIcc : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1 := fun i => Set.Ioo_subset_Icc_self (hsI i)
  have hF0 : F0 s = 0 := by
    have hsum : ∑ i : Fin 3, (-1 : ℝ) ^ (i : ℕ) * (1 - s i) =
        (1 - s 0) - (1 - s 1) + (1 - s 2) := by
      rw [Fin.sum_univ_three]; norm_num
    unfold F0
    rw [hsum, hs0, hs1, hs2]; ring
  have hF1 : F1 s = 0 := by
    have hsum : ∑ i : Fin 3, (-1 : ℝ) ^ (i : ℕ) * (1 - s i) ^ 2 =
        (1 - s 0) ^ 2 - (1 - s 1) ^ 2 + (1 - s 2) ^ 2 := by
      rw [Fin.sum_univ_three]; norm_num; ring
    unfold F1
    rw [hsum, hs0, hs1, hs2]
    linear_combination (-1 / 8 : ℝ) * hr2
  have hF2 : F2 s = 0 := by
    have hsum : ∑ i : Fin 3, (-1 : ℝ) ^ (i : ℕ) * ((1 - s i ^ 3) / 3 - s i * (1 - s i ^ 2) / 2) =
        ((1 - s 0 ^ 3) / 3 - s 0 * (1 - s 0 ^ 2) / 2)
          - ((1 - s 1 ^ 3) / 3 - s 1 * (1 - s 1 ^ 2) / 2)
          + ((1 - s 2 ^ 3) / 3 - s 2 * (1 - s 2 ^ 2) / 2) := by
      rw [Fin.sum_univ_three]; norm_num; ring
    unfold F2
    rw [hsum, hs0, hs1, hs2]
    linear_combination (-1 / 16 : ℝ) * hr2
  have hL := att_aux_larc ((2 - Real.sqrt 2) / 4) (1 / 2) (1 - (2 - Real.sqrt 2) / 4)
  rw [← hsdef] at hL
  have hL2' : larc s 2 = 1 / 2 - (2 - Real.sqrt 2) / 4 := by rw [hL.2.2.1]; ring
  have hL3' : larc s 3 = (2 - Real.sqrt 2) / 4 := by rw [hL.2.2.2]; ring
  have hE := att_aux_energy (larc s) ((2 - Real.sqrt 2) / 4) hL.1 hL.2.1 hL2' hL3'
  have hJf : ∫ t in (0 : ℝ)..1, prof s t ^ 2 = Jf s := by
    unfold Jf; simp only [sq]
  refine ⟨prof s, lipschitz_prof s hmono.monotone, prof_zero s (fun i => (hsI i).1.le),
    ?_, ?_, ?_, ?_⟩
  · rw [prof_one s (fun i => (hsI i).2.le), hF0]
  · rw [integral_prof s hsIcc, hF1]
  · rw [integral_mul_prof s hsIcc, hF2]
  · rw [hJf, ← JJ_larc s hmono hsI, hE]
    linear_combination ((Real.sqrt 2 - 2) / 16) * hr2

end PositiveSplitting.M1
