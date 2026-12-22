/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.Implicit
public import PositiveSplitting.Stages.UN.Stair
public import PositiveSplitting.Stages.UN.Null
public import PositiveSplitting.Stages.UN.Ineq
public import PositiveSplitting.Part1.Main

@[expose] public section

/-!
# Theorem 8.1 for every `k` (Section 8 of the paper)

`upper_every` is the statement `stages_upper_every` of `PositiveSplitting.ChallengeStages`.
For `k ≥ 2` and `N ≥ 1`: a null cell (`exists_nullCell`), the family of `exists_family` (radius
`r`, bound `W`), `λ = 1/L` and `T = 1/n` with integers `L, n > 1/r` (integer
times, no step 0), the staircase `M_n(w)` equal to `exp(cY)` (`stair_eq_of_bigG`), every
coefficient divided by `c`. Its `m n L c` blocks have coefficients
`l_bj (1 + u_j/n)/(c L n)` in the sector of slope `ε` once `n > W (1 + 1/ε)` (`sector_coeff`),
and `n = L + ⌈W (1 + 1/ε)⌉` gives the count (`count_le`). `k = 0`, `k = 1` and `N = 0` are
direct.
-/

namespace PositiveSplitting.UN

open Finset

variable {k N : ℕ}

/-- A staircase equal to `exp(Y)` in `TA k N` is a method of order `N`. -/
theorem order_of_stair (L : List (Fin k → ℂ)) (h : stair k N L = texp k N (ysum k N)) :
    (List.ofFn fun i => block N (L.get i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N := by
  rw [← q_eq_zero_iff, map_sub, map_list_prod, List.map_ofFn, q_gexpTrunc, map_sum]
  have h1 : List.ofFn ((q k N) ∘ fun i => block N (L.get i)) = L.map (tblock k N) := by
    conv_rhs => rw [← List.ofFn_get L]
    rw [List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp_apply, q_block]
  rw [h1, ← stair, h, sub_eq_zero]
  rfl

theorem upper_every (k N : ℕ) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∃ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (s : ℝ) ≤ C * (1 + 1 / ε) ∧
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · refine ⟨0, fun ε _ => ⟨0, Fin.elim0, by simp, fun i => Fin.elim0 i, ?_⟩⟩
      simp [gexpTrunc_zero]
    · refine ⟨1, fun ε hε => ⟨1, fun _ _ => 1, ?_, fun _ _ => ⟨by simp, by simp [hε.le]⟩, ?_⟩⟩
      · have : (0 : ℝ) ≤ 1 / ε := by positivity
        simp only [Nat.cast_one, one_mul]
        linarith
      · have h := order_of_stair (k := 1) (N := N) [fun _ => 1] (by simp [stair, tblock, ysum])
        simpa using h
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨0, fun ε _ => ⟨0, Fin.elim0, by simp, fun i => Fin.elim0 i, ?_⟩⟩
    simp [gexpTrunc]
  have hk0 : k ≠ 0 := by omega
  obtain ⟨m, l, hlpos, hl1, hlprod⟩ := exists_nullCell k N hk
  let C : NullCell k N := ⟨m, l, hlpos, hl1, hlprod⟩
  obtain ⟨K, μ, r, W, hr, hc, hfam⟩ := exists_family hk hN C
  set c : ℕ := ∑ p, μ p with hcdef
  set W' : ℝ := max W 0 with hW'def
  have hW' : 0 ≤ W' := le_max_right _ _
  set L0 : ℕ := ⌈1 / r⌉₊ + 1 with hL0def
  have hL0r : 1 / r < L0 := by
    have := Nat.le_ceil (1 / r)
    rw [hL0def]; push_cast; linarith
  have hL1 : (1 : ℝ) ≤ L0 := by rw [hL0def]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈1 / r⌉₊]
  refine ⟨((m * L0 * c : ℕ) : ℝ) * (L0 + W' + 1), fun ε hε => ?_⟩
  set n : ℕ := L0 + ⌈W' * (1 + 1 / ε)⌉₊ with hndef
  have hceil := Nat.le_ceil (W' * (1 + 1 / ε))
  have hnL : (L0 : ℝ) ≤ n := by
    rw [hndef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈W' * (1 + 1 / ε)⌉₊]
  have hL0pos : (0 : ℝ) < L0 := by linarith
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le hL0pos hnL
  have hnW : W' * (1 + 1 / ε) < n := by
    rw [hndef]; push_cast; linarith
  have hnr : 1 / r < n := lt_of_lt_of_le hL0r hnL
  set T : ℂ := (n : ℂ)⁻¹ with hTdef
  set lam : ℂ := (L0 : ℂ)⁻¹ with hlamdef
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by exact_mod_cast hnpos.ne')
  have hL00 : (L0 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by exact_mod_cast hL0pos.ne')
  have hT : T ≠ 0 := inv_ne_zero hn0
  have hlam : lam ≠ 0 := inv_ne_zero hL00
  have hsmall : ∀ x : ℕ, 1 / r < x → ‖((x : ℂ))⁻¹‖ < r := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_trans (by positivity) hx
    rw [norm_inv, Complex.norm_natCast, inv_lt_comm₀ hx0 hr, ← one_div]
    exact hx
  obtain ⟨w, hwW, hG⟩ := hfam T lam hT hlam (hsmall n hnr) (hsmall L0 hL0r)
  set R : Fin K → ℕ := fun p => μ p * n * L0 with hRdef
  have hR : ∀ p, (R p : ℂ) * (T * lam) = μ p := by
    intro p
    rw [hRdef, hTdef, hlamdef]
    push_cast
    field_simp
  set M := stairL C R lam T fun p => cen (w p) with hMdef
  have hM : stair k N M = texp k N ((c : ℂ) • ysum k N) :=
    stair_eq_of_bigG C hk0 μ R hT lam hR w _ hG
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set Lf := M.map fun b j => (c : ℂ)⁻¹ * b j with hLfdef
  have hLf : stair k N Lf = texp k N (ysum k N) := by
    rw [hLfdef, stair_map_mul, hM, dil_texp_ysum, inv_mul_cancel₀ hc0, one_smul]
  refine ⟨Lf.length, fun i => Lf.get i, ?_, fun i j => ?_, order_of_stair Lf hLf⟩
  · have hlen : Lf.length = c * n * L0 * m := by
      rw [hLfdef, List.length_map, hMdef, length_stairL, hRdef, hcdef, ← sum_mul, ← sum_mul]
    rw [hlen]
    have hcount := count_le L0 hε hW'
    rw [← hndef] at hcount
    have hpos : (0 : ℝ) ≤ ((m * L0 * c : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((c * n * L0 * m : ℕ) : ℝ) = ((m * L0 * c : ℕ) : ℝ) * n := by push_cast; ring
      _ ≤ ((m * L0 * c : ℕ) : ℝ) * ((L0 + W' + 1) * (1 + 1 / ε)) :=
          mul_le_mul_of_nonneg_left hcount hpos
      _ = ((m * L0 * c : ℕ) : ℝ) * (L0 + W' + 1) * (1 + 1 / ε) := by ring
  · obtain ⟨b, hb, hbe⟩ := List.mem_map.1 (List.get_mem Lf i)
    obtain ⟨p, b', rfl⟩ := mem_stairL C R lam T _ hb
    beta_reduce
    rw [← hbe]
    have hρ : (0 : ℝ) < (c : ℝ)⁻¹ * (L0 : ℝ)⁻¹ * (n : ℝ)⁻¹ * l b' j := by
      have : (0 : ℝ) < c := by exact_mod_cast hc
      have := hlpos b' j
      positivity
    have e : (c : ℂ)⁻¹ * (lam * T * ((C.l b' j : ℂ) * (1 + T * cen (w p) j))) =
        ((((c : ℝ)⁻¹ * (L0 : ℝ)⁻¹ * (n : ℝ)⁻¹ * l b' j : ℝ)) : ℂ) * (1 + (n : ℂ)⁻¹ * cen (w p) j) := by
      rw [hlamdef, hTdef]
      push_cast
      ring
    simp only
    rw [e]
    exact sector_coeff hρ hε hW' hnW ((hwW p j).trans (le_max_left _ _))

end PositiveSplitting.UN
