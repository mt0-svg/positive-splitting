/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Part1.Induction

@[expose] public section

/-!
# The frozen statements

`sector_splitting` and `positive_splitting`, the two statements of `PositiveSplitting.Challenge`,
with the definitions of `PositiveSplitting.Part1.Defs` (copied verbatim from
the statement file). The proof: A(N) applied to the relaxed word `exp(X_1 + ... + X_k)` gives a
staircase equal to it in `TA k N` (`exists_stair`); the quotient map carries the frozen products to
staircases (`q_block`). `positive_splitting` is the case `k = 2`, `ε = 1`.
-/

namespace PositiveSplitting

open Finset Filter Topology

variable {k N : ℕ}

/-- A staircase with coefficients in the sector equal to `exp(Y)` in `TA k N`. -/
theorem exists_stair (hk : k ≠ 0) (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : List (Fin k → ℂ), InS ε L ∧ stair k N L = texp k N (ysum k N) := by
  have hR : IsRelax k N ε (texp k N (ysum k N)) :=
    ⟨[fun _ => 1], fun b hb j => by
      rw [List.mem_singleton] at hb
      rw [hb]
      exact one_mem_sector hε, by simp [relax, rfac, ysum]⟩
  have hRo : HasOrder N ((1 : ℝ) : ℂ) (texp k N (ysum k N)) := by
    rw [HasOrder, Complex.ofReal_one, one_smul, sub_self]
    exact zero_mem _
  have hcl := claimA hk hN ε N hN 1 one_pos _ hR hRo
  obtain ⟨P, ⟨L, hL, rfl⟩, hPo⟩ := closure_nonempty_iff.1 ⟨_, hcl⟩
  refine ⟨L, hL, ?_⟩
  rw [HasOrder, Complex.ofReal_one, one_smul] at hPo
  exact sub_eq_zero.1 (eq_zero_of_mem_tfil (Nat.lt_succ_self N) hPo)

theorem q_block (c : Fin k → ℂ) : q k N (block N c) = tblock k N c := by
  rw [block, map_list_prod, List.map_ofFn, tblock]
  congr 1
  refine List.ofFn_inj.2 (funext fun j => ?_)
  simp only [Function.comp_apply, q_gexpTrunc, map_smul]
  rfl

theorem gexpTrunc_zero : gexpTrunc N (0 : Alg k) = 1 := by
  rw [gexpTrunc, sum_eq_single 0]
  · simp
  · intro n _ hn; simp [zero_pow hn]
  · simp

theorem sector_splitting (k N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    simp [gexpTrunc_zero]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    simp [gexpTrunc]
  obtain ⟨L, hL, hLe⟩ := exists_stair hk.ne' hN hε
  refine ⟨L.length, fun i => L.get i, fun i j => sector_sub (hL _ (List.get_mem L i) j), ?_⟩
  rw [← q_eq_zero_iff, map_sub, map_list_prod, List.map_ofFn, q_gexpTrunc, map_sum]
  have h1 : List.ofFn ((q k N) ∘ fun i => block N (L.get i)) = L.map (tblock k N) := by
    conv_rhs => rw [← List.ofFn_get L]
    rw [List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp_apply, q_block]
  rw [h1, ← stair, hLe, sub_eq_zero]
  rfl

theorem positive_splitting (N : ℕ) :
    ∃ (s : ℕ) (a b : Fin s → ℂ), (∀ i, 0 < (a i).re ∧ 0 < (b i).re) ∧
      (List.ofFn fun i => expTrunc N (a i • X 0) * expTrunc N (b i • X 1)).prod
        - expTrunc N (X 0 + X 1) ∈ highDeg N := by
  obtain ⟨s, a, ha, h⟩ := sector_splitting 2 N 1 one_pos
  refine ⟨s, fun i => a i 0, fun i => a i 1, fun i => ⟨(ha i 0).1, (ha i 1).1⟩, ?_⟩
  have key : (List.ofFn fun i => expTrunc N (a i 0 • X 0) * expTrunc N (a i 1 • X 1)).prod
      - expTrunc N (X 0 + X 1) =
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) := by
    congr 1
    · refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
      simp only [block, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      rfl
    · rw [Fin.sum_univ_two]
      rfl
  rw [key]
  exact h

end PositiveSplitting
