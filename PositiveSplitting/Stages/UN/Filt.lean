/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.NilExp

@[expose] public section

/-!
# Multiplicative filtrations that vanish at a finite step

`NilFil A M`: submodules `F d` of a `ℂ`-algebra `A`, decreasing, with `F 0 = A`,
`F d * F e ⊆ F (d + e)` and `F M = 0`. Every element of `F 1` then has `x ^ M = 0`, so `nexp M`
and `nlog M` are the exponential and the logarithm on `F 1` and `1 + F 1`.
-/

namespace PositiveSplitting.UN

open Finset

/-- A decreasing multiplicative filtration of a `ℂ`-algebra, zero from step `M` on. -/
structure NilFil (A : Type*) [Ring A] [Algebra ℂ A] (M : ℕ) where
  /-- The step `d` of the filtration. -/
  F : ℕ → Submodule ℂ A
  mem_zero : ∀ x, x ∈ F 0
  anti : ∀ {d e : ℕ}, d ≤ e → F e ≤ F d
  mul_mem : ∀ {d e : ℕ} {x y : A}, x ∈ F d → y ∈ F e → x * y ∈ F (d + e)
  eq_zero : ∀ {x : A}, x ∈ F M → x = 0

namespace NilFil

variable {A : Type*} [Ring A] [Algebra ℂ A] {M : ℕ} (𝓕 : NilFil A M)

theorem eq_zero_of_le {d : ℕ} (hd : M ≤ d) {x : A} (hx : x ∈ 𝓕.F d) : x = 0 :=
  𝓕.eq_zero (𝓕.anti hd hx)

theorem pow_mem {x : A} (hx : x ∈ 𝓕.F 1) (n : ℕ) : x ^ n ∈ 𝓕.F n := by
  induction n with
  | zero => exact 𝓕.mem_zero _
  | succ n ih => rw [pow_succ]; exact 𝓕.mul_mem ih hx

theorem pow_eq_zero {x : A} (hx : x ∈ 𝓕.F 1) : x ^ M = 0 :=
  𝓕.eq_zero (𝓕.pow_mem hx M)

theorem pow_mem_of_mem {d : ℕ} {x : A} (hx : x ∈ 𝓕.F d) {n : ℕ} (hn : 0 < n) : x ^ n ∈ 𝓕.F d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simpa using hx
    · rw [pow_succ]; exact 𝓕.anti (by omega) (𝓕.mul_mem (ih hn') hx)

theorem mul_mem_left {d : ℕ} {x : A} (y : A) (hx : x ∈ 𝓕.F d) : y * x ∈ 𝓕.F d := by
  simpa using 𝓕.mul_mem (𝓕.mem_zero y) hx

theorem mul_mem_right {d : ℕ} {x : A} (y : A) (hx : x ∈ 𝓕.F d) : x * y ∈ 𝓕.F d := by
  simpa using 𝓕.mul_mem hx (𝓕.mem_zero y)

/-- The commutator with an element of `F 1` raises the step by one. -/
theorem lie_mem {d : ℕ} {z w : A} (hz : z ∈ 𝓕.F 1) (hw : w ∈ 𝓕.F d) :
    z * w - w * z ∈ 𝓕.F (d + 1) := by
  refine sub_mem ?_ (𝓕.mul_mem hw hz)
  rw [add_comm]; exact 𝓕.mul_mem hz hw

include 𝓕 in
/-- With `M = 0` the algebra is trivial. -/
theorem subsingleton_of_zero (h : M = 0) (a b : A) : a = b := by
  have h1 : (1 : A) = 0 := 𝓕.eq_zero (𝓕.anti h.le (𝓕.mem_zero 1))
  exact (subsingleton_of_zero_eq_one h1.symm).elim _ _

theorem nexp_sub_one_mem {K : ℕ} (hK : 0 < K) {x : A} (hx : x ∈ 𝓕.F 1) :
    nexp K x - 1 ∈ 𝓕.F 1 := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [nexp, sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_right]
  exact sum_mem fun n _ => Submodule.smul_mem _ _ (𝓕.pow_mem_of_mem hx (Nat.succ_pos n))

theorem nlog_mem {K : ℕ} {g : A} (hg : g - 1 ∈ 𝓕.F 1) : nlog K g ∈ 𝓕.F 1 := by
  refine sum_mem fun n _ => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Submodule.smul_mem _ _ (𝓕.pow_mem_of_mem hg hn)

end NilFil

end PositiveSplitting.UN
