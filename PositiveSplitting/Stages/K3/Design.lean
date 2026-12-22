/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The per-design constant and the choice of the design (Lemma 9.5)

Lemma 9.5 of the paper: `c(α) = (1 + |1 - 8 α + 8 α^2|) / √(64 α^2 (1 - 2 α)^3)`
(`= (1 + |p|) / (8 α (1 - 2 α)^(3/2))` on `(0, 1/2)`), continuous at `a = (2 - √2)/4`, where
`c(a) = κ = 1/√(6√2 - 8)`; designs `α = r / (2 (r + m))` reach every neighbourhood of `a`.

* `cfun_at_a`: `c(a) = κ` (`p(a) = 0`, `64 a^2 (1 - 2a)^3 = 6√2 - 8`).
* `continuousAt_cfun`: `c` is continuous at `a`.
* `exists_design`: for every `δ > 0` a design `(r, m)`, `r, m ≥ 1`, with `c(r / (2 (r + m))) < κ + δ`.
* `cfun_eq`: for real `0 < r`, `2 r < q`, the limit constant of Proposition 9.4,
  `q η (1 + |p|)` with `η = √(k0/k2)`, `k0 = q/6`, `k2 = (32/3) r^2 (q - 2r)^3 / q^2`,
  `p = (q^2 - 8 q r + 8 r^2)/q^2`, equals `c(r/q)`.
-/

namespace PositiveSplitting.K3

noncomputable section

/-- `c(α) = (1 + |1 - 8 α + 8 α^2|) / √(64 α^2 (1 - 2 α)^3)`. -/
def cfun (α : ℝ) : ℝ := (1 + |1 - 8 * α + 8 * α ^ 2|) / Real.sqrt (64 * α ^ 2 * (1 - 2 * α) ^ 3)

theorem design_poly_a :
    1 - 8 * ((2 - Real.sqrt 2) / 4) + 8 * ((2 - Real.sqrt 2) / 4) ^ 2 = 0 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 2 : ℝ) * hs

theorem design_denom_a :
    64 * ((2 - Real.sqrt 2) / 4) ^ 2 * (1 - 2 * ((2 - Real.sqrt 2) / 4)) ^ 3 =
      6 * Real.sqrt 2 - 8 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (Real.sqrt 2 ^ 3 / 2 - 2 * Real.sqrt 2 ^ 2 + 3 * Real.sqrt 2 - 4) * hs

theorem design_sqrt2_lt : Real.sqrt 2 < 3 / 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

theorem design_sqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)

theorem design_pos_a : 0 < 6 * Real.sqrt 2 - 8 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

theorem design_a_gt : 1 / 8 < (2 - Real.sqrt 2) / 4 := by
  linarith [design_sqrt2_lt]

theorem design_a_lt : (2 - Real.sqrt 2) / 4 < 1 / 2 := by
  linarith [design_sqrt2_pos]

open Filter Topology in
theorem design_tendsto (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun k : ℕ => (⌊2 * (k : ℝ) * a⌋₊ : ℝ) / (2 * (k : ℝ))) atTop (𝓝 a) := by
  have hconst : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  have hlow : Tendsto (fun k : ℕ => a - (1 / 2 : ℝ) / (k : ℝ)) atTop (𝓝 a) := by
    have h := hconst.sub (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ))
    rwa [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hconst ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    show a - (1 / 2 : ℝ) / (k : ℝ) ≤ (⌊2 * (k : ℝ) * a⌋₊ : ℝ) / (2 * (k : ℝ))
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (k : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < k).ne'
    have h2 := Nat.lt_floor_add_one (2 * (k : ℝ) * a)
    have heq : a - (1 / 2 : ℝ) / (k : ℝ) = (2 * (k : ℝ) * a - 1) / (2 * (k : ℝ)) := by
      field_simp
    rw [heq]
    gcongr
    linarith
  · filter_upwards [eventually_ge_atTop 1] with k hk
    show (⌊2 * (k : ℝ) * a⌋₊ : ℝ) / (2 * (k : ℝ)) ≤ a
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hx0 : 0 ≤ 2 * (k : ℝ) * a :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) ha
    have h1 := Nat.floor_le hx0
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (k : ℝ))]
    linarith

open Filter Topology in
theorem design_exists_of_nhds (a : ℝ) (ha1 : 1 / 8 < a) (ha2 : a < 1 / 2) (P : ℝ → Prop)
    (hP : ∀ᶠ α in 𝓝 a, P α) :
    ∃ r m : ℕ, 1 ≤ r ∧ 1 ≤ m ∧ P ((r : ℝ) / (2 * ((r : ℝ) + (m : ℝ)))) := by
  have ha0 : 0 ≤ a := by linarith
  have hE : ∀ᶠ k : ℕ in atTop, P ((⌊2 * (k : ℝ) * a⌋₊ : ℝ) / (2 * (k : ℝ))) :=
    (design_tendsto a ha0).eventually hP
  obtain ⟨k, hk, hk4⟩ := (hE.and (eventually_ge_atTop 4)).exists
  have hk4' : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hkpos : (0 : ℝ) < k := by linarith
  have hx0 : 0 ≤ 2 * (k : ℝ) * a := mul_nonneg (mul_nonneg (by norm_num) hkpos.le) ha0
  have hfl : (⌊2 * (k : ℝ) * a⌋₊ : ℝ) ≤ 2 * (k : ℝ) * a := Nat.floor_le hx0
  have hfl2 : 2 * (k : ℝ) * a < k := by
    nlinarith [mul_pos hkpos (by linarith : (0 : ℝ) < 1 - 2 * a)]
  have hlt : (⌊2 * (k : ℝ) * a⌋₊ : ℝ) < k := lt_of_le_of_lt hfl hfl2
  have hlt' : ⌊2 * (k : ℝ) * a⌋₊ < k := by exact_mod_cast hlt
  have hone : 1 ≤ ⌊2 * (k : ℝ) * a⌋₊ :=
    Nat.le_floor (by push_cast; nlinarith [mul_nonneg (sub_nonneg.2 hk4') ha0])
  have hcast : (⌊2 * (k : ℝ) * a⌋₊ : ℝ) + ((k - ⌊2 * (k : ℝ) * a⌋₊ : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_sub hlt'.le]
    ring
  refine ⟨⌊2 * (k : ℝ) * a⌋₊, k - ⌊2 * (k : ℝ) * a⌋₊, hone, by omega, ?_⟩
  rw [hcast]
  exact hk

theorem cfun_at_a : cfun ((2 - Real.sqrt 2) / 4) = 1 / Real.sqrt (6 * Real.sqrt 2 - 8) := by
  unfold cfun
  rw [design_poly_a, design_denom_a]
  simp

theorem continuousAt_cfun : ContinuousAt cfun ((2 - Real.sqrt 2) / 4) := by
  show ContinuousAt (fun α : ℝ => (1 + |1 - 8 * α + 8 * α ^ 2|) /
    Real.sqrt (64 * α ^ 2 * (1 - 2 * α) ^ 3)) ((2 - Real.sqrt 2) / 4)
  refine ContinuousAt.div ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · show Real.sqrt (64 * ((2 - Real.sqrt 2) / 4) ^ 2 * (1 - 2 * ((2 - Real.sqrt 2) / 4)) ^ 3) ≠ 0
    rw [design_denom_a]
    exact (Real.sqrt_pos.2 design_pos_a).ne'

theorem exists_design (δ : ℝ) (hδ : 0 < δ) :
    ∃ r m : ℕ, 1 ≤ r ∧ 1 ≤ m ∧
      cfun ((r : ℝ) / (2 * ((r : ℝ) + (m : ℝ)))) < 1 / Real.sqrt (6 * Real.sqrt 2 - 8) + δ := by
  have hlt : cfun ((2 - Real.sqrt 2) / 4) < 1 / Real.sqrt (6 * Real.sqrt 2 - 8) + δ := by
    rw [cfun_at_a]
    linarith
  have hP : ∀ᶠ α in nhds ((2 - Real.sqrt 2) / 4),
      cfun α < 1 / Real.sqrt (6 * Real.sqrt 2 - 8) + δ :=
    Filter.Tendsto.eventually_lt_const hlt continuousAt_cfun
  exact design_exists_of_nhds _ design_a_gt design_a_lt
    (fun α => cfun α < 1 / Real.sqrt (6 * Real.sqrt 2 - 8) + δ) hP

theorem design_XY (q r s : ℝ) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    q / 6 / (32 / 3 * r ^ 2 * s ^ 3 / q ^ 2) * (64 * (r / q) ^ 2 * (s / q) ^ 3) = (1 / q) ^ 2 := by
  field_simp
  ring

theorem design_key (q r : ℝ) (hr : 0 < r) (hq : 2 * r < q) :
    q * Real.sqrt (q / 6 / (32 / 3 * r ^ 2 * (q - 2 * r) ^ 3 / q ^ 2)) *
      Real.sqrt (64 * (r / q) ^ 2 * (1 - 2 * (r / q)) ^ 3) = 1 := by
  have hq0 : 0 < q := by linarith
  have hqr : 0 < q - 2 * r := by linarith
  have hq0' : q ≠ 0 := hq0.ne'
  have hqr' : q - 2 * r ≠ 0 := hqr.ne'
  have hr' : r ≠ 0 := hr.ne'
  have hX0 : 0 ≤ q / 6 / (32 / 3 * r ^ 2 * (q - 2 * r) ^ 3 / q ^ 2) :=
    div_nonneg (div_nonneg hq0.le (by norm_num))
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg r)) (pow_nonneg hqr.le 3))
        (sq_nonneg q))
  have hY : 1 - 2 * (r / q) = (q - 2 * r) / q := by
    rw [sub_div, div_self hq0', mul_div_assoc]
  have hXY : q / 6 / (32 / 3 * r ^ 2 * (q - 2 * r) ^ 3 / q ^ 2) *
      (64 * (r / q) ^ 2 * (1 - 2 * (r / q)) ^ 3) = (1 / q) ^ 2 := by
    rw [hY]
    exact design_XY q r (q - 2 * r) hq0' hr' hqr'
  calc q * Real.sqrt (q / 6 / (32 / 3 * r ^ 2 * (q - 2 * r) ^ 3 / q ^ 2)) *
        Real.sqrt (64 * (r / q) ^ 2 * (1 - 2 * (r / q)) ^ 3)
      = q * (Real.sqrt (q / 6 / (32 / 3 * r ^ 2 * (q - 2 * r) ^ 3 / q ^ 2)) *
          Real.sqrt (64 * (r / q) ^ 2 * (1 - 2 * (r / q)) ^ 3)) := by ring
    _ = q * Real.sqrt (q / 6 / (32 / 3 * r ^ 2 * (q - 2 * r) ^ 3 / q ^ 2) *
          (64 * (r / q) ^ 2 * (1 - 2 * (r / q)) ^ 3)) := by rw [Real.sqrt_mul hX0]
    _ = q * Real.sqrt ((1 / q) ^ 2) := by rw [hXY]
    _ = q * (1 / q) := by rw [Real.sqrt_sq (div_nonneg zero_le_one hq0.le)]
    _ = 1 := mul_one_div_cancel hq0'

theorem cfun_eq (q r : ℝ) (hr : 0 < r) (hq : 2 * r < q) :
    q * Real.sqrt (q / 6 / (32 / 3 * r ^ 2 * (q - 2 * r) ^ 3 / q ^ 2)) *
      (1 + |(q ^ 2 - 8 * q * r + 8 * r ^ 2) / q ^ 2|) = cfun (r / q) := by
  have hq0 : 0 < q := by linarith
  have hq0' : q ≠ 0 := hq0.ne'
  have hp : 1 - 8 * (r / q) + 8 * (r / q) ^ 2 = (q ^ 2 - 8 * q * r + 8 * r ^ 2) / q ^ 2 := by
    field_simp
  have hkey := design_key q r hr hq
  have hsY : Real.sqrt (64 * (r / q) ^ 2 * (1 - 2 * (r / q)) ^ 3) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hkey
    norm_num at hkey
  unfold cfun
  rw [hp, eq_div_iff hsY]
  linear_combination (1 + |(q ^ 2 - 8 * q * r + 8 * r ^ 2) / q ^ 2|) * hkey

end

end PositiveSplitting.K3
