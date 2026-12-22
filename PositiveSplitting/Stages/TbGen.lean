/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Tb

@[expose] public section

/-!
# `82 n Tb(n)` decreases in `n` from any base point `n1 ≥ 3`

Section 7 of the paper, step 5, as `Stages.tb_mono` with `3` replaced by `n1`: used at
`n1 = 10^8` for the constant `1.436745` of `stages_upper_lim`.
-/

namespace PositiveSplitting.Stages

noncomputable section

theorem tbg_t1_le (a b n n1 : ℝ) (hb : 0 ≤ b) (h3 : 3 ≤ n1) (hn : n1 ≤ n) (ha3 : a < 3) :
    t1f a b n ≤ t1f a b n1 := by
  have hn3 : 3 ≤ n := le_trans h3 hn
  rw [tb_t1_eq a b n hn3, tb_t1_eq a b n1 h3]
  have h1 : 0 < n - a := by linarith
  have h2 : 0 < n1 - a := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg hb (sub_nonneg.2 hn)]

theorem tbg_t1_mul (a b n n1 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h3 : 3 ≤ n1) (hn : n1 ≤ n)
    (ha3 : a < 3) : n * t1f a b n ≤ n1 * t1f a b n1 := by
  have hn3 : 3 ≤ n := le_trans h3 hn
  rw [tb_t1_eq a b n hn3, tb_t1_eq a b n1 h3]
  have h1 : 0 < n - a := by linarith
  have h2 : 0 < n1 - a := by linarith
  have e1 : n * (b / (n - a)) = (n * b) / (n - a) := by ring
  have e2 : n1 * (b / (n1 - a)) = (n1 * b) / (n1 - a) := by ring
  rw [e1, e2, div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 hn)]

theorem tbg_xf_le (K n n1 : ℝ) (hK : 0 ≤ K) (h3 : 3 ≤ n1) (hn : n1 ≤ n) :
    xf K n ≤ xf K n1 := by
  unfold xf
  have h1 : 0 < 2 * n * (82 * n - 1 / 2) := by
    apply mul_pos <;> linarith
  have h2 : 0 < 2 * n1 * (82 * n1 - 1 / 2) := by
    apply mul_pos <;> linarith
  rw [div_le_div_iff₀ h1 h2]
  have h4 : 0 ≤ 2 * n * (82 * n - 1 / 2) - 2 * n1 * (82 * n1 - 1 / 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hn) (by linarith : (0:ℝ) ≤ 164 * (n + n1) - 1)]
  nlinarith [mul_nonneg hK h4]

theorem tbg_xf_mul (K n n1 : ℝ) (hK : 0 ≤ K) (h3 : 3 ≤ n1) (hn : n1 ≤ n) :
    n * xf K n ≤ n1 * xf K n1 := by
  unfold xf
  have h1 : 0 < 2 * n * (82 * n - 1 / 2) := by
    apply mul_pos <;> linarith
  have h2 : 0 < 2 * n1 * (82 * n1 - 1 / 2) := by
    apply mul_pos <;> linarith
  have e1 : n * (K / (2 * n * (82 * n - 1 / 2))) = (n * K) / (2 * n * (82 * n - 1 / 2)) := by
    ring
  have e2 : n1 * (K / (2 * n1 * (82 * n1 - 1 / 2))) =
      (n1 * K) / (2 * n1 * (82 * n1 - 1 / 2)) := by
    ring
  rw [e1, e2, div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg (mul_nonneg hK (by linarith : (0:ℝ) ≤ n))
    (mul_nonneg (by linarith : (0:ℝ) ≤ n1) (sub_nonneg.2 hn))]

theorem tbg_t2_num (x y m c : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1)
    (hmx : m * x ≤ c * y) : m * (x / (1 - x ^ 2)) ≤ c * (y / (1 - y ^ 2)) := by
  have hx1 : x < 1 := lt_of_le_of_lt hxy hy
  have hy0 : 0 ≤ y := le_trans hx hxy
  have h1 : 0 < 1 - x ^ 2 := by nlinarith [mul_nonneg hx (sub_nonneg.2 hx1.le)]
  have h2 : 0 < 1 - y ^ 2 := by nlinarith [mul_nonneg hy0 (sub_nonneg.2 hy.le)]
  have h3 : 1 - y ^ 2 ≤ 1 - x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (add_nonneg hx hy0)]
  calc m * (x / (1 - x ^ 2)) = (m * x) / (1 - x ^ 2) := by ring
    _ ≤ (c * y) / (1 - x ^ 2) := div_le_div_of_nonneg_right hmx h1.le
    _ ≤ (c * y) / (1 - y ^ 2) := div_le_div_of_nonneg_left (mul_nonneg hc hy0) h2 h3
    _ = c * (y / (1 - y ^ 2)) := by ring

theorem tbg_combine (p q P Q m c : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hc : 0 ≤ c)
    (hmp : m * p ≤ c * P) (hmq : m * q ≤ c * Q) (hpq : p * q ≤ P * Q) (hPQ : P * Q < 1) :
    82 * m * ((p + q) / (1 - p * q)) ≤ 82 * c * ((P + Q) / (1 - P * Q)) := by
  have hD : 0 < 1 - P * Q := by linarith
  have hDn : 0 < 1 - p * q := by linarith
  have hsum : m * (p + q) ≤ c * (P + Q) := by nlinarith
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hDn hD]
  nlinarith [mul_nonneg (sub_nonneg.2 hsum) hD.le,
    mul_nonneg (mul_nonneg hc (add_nonneg hP hQ)) (sub_nonneg.2 hpq)]

theorem tb_mono_gen (a b K n n1 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K) (h3 : 3 ≤ n1)
    (hn : n1 ≤ n) (ha3 : a < 3) (hx1 : xf K n1 < 1) (h12 : t1f a b n1 * t2f K n1 < 1) :
    xf K n < 1 ∧ 0 ≤ t1f a b n ∧ 0 ≤ t2f K n ∧ t1f a b n * t2f K n < 1 ∧
      82 * n * tbf a b K n ≤ 82 * n1 * tbf a b K n1 := by
  have hn3 : 3 ≤ n := le_trans h3 hn
  have hn1 : 0 ≤ n1 := by linarith
  have hxn : xf K n ≤ xf K n1 := tbg_xf_le K n n1 hK h3 hn
  have hx0 : 0 ≤ xf K n := tb_xf_nonneg K n hK hn3
  have hxn1 : xf K n < 1 := lt_of_le_of_lt hxn hx1
  have hp0 : 0 ≤ t1f a b n := tb_t1_nonneg a b n hb hn3 ha3
  have hP0 : 0 ≤ t1f a b n1 := tb_t1_nonneg a b n1 hb h3 ha3
  have hq0 : 0 ≤ t2f K n := by
    unfold t2f
    exact tb_t2_nonneg (xf K n) hx0 hxn1
  have hQ0 : 0 ≤ t2f K n1 := by
    unfold t2f
    exact tb_t2_nonneg (xf K n1) (tb_xf_nonneg K n1 hK h3) hx1
  have hpP : t1f a b n ≤ t1f a b n1 := tbg_t1_le a b n n1 hb h3 hn ha3
  have hmp : n * t1f a b n ≤ n1 * t1f a b n1 := tbg_t1_mul a b n n1 ha hb h3 hn ha3
  have hqQ : t2f K n ≤ t2f K n1 := by
    unfold t2f
    exact tb_t2_mono (xf K n) (xf K n1) hx0 hxn hx1
  have hmq : n * t2f K n ≤ n1 * t2f K n1 := by
    unfold t2f
    exact tbg_t2_num (xf K n) (xf K n1) n n1 hn1 hx0 hxn hx1 (tbg_xf_mul K n n1 hK h3 hn)
  have hprod : t1f a b n * t2f K n ≤ t1f a b n1 * t2f K n1 :=
    mul_le_mul hpP hqQ hq0 hP0
  refine ⟨hxn1, hp0, hq0, lt_of_le_of_lt hprod h12, ?_⟩
  unfold tbf
  exact tbg_combine (t1f a b n) (t2f K n) (t1f a b n1) (t2f K n1) n n1 hP0 hQ0 hn1 hmp hmq
    hprod h12

end

end PositiveSplitting.Stages
