/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The slope bound of Theorem 7.1 decreases in `n` (Section 7 of the paper, step 5)

`t1 = e ib / (1 - e rb)`, `x = e (3 (|Yh| + rad) + |Wh| + rad) / (2 (82 n - 1/2))`,
`t2 = x / (1 - x^2)`, `Tb = (t1 + t2) / (1 - t1 t2)` with `e = 1/n`; here `a = rb`, `b = ib`,
`K = 3 (|Yh| + rad) + |Wh| + rad`. `tb_mono`: `82 n Tb(n) ≤ 246 Tb(3)` for every real `n ≥ 3`.
-/

namespace PositiveSplitting.Stages

noncomputable section

/-- `t1` at `e = 1/n`. -/
def t1f (a b n : ℝ) : ℝ := b / n / (1 - a / n)

/-- `x` at `e = 1/n`. -/
def xf (K n : ℝ) : ℝ := K / (2 * n * (82 * n - 1 / 2))

/-- `t2 = x / (1 - x^2)`. -/
def t2f (K n : ℝ) : ℝ := xf K n / (1 - xf K n ^ 2)

/-- `Tb = (t1 + t2) / (1 - t1 t2)`. -/
def tbf (a b K n : ℝ) : ℝ := (t1f a b n + t2f K n) / (1 - t1f a b n * t2f K n)

theorem tb_t1_nonneg (a b n : ℝ) (hb : 0 ≤ b) (hn : 3 ≤ n) (ha3 : a < 3) :
    0 ≤ t1f a b n := by
  have hn0 : 0 < n := by linarith
  have h1 : a / n < 1 := (div_lt_one hn0).2 (by linarith)
  unfold t1f
  exact div_nonneg (div_nonneg hb hn0.le) (by linarith)

theorem tb_t1_eq (a b n : ℝ) (hn : 3 ≤ n) :
    t1f a b n = b / (n - a) := by
  have hn0 : n ≠ 0 := by
    intro h
    linarith
  have h2 : 1 - a / n = (n - a) / n := by
    rw [sub_div, div_self hn0]
  unfold t1f
  rw [h2, div_div_div_cancel_right₀ hn0]

theorem tb_t1_mul (a b n : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 3 ≤ n) (ha3 : a < 3) :
    n * t1f a b n ≤ 3 * t1f a b 3 := by
  rw [tb_t1_eq a b n hn, tb_t1_eq a b 3 (le_refl 3)]
  have h1 : 0 < n - a := by linarith
  have h2 : 0 < 3 - a := by linarith
  have e1 : n * (b / (n - a)) = (n * b) / (n - a) := by ring
  have e2 : 3 * (b / (3 - a)) = (3 * b) / (3 - a) := by ring
  rw [e1, e2, div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 hn)]

theorem tb_t1_le (a b n : ℝ) (hb : 0 ≤ b) (hn : 3 ≤ n) (ha3 : a < 3) :
    t1f a b n ≤ t1f a b 3 := by
  rw [tb_t1_eq a b n hn, tb_t1_eq a b 3 (le_refl 3)]
  have h1 : 0 < n - a := by linarith
  have h2 : 0 < 3 - a := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg hb (sub_nonneg.2 hn)]

theorem tb_xf_nonneg (K n : ℝ) (hK : 0 ≤ K) (hn : 3 ≤ n) : 0 ≤ xf K n := by
  unfold xf
  apply div_nonneg hK
  apply le_of_lt
  apply mul_pos <;> linarith

theorem tb_xf_le (K n : ℝ) (hK : 0 ≤ K) (hn : 3 ≤ n) : xf K n ≤ xf K 3 := by
  unfold xf
  have h1 : 0 < 2 * n * (82 * n - 1 / 2) := by
    apply mul_pos <;> linarith
  have h2 : (0:ℝ) < 2 * 3 * (82 * 3 - 1 / 2) := by norm_num
  rw [div_le_div_iff₀ h1 h2]
  have h3 : 0 ≤ 2 * n * (82 * n - 1 / 2) - 2 * 3 * (82 * 3 - 1 / 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hn) (by linarith : (0:ℝ) ≤ 164 * n + 491)]
  nlinarith [mul_nonneg hK h3]

theorem tb_xf_mul (K n : ℝ) (hK : 0 ≤ K) (hn : 3 ≤ n) : n * xf K n ≤ 3 * xf K 3 := by
  unfold xf
  have h1 : 0 < 2 * n * (82 * n - 1 / 2) := by
    apply mul_pos <;> linarith
  have h2 : (0:ℝ) < 2 * 3 * (82 * 3 - 1 / 2) := by norm_num
  have e1 : n * (K / (2 * n * (82 * n - 1 / 2))) = (n * K) / (2 * n * (82 * n - 1 / 2)) := by
    ring
  have e2 : 3 * (K / (2 * 3 * (82 * 3 - 1 / 2))) = (3 * K) / (2 * 3 * (82 * 3 - 1 / 2)) := by
    ring
  rw [e1, e2, div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg (mul_nonneg hK (by linarith : (0:ℝ) ≤ n)) (by linarith : (0:ℝ) ≤ 82 * n - 246)]

theorem tb_t2_nonneg (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) : 0 ≤ x / (1 - x ^ 2) := by
  apply div_nonneg hx
  nlinarith [mul_nonneg hx (sub_nonneg.2 hx1.le)]

theorem tb_t2_mono (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    x / (1 - x ^ 2) ≤ y / (1 - y ^ 2) := by
  have hx1 : x < 1 := lt_of_le_of_lt hxy hy
  have hy0 : 0 ≤ y := le_trans hx hxy
  have h1 : 0 < 1 - x ^ 2 := by nlinarith [mul_nonneg hx (sub_nonneg.2 hx1.le)]
  have h2 : 0 < 1 - y ^ 2 := by nlinarith [mul_nonneg hy0 (sub_nonneg.2 hy.le)]
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg (sub_nonneg.2 hxy) (by nlinarith [mul_nonneg hx hy0] : (0:ℝ) ≤ 1 + x * y)]

theorem tb_t2_num (x y m : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) (hmx : m * x ≤ 3 * y) :
    m * (x / (1 - x ^ 2)) ≤ 3 * (y / (1 - y ^ 2)) := by
  have hx1 : x < 1 := lt_of_le_of_lt hxy hy
  have hy0 : 0 ≤ y := le_trans hx hxy
  have h1 : 0 < 1 - x ^ 2 := by nlinarith [mul_nonneg hx (sub_nonneg.2 hx1.le)]
  have h2 : 0 < 1 - y ^ 2 := by nlinarith [mul_nonneg hy0 (sub_nonneg.2 hy.le)]
  have h3 : 1 - y ^ 2 ≤ 1 - x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (add_nonneg hx hy0)]
  calc m * (x / (1 - x ^ 2)) = (m * x) / (1 - x ^ 2) := by ring
    _ ≤ (3 * y) / (1 - x ^ 2) := div_le_div_of_nonneg_right hmx h1.le
    _ ≤ (3 * y) / (1 - y ^ 2) := div_le_div_of_nonneg_left (by linarith) h2 h3
    _ = 3 * (y / (1 - y ^ 2)) := by ring

theorem tb_combine (p q P Q m : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hmp : m * p ≤ 3 * P) (hmq : m * q ≤ 3 * Q) (hpq : p * q ≤ P * Q) (hPQ : P * Q < 1) :
    82 * m * ((p + q) / (1 - p * q)) ≤ 246 * ((P + Q) / (1 - P * Q)) := by
  have hD : 0 < 1 - P * Q := by linarith
  have hDn : 0 < 1 - p * q := by linarith
  have hsum : m * (p + q) ≤ 3 * (P + Q) := by nlinarith
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hDn hD]
  nlinarith [mul_nonneg (sub_nonneg.2 hsum) hD.le, mul_nonneg (add_nonneg hP hQ) (sub_nonneg.2 hpq)]

theorem tb_mono (a b K n : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K) (hn : 3 ≤ n) (ha3 : a < 3)
    (hx3 : xf K 3 < 1) (h12 : t1f a b 3 * t2f K 3 < 1) :
    xf K n < 1 ∧ 0 ≤ t1f a b n ∧ 0 ≤ t2f K n ∧ t1f a b n * t2f K n < 1 ∧
      82 * n * tbf a b K n ≤ 246 * tbf a b K 3 := by
  have hn0 : 0 < n := by linarith
  have hxn : xf K n ≤ xf K 3 := tb_xf_le K n hK hn
  have hx0 : 0 ≤ xf K n := tb_xf_nonneg K n hK hn
  have hxn1 : xf K n < 1 := lt_of_le_of_lt hxn hx3
  have hp0 : 0 ≤ t1f a b n := tb_t1_nonneg a b n hb hn ha3
  have hP0 : 0 ≤ t1f a b 3 := tb_t1_nonneg a b 3 hb (le_refl 3) ha3
  have hq0 : 0 ≤ t2f K n := by
    unfold t2f
    exact tb_t2_nonneg (xf K n) hx0 hxn1
  have hQ0 : 0 ≤ t2f K 3 := by
    unfold t2f
    exact tb_t2_nonneg (xf K 3) (tb_xf_nonneg K 3 hK (le_refl 3)) hx3
  have hpP : t1f a b n ≤ t1f a b 3 := tb_t1_le a b n hb hn ha3
  have hmp : n * t1f a b n ≤ 3 * t1f a b 3 := tb_t1_mul a b n ha hb hn ha3
  have hqQ : t2f K n ≤ t2f K 3 := by
    unfold t2f
    exact tb_t2_mono (xf K n) (xf K 3) hx0 hxn hx3
  have hmq : n * t2f K n ≤ 3 * t2f K 3 := by
    unfold t2f
    exact tb_t2_num (xf K n) (xf K 3) n hx0 hxn hx3 (tb_xf_mul K n hK hn)
  have hprod : t1f a b n * t2f K n ≤ t1f a b 3 * t2f K 3 :=
    mul_le_mul hpP hqQ hq0 hP0
  refine ⟨hxn1, hp0, hq0, lt_of_le_of_lt hprod h12, ?_⟩
  unfold tbf
  exact tb_combine (t1f a b n) (t2f K n) (t1f a b 3) (t2f K 3) n hP0 hQ0 hmp hmq hprod h12

end

end PositiveSplitting.Stages
