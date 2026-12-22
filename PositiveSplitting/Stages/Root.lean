/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Cert
public import PositiveSplitting.Stages.Contract
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The root of the scaled system (Section 7 of the paper, step 4)

`exists_root`: for every `0 ≤ e ≤ 1/3` the system `G2 = G3 = 0` has a root `(Y, W)` in the polydisc
of radius `rad` around `Xh = (i yh, i wh)`. The map `Φ(X) = X - A G(X, e)` moves `Xh` by at most
`rad / 2` and is a 1/2-contraction on the polydisc (certificate `Stages.Cert`); its fixed point is
a zero of `A G`, hence of `G` since `det A ≠ 0`.
-/

namespace PositiveSplitting.Stages

open Complex Finset Cert

noncomputable section

/-- The modulus of a coefficient of the certificate is at most its bound `cu`. -/
theorem norm_coef_le (i : Fin 2) (k : Fin 10) (j : Fin 5) :
    ‖((cre i k j : ℂ) + (cim i k j : ℂ) * I)‖ ≤ (cu i k j : ℝ) := by
  obtain ⟨h0, h1⟩ := coef_bounds i k j
  have h0' : (0 : ℝ) ≤ (cu i k j : ℝ) := by exact_mod_cast h0
  have h1' : (cre i k j : ℝ) ^ 2 + (cim i k j : ℝ) ^ 2 ≤ (cu i k j : ℝ) ^ 2 := by exact_mod_cast h1
  rw [← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast (cim i k j), Complex.norm_def,
    Complex.normSq_add_mul_I, Real.sqrt_le_iff]
  exact ⟨h0', h1'⟩

/-- A coefficient polynomial of the certificate on `0 ≤ e ≤ 1/3`. -/
theorem norm_hc_le (i : Fin 2) (k : Fin 10) (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1 / 3) :
    ‖hc i k e‖ ≤ ∑ j : Fin 5, (cu i k j : ℝ) * (1 / 3) ^ (j : ℕ) := by
  unfold hc
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he]
  exact mul_le_mul (norm_coef_le i k j) (pow_le_pow_left₀ he he' _) (by positivity)
    ((norm_nonneg _).trans (norm_coef_le i k j))

/-- Row `i` of the certificate, as a function of `η`. -/
def rowR (i : Fin 2) (e : ℂ) (y1 y2 : ℂ) : ℂ := ∑ k : Fin 10, hc i k e * y1 ^ ea k * y2 ^ eb k

theorem rowR_zero (i : Fin 2) (e : ℂ) : rowR i e 0 0 = hc i 0 e := by
  simp [rowR, Fin.sum_univ_succ, ea, eb]

theorem rowR_lip (i : Fin 2) (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1 / 3) (y1 y2 z1 z2 : ℂ)
    (hy1 : ‖y1‖ ≤ rad) (hy2 : ‖y2‖ ≤ rad) (hz1 : ‖z1‖ ≤ rad) (hz2 : ‖z2‖ ≤ rad) :
    ‖rowR i e y1 y2 - rowR i e z1 z2‖ ≤ 1 / 2 * max ‖y1 - z1‖ ‖y2 - z2‖ := by
  set M := max ‖y1 - z1‖ ‖y2 - z2‖
  have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
  have hlip : ∑ k : Fin 10, ((ea k + eb k : ℕ) : ℝ) * (rad : ℝ) ^ (ea k + eb k - 1) *
      ∑ j : Fin 5, (cu i k j : ℝ) * (1 / 3) ^ (j : ℕ) ≤ 1 / 2 := by
    have := lip_bound i
    have h := (Rat.cast_le (K := ℝ)).2 this
    push_cast at h ⊢
    exact h
  unfold rowR
  rw [← sum_sub_distrib]
  calc ‖∑ k : Fin 10, (hc i k e * y1 ^ ea k * y2 ^ eb k - hc i k e * z1 ^ ea k * z2 ^ eb k)‖
      ≤ ∑ k : Fin 10, ‖hc i k e * y1 ^ ea k * y2 ^ eb k - hc i k e * z1 ^ ea k * z2 ^ eb k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k : Fin 10, (∑ j : Fin 5, (cu i k j : ℝ) * (1 / 3) ^ (j : ℕ)) *
          (((ea k + eb k : ℕ) : ℝ) * (rad : ℝ) ^ (ea k + eb k - 1) * M) := by
        refine sum_le_sum fun k _ => ?_
        rw [show hc i k e * y1 ^ ea k * y2 ^ eb k - hc i k e * z1 ^ ea k * z2 ^ eb k =
          hc i k e * (y1 ^ ea k * y2 ^ eb k - z1 ^ ea k * z2 ^ eb k) by ring, norm_mul]
        have h := mono_lip (ea k) (eb k) rad y1 y2 z1 z2 hy1 hy2 hz1 hz2
        push_cast
        exact mul_le_mul (norm_hc_le i k e he he') h (norm_nonneg _)
          (sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast (coef_bounds i k j).1)
            (by positivity))
    _ = (∑ k : Fin 10, ((ea k + eb k : ℕ) : ℝ) * (rad : ℝ) ^ (ea k + eb k - 1) *
          ∑ j : Fin 5, (cu i k j : ℝ) * (1 / 3) ^ (j : ℕ)) * M := by
        rw [sum_mul]
        refine sum_congr rfl fun k _ => ?_
        ring
    _ ≤ 1 / 2 * M := mul_le_mul_of_nonneg_right hlip hM

/-- `det A`, a nonzero number. -/
theorem det_ne_zero : Ac 0 0 * Ac 1 1 - Ac 0 1 * Ac 1 0 ≠ 0 := by
  rw [det_eq]
  intro h
  have := congrArg Complex.im h
  norm_num at this

/-- The root, with its distance to `Xh` bounded by any `r` with `‖A G(Xh, e)‖ ≤ r/2`: the fixed point
`X` of the 1/2-contraction `Φ` has `‖X - Xh‖ ≤ ‖Φ X - Φ Xh‖ + ‖Φ Xh - Xh‖ ≤ ‖X - Xh‖/2 + r/2`. -/
theorem exists_root_near (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1 / 3) :
    ∃ Y W : ℂ, ‖Y - I * (yh : ℂ)‖ ≤ (rad : ℝ) ∧ ‖W - I * (wh : ℂ)‖ ≤ (rad : ℝ) ∧
      (∀ r : ℝ, ‖hc 0 0 e‖ ≤ r / 2 → ‖hc 1 0 e‖ ≤ r / 2 →
        ‖Y - I * (yh : ℂ)‖ ≤ r ∧ ‖W - I * (wh : ℂ)‖ ≤ r) ∧
      G2 Y W e = 0 ∧ G3 Y W e = 0 := by
  have hrad : (0 : ℝ) ≤ (rad : ℝ) := by
    have : (0 : ℚ) ≤ rad := by rw [rad]; norm_num
    exact_mod_cast this
  let F : ℂ × ℂ → ℂ × ℂ := fun X =>
    (Ac 0 0 * G2 X.1 X.2 e + Ac 0 1 * G3 X.1 X.2 e, Ac 1 0 * G2 X.1 X.2 e + Ac 1 1 * G3 X.1 X.2 e)
  let Φ : ℂ × ℂ → ℂ × ℂ := fun X => X - F X
  -- `Φ (Xh + η) = Xh - R(η)`
  have hΦ : ∀ X : ℂ × ℂ, Φ X = ((I * (yh : ℂ), I * (wh : ℂ)) : ℂ × ℂ) -
      (rowR 0 e (X.1 - I * yh) (X.2 - I * wh), rowR 1 e (X.1 - I * yh) (X.2 - I * wh)) := by
    intro X
    have h0 := row0_id (X.1 - I * yh) (X.2 - I * wh) e
    have h1 := row1_id (X.1 - I * yh) (X.2 - I * wh) e
    rw [show I * (yh : ℂ) + (X.1 - I * yh) = X.1 by ring,
      show I * (wh : ℂ) + (X.2 - I * wh) = X.2 by ring] at h0 h1
    refine Prod.ext ?_ ?_
    · simp only [Φ, F, rowR, Prod.fst_sub]
      linear_combination -h0
    · simp only [Φ, F, rowR, Prod.snd_sub]
      linear_combination -h1
  have hball : ∀ X ∈ Metric.closedBall ((I * (yh : ℂ), I * (wh : ℂ)) : ℂ × ℂ) rad,
      ‖X.1 - I * yh‖ ≤ rad ∧ ‖X.2 - I * wh‖ ≤ rad := by
    intro X hX
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def] at hX
    exact ⟨(le_max_left _ _).trans hX, (le_max_right _ _).trans hX⟩
  have hcX : Φ ((I * (yh : ℂ), I * (wh : ℂ)) : ℂ × ℂ) - ((I * (yh : ℂ), I * (wh : ℂ)) : ℂ × ℂ) =
      -((hc 0 0 e, hc 1 0 e) : ℂ × ℂ) := by
    rw [hΦ]
    simp [rowR_zero]
  have h0 : ‖Φ ((I * (yh : ℂ), I * (wh : ℂ)) : ℂ × ℂ) - ((I * (yh : ℂ), I * (wh : ℂ)) : ℂ × ℂ)‖
      ≤ rad / 2 := by
    rw [hcX, norm_neg, Prod.norm_mk]
    refine max_le ?_ ?_
    · refine (norm_hc_le 0 0 e he he').trans ?_
      have := const_bound 0
      have h := (Rat.cast_le (K := ℝ)).2 this
      push_cast at h ⊢
      exact h
    · refine (norm_hc_le 1 0 e he he').trans ?_
      have := const_bound 1
      have h := (Rat.cast_le (K := ℝ)).2 this
      push_cast at h ⊢
      exact h
  have hL : ∀ x ∈ Metric.closedBall ((I * (yh : ℂ), I * (wh : ℂ)) : ℂ × ℂ) rad,
      ∀ y ∈ Metric.closedBall ((I * (yh : ℂ), I * (wh : ℂ)) : ℂ × ℂ) rad,
      ‖Φ x - Φ y‖ ≤ (1 / 2) * ‖x - y‖ := by
    intro x hx y hy
    obtain ⟨hx1, hx2⟩ := hball x hx
    obtain ⟨hy1, hy2⟩ := hball y hy
    have k0 := rowR_lip 0 e he he' _ _ _ _ hx1 hx2 hy1 hy2
    have k1 := rowR_lip 1 e he he' _ _ _ _ hx1 hx2 hy1 hy2
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at k0 k1
    rw [hΦ, hΦ, sub_sub_sub_cancel_left, Prod.norm_def, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub]
    rw [norm_sub_rev, norm_sub_rev (rowR 1 e _ _)]
    exact max_le k0 k1
  obtain ⟨X, hX, hfix⟩ := exists_fixed_closedBall Φ _ rad hrad h0 hL
  obtain ⟨hX1, hX2⟩ := hball X hX
  -- `A G(X) = 0`, hence `G(X) = 0`
  have hF : F X = 0 := by
    have : X - F X = X := hfix
    simpa using this
  have hF1 : Ac 0 0 * G2 X.1 X.2 e + Ac 0 1 * G3 X.1 X.2 e = 0 := congrArg Prod.fst hF
  have hF2 : Ac 1 0 * G2 X.1 X.2 e + Ac 1 1 * G3 X.1 X.2 e = 0 := congrArg Prod.snd hF
  have hdet := det_ne_zero
  have hnear : ∀ r : ℝ, ‖hc 0 0 e‖ ≤ r / 2 → ‖hc 1 0 e‖ ≤ r / 2 →
      ‖X.1 - I * (yh : ℂ)‖ ≤ r ∧ ‖X.2 - I * (wh : ℂ)‖ ≤ r := by
    intro r hr0 hr1
    set Xh : ℂ × ℂ := (I * (yh : ℂ), I * (wh : ℂ)) with hXh
    have hXhb : Xh ∈ Metric.closedBall Xh rad := Metric.mem_closedBall_self hrad
    have hd : ‖Φ Xh - Xh‖ ≤ r / 2 := by
      rw [hcX, norm_neg, Prod.norm_mk]
      exact max_le hr0 hr1
    have hstep : ‖X - Xh‖ ≤ (1 / 2) * ‖X - Xh‖ + r / 2 :=
      calc ‖X - Xh‖ = ‖(Φ X - Φ Xh) + (Φ Xh - Xh)‖ := by rw [hfix]; congr 1; abel
        _ ≤ ‖Φ X - Φ Xh‖ + ‖Φ Xh - Xh‖ := norm_add_le _ _
        _ ≤ (1 / 2) * ‖X - Xh‖ + r / 2 := add_le_add (hL X hX Xh hXhb) hd
    have hXr : ‖X - Xh‖ ≤ r := by linarith
    rw [Prod.norm_def] at hXr
    exact ⟨(le_max_left _ _).trans hXr, (le_max_right _ _).trans hXr⟩
  refine ⟨X.1, X.2, hX1, hX2, hnear, ?_, ?_⟩
  · have : (Ac 0 0 * Ac 1 1 - Ac 0 1 * Ac 1 0) * G2 X.1 X.2 e = 0 := by
      linear_combination Ac 1 1 * hF1 - Ac 0 1 * hF2
    exact (mul_eq_zero.1 this).resolve_left hdet
  · have : (Ac 0 0 * Ac 1 1 - Ac 0 1 * Ac 1 0) * G3 X.1 X.2 e = 0 := by
      linear_combination Ac 0 0 * hF2 - Ac 1 0 * hF1
    exact (mul_eq_zero.1 this).resolve_left hdet

theorem exists_root (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1 / 3) :
    ∃ Y W : ℂ, ‖Y - I * (yh : ℂ)‖ ≤ (rad : ℝ) ∧ ‖W - I * (wh : ℂ)‖ ≤ (rad : ℝ) ∧
      G2 Y W e = 0 ∧ G3 Y W e = 0 := by
  obtain ⟨Y, W, hY, hW, -, h2, h3⟩ := exists_root_near e he he'
  exact ⟨Y, W, hY, hW, h2, h3⟩

/-- `norm_hc_le` on `0 ≤ e ≤ emax`. -/
theorem norm_hc_le_gen (i : Fin 2) (k : Fin 10) (e emax : ℝ) (he : 0 ≤ e) (he' : e ≤ emax) :
    ‖hc i k e‖ ≤ ∑ j : Fin 5, (cu i k j : ℝ) * emax ^ (j : ℕ) := by
  unfold hc
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he]
  exact mul_le_mul (norm_coef_le i k j) (pow_le_pow_left₀ he he' _) (by positivity)
    ((norm_nonneg _).trans (norm_coef_le i k j))

end

end PositiveSplitting.Stages
