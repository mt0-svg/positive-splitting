/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.K3.Family
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# The regular root of the leading system and the root curve (Lemma 9.3, Proposition 9.4 step (1))

Lemma 9.3 and step (1) of the proof of Proposition 9.4 of the paper, for `0 < r`, `2 r < q` (real numbers):

* `G2_e0`, `G3_e0`: the leading system `G(Y, W, 0)`, `G2_0 = -P Y + q^2 W`,
  `G3_0 = q/6 + A Y^2 + B Y W + C W^2`.
* `k2_eq`: `A + B p + C p^2 = k2 = (32/3) r^2 (q - 2 r)^3 / q^2`, `p = P / q^2`.
* `root2`, `root3`: `X0 = (Y0, W0) = (i η, i p η)`, `η = √(k0 / k2)`, `k0 = q/6`, is a zero.
* `dt_eq`: the Jacobian determinant `det D_X G(X0, 0) = -2 q^2 k2 Y0 ≠ 0`.
* `exists_root_curve`: the implicit function theorem of Mathlib
  (`HasStrictFDerivAt.implicitFunctionOfProdDomain`) applied to
  `F(e, u) = G(X0 + D⁻¹ u, e)`, whose partial derivative in `u` at `(0, 0)` is the identity: a
  curve `X(e)` of zeros of `G(·, e)` for `e` near `0` in `ℂ`, with `X(e) → X0`.
-/

namespace PositiveSplitting.K3

open Filter Topology Complex

noncomputable section

/-- `P = q^2 - 8 q r + 8 r^2`. -/
def cP (q r : ℂ) : ℂ := q ^ 2 - 8 * q * r + 8 * r ^ 2

/-- The coefficient of `Y^2` in `G3(Y, W, 0)`. -/
def cA (q r : ℂ) : ℂ := 2 / 3 * q ^ 3 - 8 * q ^ 2 * r + 32 * q * r ^ 2 - 32 * r ^ 3

/-- The coefficient of `Y W` in `G3(Y, W, 0)`. -/
def cB (q r : ℂ) : ℂ := -4 / 3 * q ^ 3 + 8 * q ^ 2 * r - 32 / 3 * r ^ 3

/-- The coefficient of `W^2` in `G3(Y, W, 0)`. -/
def cC (q : ℂ) : ℂ := 2 / 3 * q ^ 3

theorem G2_e0 (q r Y W : ℂ) : G2 q r Y W 0 = -cP q r * Y + q ^ 2 * W := by
  simp only [G2, cP]; ring

theorem G3_e0 (q r Y W : ℂ) :
    G3 q r Y W 0 = q / 6 + cA q r * Y ^ 2 + cB q r * Y * W + cC q * W ^ 2 := by
  simp only [G3, cA, cB, cC]; ring

/-- `k2 = (32/3) r^2 (q - 2 r)^3 / q^2 = 8 q^3 I(r/q)`. -/
def k2 (q r : ℝ) : ℝ := 32 / 3 * r ^ 2 * (q - 2 * r) ^ 3 / q ^ 2

/-- `p = P / q^2 = 1 - 8 α + 8 α^2`, `α = r/q`. -/
def pp (q r : ℝ) : ℝ := (q ^ 2 - 8 * q * r + 8 * r ^ 2) / q ^ 2

/-- `η = √(k0 / k2)`, `k0 = q/6`. -/
def eta (q r : ℝ) : ℝ := Real.sqrt (q / 6 / k2 q r)

/-- `Y0 = i η`. -/
def Y0 (q r : ℝ) : ℂ := I * (eta q r : ℂ)

/-- `W0 = i p η`. -/
def W0 (q r : ℝ) : ℂ := I * ((pp q r * eta q r : ℝ) : ℂ)

section design

variable {q r : ℝ} (hr : 0 < r) (hq : 2 * r < q)
include hr hq

theorem q_pos : 0 < q := by linarith

theorem k2_pos : 0 < k2 q r := by
  have h1 : 0 < q - 2 * r := by linarith
  have h2 : 0 < q := q_pos hr hq
  unfold k2
  positivity

theorem eta_pos : 0 < eta q r :=
  Real.sqrt_pos.2 (div_pos (by linarith [q_pos hr hq]) (k2_pos hr hq))

theorem eta_sq : eta q r ^ 2 * k2 q r = q / 6 := by
  have hk := k2_pos hr hq
  rw [eta, Real.sq_sqrt (div_pos (by linarith [q_pos hr hq]) hk).le]
  field_simp

theorem k2_eq : cA q r + cB q r * (pp q r : ℂ) + cC q * (pp q r : ℂ) ^ 2 = (k2 q r : ℂ) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (q_pos hr hq).ne'
  simp only [cA, cB, cC, pp, k2]
  push_cast
  field_simp
  ring

omit hr hq in
theorem W0_eq : W0 q r = (pp q r : ℂ) * Y0 q r := by
  simp only [W0, Y0]; push_cast; ring

theorem root2 : -cP q r * Y0 q r + (q : ℂ) ^ 2 * W0 q r = 0 := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (q_pos hr hq).ne'
  rw [W0_eq]
  simp only [cP, pp]
  push_cast
  field_simp
  ring

theorem root3 : (q : ℂ) / 6 + cA q r * Y0 q r ^ 2 + cB q r * Y0 q r * W0 q r +
    cC q * W0 q r ^ 2 = 0 := by
  have hk := k2_eq hr hq
  have he : ((eta q r : ℂ)) ^ 2 * (k2 q r : ℂ) = (q : ℂ) / 6 := by exact_mod_cast eta_sq hr hq
  rw [W0_eq, Y0]
  linear_combination (I ^ 2 * (eta q r : ℂ) ^ 2) * hk + ((eta q r : ℂ) ^ 2 * (k2 q r : ℂ)) * I_sq -
    he

/-- `∂ G3_0 / ∂ Y` at `X0`. -/
def d21 (q r : ℝ) : ℂ := 2 * cA q r * Y0 q r + cB q r * W0 q r

/-- `∂ G3_0 / ∂ W` at `X0`. -/
def d22 (q r : ℝ) : ℂ := cB q r * Y0 q r + 2 * cC q * W0 q r

omit hr hq in
/-- `det D_X G(X0, 0)`. -/
def dt (q r : ℝ) : ℂ := -cP q r * d22 q r - (q : ℂ) ^ 2 * d21 q r

theorem dt_eq : dt q r = -2 * (q : ℂ) ^ 2 * (k2 q r : ℂ) * Y0 q r := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (q_pos hr hq).ne'
  have hk := k2_eq hr hq
  have hP : cP q r = (q : ℂ) ^ 2 * (pp q r : ℂ) := by
    simp only [cP, pp]; push_cast; field_simp
  rw [dt, d21, d22, W0_eq, hP]
  linear_combination (-2 * (q : ℂ) ^ 2 * Y0 q r) * hk

theorem dt_ne : dt q r ≠ 0 := by
  rw [dt_eq hr hq]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (q_pos hr hq).ne'
  have hk0 : (k2 q r : ℂ) ≠ 0 := by exact_mod_cast (k2_pos hr hq).ne'
  have hY : Y0 q r ≠ 0 := by
    rw [Y0]
    exact mul_ne_zero I_ne_zero (by exact_mod_cast (eta_pos hr hq).ne')
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq0)) hk0) hY

end design

/-- `D_X G(X0, 0)⁻¹ u`. -/
def Dinv (q r : ℝ) (u : ℂ × ℂ) : ℂ × ℂ :=
  ((d22 q r * u.1 - (q : ℂ) ^ 2 * u.2) / dt q r, (-d21 q r * u.1 - cP q r * u.2) / dt q r)

theorem Dinv_spec {q r : ℝ} (hr : 0 < r) (hq : 2 * r < q) (u : ℂ × ℂ) :
    -cP q r * (Dinv q r u).1 + (q : ℂ) ^ 2 * (Dinv q r u).2 = u.1 ∧
      d21 q r * (Dinv q r u).1 + d22 q r * (Dinv q r u).2 = u.2 := by
  have h := dt_ne hr hq
  simp only [Dinv]
  constructor
  · field_simp
    rw [dt]; ring
  · field_simp
    rw [dt]; ring

theorem continuous_Dinv (q r : ℝ) : Continuous (Dinv q r) := by
  unfold Dinv
  fun_prop

/-- `F(e, u) = G(X0 + D⁻¹ u, e)`. -/
def Fk (q r : ℝ) (v : ℂ × (ℂ × ℂ)) : ℂ × ℂ :=
  (G2 q r (Y0 q r + (Dinv q r v.2).1) (W0 q r + (Dinv q r v.2).2) v.1,
    G3 q r (Y0 q r + (Dinv q r v.2).1) (W0 q r + (Dinv q r v.2).2) v.1)

theorem contDiff_Fk (q r : ℝ) : ContDiff ℂ ⊤ (Fk q r) := by
  unfold Fk Dinv G2 G3
  fun_prop

theorem Fk_zero {q r : ℝ} (hr : 0 < r) (hq : 2 * r < q) : Fk q r 0 = 0 := by
  have h0 : Dinv q r 0 = 0 := by simp [Dinv]
  simp only [Fk, Prod.snd_zero, Prod.fst_zero, h0, add_zero, G2_e0, G3_e0, root2 hr hq,
    root3 hr hq, Prod.mk_zero_zero]

theorem Fk_line {q r : ℝ} (hr : 0 < r) (hq : 2 * r < q) (h : ℂ × ℂ) :
    HasDerivAt (fun t : ℂ => Fk q r (t • ((0 : ℂ), h))) h 0 := by
  set v := Dinv q r h with hv
  set Qh := cA q r * v.1 ^ 2 + cB q r * v.1 * v.2 + cC q * v.2 ^ 2 with hQh
  obtain ⟨s1, s2⟩ := Dinv_spec hr hq h
  simp only [d21, d22] at s2
  have hlin : ∀ t : ℂ, Dinv q r (t • h) = (t * v.1, t * v.2) := by
    intro t
    simp only [hv, Dinv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.mk.injEq]
    constructor <;> ring
  have e : (fun t : ℂ => Fk q r (t • ((0 : ℂ), h))) =
      fun t => (t * h.1, t * h.2 + t ^ 2 * Qh) := by
    funext t
    have r2 := root2 hr hq
    have r3 := root3 hr hq
    simp only [Fk, Prod.smul_mk, smul_zero, hlin, G2_e0, G3_e0, Prod.mk.injEq]
    constructor
    · linear_combination r2 + t * s1
    · linear_combination r3 + t * s2
  rw [e]
  have h1 : HasDerivAt (fun t : ℂ => t * h.1) h.1 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).mul_const h.1
  have h2 : HasDerivAt (fun t : ℂ => t * h.2 + t ^ 2 * Qh) h.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const h.2).fun_add
      ((hasDerivAt_pow 2 (0 : ℂ)).mul_const Qh)
  exact h1.prodMk h2

/-- Proposition 9.4 step (1): a curve of zeros of `G(·, e)` through `X0`. -/
theorem exists_root_curve {q r : ℝ} (hr : 0 < r) (hq : 2 * r < q) :
    ∃ X : ℂ → ℂ × ℂ, Tendsto X (𝓝 0) (𝓝 (Y0 q r, W0 q r)) ∧
      ∀ᶠ e in 𝓝 (0 : ℂ), G2 q r (X e).1 (X e).2 e = 0 ∧ G3 q r (X e).1 (X e).2 e = 0 := by
  have hs := ((contDiff_Fk q r).contDiffAt (x := 0)).hasStrictFDerivAt (by simp)
  have hinv : ((fderiv ℂ (Fk q r) 0) ∘L
      ContinuousLinearMap.inr ℂ ℂ (ℂ × ℂ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℂ (ℂ × ℂ), ?_⟩
    refine ContinuousLinearMap.ext fun u => ?_
    have hF := ((contDiff_Fk q r).differentiable (by simp) 0).hasFDerivAt
    have h1 := hF.comp_hasDerivAt_of_eq (0 : ℂ)
      (((hasDerivAt_id (0 : ℂ)).smul_const (((0 : ℂ), u))).congr_deriv (one_smul ℂ _))
      (by simp)
    have h2 := Fk_line hr hq u
    have h := h1.unique h2
    simpa using h.symm
  set ψ := hs.implicitFunctionOfProdDomain hinv with hψ
  have hT : Tendsto ψ (𝓝 0) (𝓝 0) := by
    simpa using hs.tendsto_implicitFunctionOfProdDomain hinv
  have hE : ∀ᶠ e in 𝓝 (0 : ℂ), Fk q r (e, ψ e) = 0 := by
    have := hs.eventually_apply_implicitFunctionOfProdDomain hinv
    simpa [Fk_zero hr hq] using this
  refine ⟨fun e => (Y0 q r + (Dinv q r (ψ e)).1, W0 q r + (Dinv q r (ψ e)).2), ?_, ?_⟩
  · have hc : Continuous fun u : ℂ × ℂ => (Y0 q r + (Dinv q r u).1, W0 q r + (Dinv q r u).2) :=
      (continuous_const.add (continuous_Dinv q r).fst).prodMk
        (continuous_const.add (continuous_Dinv q r).snd)
    have h0 : (Y0 q r + (Dinv q r 0).1, W0 q r + (Dinv q r 0).2) = (Y0 q r, W0 q r) := by
      simp [Dinv]
    have := (hc.tendsto 0).comp hT
    rw [h0] at this
    exact this
  · filter_upwards [hE] with e he
    simp only [Fk, Prod.mk_eq_zero] at he
    exact he

end

end PositiveSplitting.K3
