/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.Filt
public import Mathlib.Algebra.Algebra.Bilinear

@[expose] public section

/-!
# The adjoint action and `Ad = e^{ad}`

`ad u = [u, ·]` as a `ℂ`-linear endomorphism. For `u` in the step `1` of a filtration
`𝓕 : NilFil A M`, `ad u` raises the step by one (`NilFil.ad_pow_mem`), and conjugation by
`nexp M u` is the exponential of `ad u` (`NilFil.nexp_mul_mul_nexp_neg`).
-/

namespace PositiveSplitting.UN

open Finset

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- `ad u = [u, ·]`. -/
noncomputable def ad (u : A) : Module.End ℂ A := LinearMap.mulLeft ℂ u - LinearMap.mulRight ℂ u

theorem ad_apply (u v : A) : ad u v = u * v - v * u := by
  simp [ad]

theorem commute_mulLeft_mulRight (u : A) :
    Commute (LinearMap.mulLeft ℂ u) (LinearMap.mulRight ℂ u) :=
  LinearMap.commute_mulLeft_right u u

theorem nexp_mulRight_apply (M : ℕ) (b w : A) :
    nexp M (LinearMap.mulRight ℂ b) w = w * nexp M b := by
  simp [nexp, LinearMap.sum_apply, LinearMap.pow_mulRight, mul_sum]

theorem nexp_mulLeft (M : ℕ) (b : A) :
    nexp M (LinearMap.mulLeft ℂ b) = LinearMap.mulLeft ℂ (nexp M b) := by
  rw [show LinearMap.mulLeft ℂ b = Algebra.lmul ℂ A b from rfl,
    show LinearMap.mulLeft ℂ (nexp M b) = Algebra.lmul ℂ A (nexp M b) from rfl]
  exact (map_nexp _ M b).symm

namespace NilFil

variable {M : ℕ} (𝓕 : NilFil A M)

theorem ad_pow_mem {u : A} (hu : u ∈ 𝓕.F 1) {d : ℕ} {w : A} (hw : w ∈ 𝓕.F d) (n : ℕ) :
    (ad u ^ n) w ∈ 𝓕.F (d + n) := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ad_apply, ← add_assoc]
    exact 𝓕.lie_mem hu ih

theorem ad_pow_eq_zero {u : A} (hu : u ∈ 𝓕.F 1) : ad u ^ M = 0 := by
  ext w
  have h := 𝓕.ad_pow_mem hu (𝓕.mem_zero w) M
  rw [zero_add] at h
  simp [𝓕.eq_zero h]

/-- Conjugation by `nexp M u` is the exponential of `ad u`. -/
theorem nexp_mul_mul_nexp_neg {u : A} (hu : u ∈ 𝓕.F 1) (w : A) :
    nexp M u * w * nexp M (-u) = nexp M (ad u) w := by
  have hc : Commute (LinearMap.mulLeft ℂ u) (-LinearMap.mulRight ℂ u) :=
    (commute_mulLeft_mulRight u).neg_right
  have hL : (LinearMap.mulLeft ℂ u : Module.End ℂ A) ^ M = 0 := by
    rw [LinearMap.pow_mulLeft, 𝓕.pow_eq_zero hu]; ext; simp
  have hneg : -LinearMap.mulRight ℂ u = LinearMap.mulRight ℂ (-u) := by ext; simp
  have hR : (-LinearMap.mulRight ℂ u : Module.End ℂ A) ^ M = 0 := by
    rw [hneg, LinearMap.pow_mulRight, 𝓕.pow_eq_zero (neg_mem hu)]; ext; simp
  have hLR : (LinearMap.mulLeft ℂ u + -LinearMap.mulRight ℂ u : Module.End ℂ A) ^ M = 0 := by
    rw [← sub_eq_add_neg]; exact 𝓕.ad_pow_eq_zero hu
  have h := nexp_add_of_commute hL hR hLR hc
  rw [← sub_eq_add_neg] at h
  change nexp M u * w * nexp M (-u) = nexp M (LinearMap.mulLeft ℂ u - LinearMap.mulRight ℂ u) w
  rw [h, Module.End.mul_apply, hneg, nexp_mulRight_apply, nexp_mulLeft, LinearMap.mulLeft_apply,
    mul_assoc]

theorem nexp_ad_apply (u w : A) :
    nexp M (ad u) w = ∑ n ∈ range M, ((n.factorial : ℂ)⁻¹) • (ad u ^ n) w := by
  simp [nexp, LinearMap.sum_apply]

end NilFil

end PositiveSplitting.UN
