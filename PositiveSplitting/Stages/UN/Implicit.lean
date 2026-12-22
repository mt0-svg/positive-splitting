/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.DerivG
public import PositiveSplitting.Stages.UN.Smooth
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# The implicit function step (Section 8 of the paper)

Route choice D4: no coordinate block. `π` is a continuous projection of `TA k N` onto `I_Z`, and
`R` a right inverse of `π ∘ D_w Φ(0, 0, w0)`, which is onto `I_Z` because `D_w Φ(0, 0, w0)` reaches
`V(Q) ⊇ I_Z` (`exists_dPhi_eq`). The implicit function theorem on the product domain, applied to
`f((T, λ), u) = π Φ(T, λ, w0 + R u)`, gives values `w(T, λ)` near `w0` with `π Φ = 0`; for
`T, λ ≠ 0`, `Φ ∈ I_Z`, so `Φ = 0` and `G(T, λ, w) = exp(cY)` (`exists_family`).
-/

namespace PositiveSplitting.UN

open Filter Topology Finset

variable {k N : ℕ}

theorem nlog_one {A : Type*} [Ring A] [Algebra ℂ A] (M : ℕ) : nlog M (1 : A) = 0 := by
  rw [nlog]
  refine sum_eq_zero fun n _ => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [sub_self, zero_pow hn.ne', smul_zero]

theorem norm_cen_le (hk : k ≠ 0) (u : Fin k → ℂ) (j : Fin k) : ‖cen u j‖ ≤ 2 * ‖u‖ := by
  have h1 : ‖u j‖ ≤ ‖u‖ := norm_le_pi_norm u j
  have h2 : ‖∑ i, u i‖ ≤ k * ‖u‖ := by
    calc ‖∑ i, u i‖ ≤ ∑ i, ‖u i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin k, ‖u‖ := sum_le_sum fun i _ => norm_le_pi_norm u i
      _ = k * ‖u‖ := by simp
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have h3 : ‖(k : ℂ)⁻¹ * ∑ i, u i‖ ≤ ‖u‖ := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (k : ℝ)⁻¹ * ‖∑ i, u i‖ ≤ (k : ℝ)⁻¹ * (k * ‖u‖) := by gcongr
      _ = ‖u‖ := by field_simp
  calc ‖cen u j‖ ≤ ‖u j‖ + ‖(k : ℂ)⁻¹ * ∑ i, u i‖ := norm_sub_le _ _
    _ ≤ ‖u‖ + ‖u‖ := add_le_add h1 h3
    _ = 2 * ‖u‖ := by ring

theorem bigG_mul_sub_one_mem (C : NullCell k N) {K : ℕ} (μ : Fin K → ℕ) (c T s : ℂ)
    (w : Fin K → Fin k → ℂ) :
    bigG C μ T s w * texp k N (-c • ysum k N) - 1 ∈ tfil k N 1 := by
  rw [bigG_mul_eq]
  refine prod_texp_sub_one_mem' _ fun x hx => ?_
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 h
    exact gex_mem_tfil C μ T s w p
  · rw [List.mem_singleton] at h
    subst h
    exact smul_ysum_mem_tfil _

section

variable (C : NullCell k N) {K : ℕ} (μ : Fin K → ℕ) (c : ℂ) (w0 : Fin K → Fin k → ℂ)

/-- `D_w Φ(0, 0, w0)`. -/
noncomputable def dPhi : (Fin K → Fin k → ℂ) →L[ℂ] TA k N :=
  fderiv ℂ (fun w => phi C μ c 0 0 w) w0

theorem hasFDerivAt_phi0 : HasFDerivAt (fun w => phi C μ c 0 0 w) (dPhi C μ c w0) w0 := by
  have hc : ContDiff ℂ ⊤ (fun w : Fin K → Fin k → ℂ => ((((0 : ℂ), (0 : ℂ)) : ℂ × ℂ), w)) :=
    contDiff_const.prodMk contDiff_id
  have hd := (contDiff_phi C μ c).comp hc
  have e : (fun w => phi C μ c 0 0 w) =
      (fun p : (ℂ × ℂ) × (Fin K → Fin k → ℂ) => phi C μ c p.1.1 p.1.2 p.2) ∘
        (fun w : Fin K → Fin k → ℂ => ((((0 : ℂ), (0 : ℂ)) : ℂ × ℂ), w)) := rfl
  rw [dPhi, e]
  exact (hd.differentiable (by simp) w0).hasFDerivAt

theorem dPhi_eq (hk : k ≠ 0) (hN : 1 ≤ N)
    (hQ : rprod k N (List.ofFn fun p => ((μ p, w0 p) : Piece k)) = texp k N (c • ysum k N))
    (δ : Fin K → Fin k → ℂ) (v : TA k N)
    (hδ : HasDerivAt (fun t : ℂ => rprod k N (List.ofFn fun p => ((μ p, w0 p + t • δ p) : Piece k)))
      (v * rprod k N (List.ofFn fun p => ((μ p, w0 p) : Piece k))) 0) :
    dPhi C μ c w0 δ = v := by
  have h1 := hasDerivAt_phi_line C hk hN μ c w0 δ v hQ hδ
  have h2 := (hasFDerivAt_phi0 C μ c w0).comp_hasDerivAt_of_eq (0 : ℂ) (hasDerivAt_line w0 δ)
    (by simp)
  exact h2.unique h1

theorem exists_dPhi_eq (hk : k ≠ 0) (hN : 1 ≤ N)
    (hQ : rprod k N (List.ofFn fun p => ((μ p, w0 p) : Piece k)) = texp k N (c • ysum k N))
    (hreg : lieI k N ≤ vspan k N (List.ofFn fun p => ((μ p, w0 p) : Piece k)))
    {v : TA k N} (hv : v ∈ lieI k N) : ∃ δ, dPhi C μ c w0 δ = v := by
  obtain ⟨δ, hδ⟩ := exists_dir K μ w0 v (hreg hv)
  exact ⟨δ, dPhi_eq C μ c w0 hk hN hQ δ v hδ⟩

variable (π : TA k N →L[ℂ] lieI k N) (R : lieI k N →L[ℂ] (Fin K → Fin k → ℂ))

/-- `f((T, λ), u) = π Φ(T, λ, w0 + R u)`. -/
noncomputable def fI (p : (ℂ × ℂ) × lieI k N) : lieI k N :=
  π (phi C μ c p.1.1 p.1.2 (w0 + R p.2))

theorem contDiff_fI : ContDiff ℂ ⊤ (fI C μ c w0 π R) := by
  have hg : ContDiff ℂ ⊤ (fun p : (ℂ × ℂ) × lieI k N => (p.1, w0 + R p.2)) :=
    contDiff_fst.prodMk (contDiff_const.add (R.contDiff.comp contDiff_snd))
  have h := π.contDiff.comp ((contDiff_phi C μ c).comp hg)
  have e : fI C μ c w0 π R = ⇑π ∘ ((fun p : (ℂ × ℂ) × (Fin K → Fin k → ℂ) =>
      phi C μ c p.1.1 p.1.2 p.2) ∘ fun p : (ℂ × ℂ) × lieI k N => (p.1, w0 + R p.2)) := rfl
  rw [e]
  exact h

theorem fI_zero (hk : k ≠ 0) (hN : 1 ≤ N)
    (hQ : rprod k N (List.ofFn fun p => ((μ p, w0 p) : Piece k)) = texp k N (c • ysum k N)) :
    fI C μ c w0 π R 0 = 0 := by
  have h : phi C μ c 0 0 w0 = 0 := by
    rw [phi, bigG_zero C hk hN, hQ, ← texp_add_ysum, add_neg_cancel, zero_smul, texp_zero,
      nlog_one]
  simp [fI, h]

theorem fI_line (hR : ∀ u, π (dPhi C μ c w0 (R u)) = u) (u : lieI k N) :
    HasDerivAt (fun t : ℂ => fI C μ c w0 π R (t • ((0 : ℂ × ℂ), u))) u 0 := by
  have h2 := (hasFDerivAt_phi0 C μ c w0).comp_hasDerivAt_of_eq (0 : ℂ) (hasDerivAt_line w0 (R u))
    (by simp)
  have h3 := π.hasFDerivAt.comp_hasDerivAt (0 : ℂ) h2
  have e : (fun t : ℂ => fI C μ c w0 π R (t • ((0 : ℂ × ℂ), u))) =
      ⇑π ∘ ((fun w => phi C μ c 0 0 w) ∘ fun t : ℂ => w0 + t • R u) := by
    funext t
    simp [fI, map_smul]
  rw [e]
  exact h3.congr_deriv (hR u)

theorem exists_implicit (hk : k ≠ 0) (hN : 1 ≤ N)
    (hQ : rprod k N (List.ofFn fun p => ((μ p, w0 p) : Piece k)) = texp k N (c • ysum k N))
    (hR : ∀ u, π (dPhi C μ c w0 (R u)) = u) :
    ∃ ψ : ℂ × ℂ → lieI k N, Tendsto ψ (𝓝 0) (𝓝 0) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ × ℂ), fI C μ c w0 π R (x, ψ x) = 0 := by
  have hs := ((contDiff_fI C μ c w0 π R).contDiffAt (x := 0)).hasStrictFDerivAt (by simp)
  have hinv : ((fderiv ℂ (fI C μ c w0 π R) 0) ∘L
      ContinuousLinearMap.inr ℂ (ℂ × ℂ) (lieI k N)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℂ (lieI k N), ?_⟩
    ext1 u
    have hF := ((contDiff_fI C μ c w0 π R).differentiable (by simp) 0).hasFDerivAt
    have h1 := hF.comp_hasDerivAt_of_eq (0 : ℂ)
      (((hasDerivAt_id (0 : ℂ)).smul_const (((0 : ℂ × ℂ), u))).congr_deriv (one_smul ℂ _))
      (by simp)
    have h2 := fI_line C μ c w0 π R hR u
    have h := h1.unique h2
    simpa using h.symm
  refine ⟨hs.implicitFunctionOfProdDomain hinv, ?_, ?_⟩
  · simpa using hs.tendsto_implicitFunctionOfProdDomain hinv
  · have := hs.eventually_apply_implicitFunctionOfProdDomain hinv
    simpa [fI_zero C μ c w0 π R hk hN hQ] using this

end

/-- The family of Theorem 8.1: piece times `μ` with positive sum, a radius `r` and a bound `W`,
such that for `T, λ ≠ 0` of modulus below `r` some centred values bounded by `W` give
`G(T, λ, w) = exp(cY)`, `c = ∑ μ_p`. -/
theorem exists_family (hk : 2 ≤ k) (hN : 1 ≤ N) (C : NullCell k N) :
    ∃ (K : ℕ) (μ : Fin K → ℕ) (r W : ℝ), 0 < r ∧ 0 < ∑ p, μ p ∧
      ∀ T s : ℂ, T ≠ 0 → s ≠ 0 → ‖T‖ < r → ‖s‖ < r → ∃ w : Fin K → Fin k → ℂ,
        (∀ p j, ‖cen (w p) j‖ ≤ W) ∧
          bigG C μ T s w = texp k N (((∑ p, μ p : ℕ) : ℂ) • ysum k N) := by
  have hk0 : k ≠ 0 := by omega
  obtain ⟨Q0, -, hreg0, hQ0⟩ := exists_regular_order hk0 hN
  set Q : List (Piece k) := Q0 ++ [((1 : ℕ), (0 : Fin k → ℂ))] with hQdef
  have hregQ : lieI k N ≤ vspan k N Q := hreg0.trans (le_vspan_append _ _)
  have hQe : rprod k N Q = texp k N ((rtime Q : ℂ) • ysum k N) := by
    rw [hQdef, rprod_append, hQ0, rtime_append, Nat.cast_add, texp_add_ysum]
    congr 1
    simp [rprod, piece, rtime, xw_zero]
  set K := Q.length
  set μ : Fin K → ℕ := fun p => (Q.get p).1 with hμ
  set w0 : Fin K → Fin k → ℂ := fun p => (Q.get p).2 with hw0
  have hofFn : (List.ofFn fun p => ((μ p, w0 p) : Piece k)) = Q := by
    simp only [hμ, hw0, Prod.mk.eta]
    exact List.ofFn_get Q
  have hsum : ∑ p, μ p = rtime Q := by
    rw [rtime, ← List.sum_ofFn]
    congr 1
    conv_rhs => rw [← hofFn]
    rw [List.map_ofFn]
    rfl
  set c : ℂ := ∑ p, (μ p : ℂ) with hc
  have hcQ : ((rtime Q : ℕ) : ℂ) = c := by rw [hc, ← hsum, Nat.cast_sum]
  have hQc : rprod k N (List.ofFn fun p => ((μ p, w0 p) : Piece k)) = texp k N (c • ysum k N) := by
    rw [hofFn, hQe, hcQ]
  have hregc : lieI k N ≤ vspan k N (List.ofFn fun p => ((μ p, w0 p) : Piece k)) := by
    rw [hofFn]; exact hregQ
  obtain ⟨S', hS'⟩ := (lieI k N).exists_isCompl
  let π : TA k N →L[ℂ] lieI k N := LinearMap.toContinuousLinearMap ((lieI k N).projectionOnto S' hS')
  have hπ : ∀ u : lieI k N, π u = u := fun u => Submodule.projectionOnto_apply_left hS' u
  let D : (Fin K → Fin k → ℂ) →ₗ[ℂ] lieI k N :=
    (π : TA k N →ₗ[ℂ] lieI k N) ∘ₗ (dPhi C μ c w0 : (Fin K → Fin k → ℂ) →ₗ[ℂ] TA k N)
  have hD : LinearMap.range D = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro u
    obtain ⟨δ, hδ⟩ := exists_dPhi_eq C μ c w0 hk0 hN hQc hregc u.2
    refine ⟨δ, ?_⟩
    change π (dPhi C μ c w0 δ) = u
    rw [hδ, hπ]
  obtain ⟨g, hg⟩ := D.exists_rightInverse_of_surjective hD
  let R : lieI k N →L[ℂ] (Fin K → Fin k → ℂ) := LinearMap.toContinuousLinearMap g
  have hR : ∀ u, π (dPhi C μ c w0 (R u)) = u := fun u => LinearMap.congr_fun hg u
  obtain ⟨ψ, hψ, hev⟩ := exists_implicit C μ c w0 π R hk0 hN hQc hR
  have hb : ∀ᶠ x in 𝓝 (0 : ℂ × ℂ), ψ x ∈ Metric.ball (0 : lieI k N) 1 :=
    hψ (Metric.ball_mem_nhds _ one_pos)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and hb)
  refine ⟨K, μ, r, 2 * (‖w0‖ + ‖R‖), hr, ?_, ?_⟩
  · rw [hsum, hQdef, rtime_append]
    simp [rtime]
  intro T s hT hs hTr hsr
  have hx : dist ((T, s) : ℂ × ℂ) 0 < r := by
    rw [dist_zero_right, Prod.norm_def]
    exact max_lt hTr hsr
  obtain ⟨h0, h1⟩ := hball hx
  rw [mem_ball_zero_iff] at h1
  refine ⟨w0 + R (ψ (T, s)), fun p j => ?_, ?_⟩
  · have hw : ‖w0 + R (ψ (T, s))‖ ≤ ‖w0‖ + ‖R‖ :=
      calc ‖w0 + R (ψ (T, s))‖ ≤ ‖w0‖ + ‖R (ψ (T, s))‖ := norm_add_le _ _
        _ ≤ ‖w0‖ + ‖R‖ * ‖ψ (T, s)‖ := by gcongr; exact R.le_opNorm _
        _ ≤ ‖w0‖ + ‖R‖ := by gcongr; exact mul_le_of_le_one_right R.opNorm_nonneg h1.le
    calc ‖cen ((w0 + R (ψ (T, s))) p) j‖ ≤ 2 * ‖(w0 + R (ψ (T, s))) p‖ := norm_cen_le hk0 _ _
      _ ≤ 2 * ‖w0 + R (ψ (T, s))‖ := by gcongr; exact norm_le_pi_norm _ p
      _ ≤ 2 * (‖w0‖ + ‖R‖) := by gcongr
  · have hmem := phi_mem_lieI C hk0 hN μ hT hs (w0 + R (ψ (T, s)))
    have hz : phi C μ c T s (w0 + R (ψ (T, s))) = 0 := by
      have h0' : π (phi C μ c T s (w0 + R (ψ (T, s)))) = 0 := h0
      rw [hπ ⟨_, hmem⟩] at h0'
      exact congrArg Subtype.val h0'
    have hP : (bigG C μ T s (w0 + R (ψ (T, s))) * texp k N (-c • ysum k N) - 1) ^ (N + 1) = 0 :=
      (taFil k N).pow_eq_zero (bigG_mul_sub_one_mem C μ c T s _)
    have hg1 : bigG C μ T s (w0 + R (ψ (T, s))) * texp k N (-c • ysum k N) = 1 := by
      rw [← nexp_nlog' hP]
      rw [phi] at hz
      rw [hz, nexp_zero (Nat.succ_pos N)]
    rw [Nat.cast_sum, ← hc]
    calc bigG C μ T s (w0 + R (ψ (T, s))) =
        bigG C μ T s (w0 + R (ψ (T, s))) * texp k N (-c • ysum k N) * texp k N (c • ysum k N) := by
          rw [mul_assoc, ← texp_add_ysum, neg_add_cancel, zero_smul, texp_zero, mul_one]
      _ = texp k N (c • ysum k N) := by rw [hg1, one_mul]

end PositiveSplitting.UN
