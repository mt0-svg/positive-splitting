/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.Cell

@[expose] public section

/-!
# The map `G(T, λ, w)` and `Φ = log(G exp(-cY))` (Section 8 of the paper)

* `dlam s x = ∑_{d<N} s^d proj_{d+1} x` (the divided dilation, no division by `λ`):
  `s · dlam s x = δ_s x` on `tfil 1`, `dlam 0 = proj_1`.
* `cen u = u - mean u` (centred values, so the cells need no hyperplane).
* `bigG C μ T s w = ∏_p exp(μ_p dlam s γ1(T, cen w_p))`; `bigG_zero`: at `T = s = 0` it is the
  relaxed product of the pieces `(μ_p, w_p)`.
* `phi`: `log(G exp(-cY))`; `phi_mem_lieI`: for `T, s ≠ 0` and `c = ∑ μ_p` it lies in `I_Z`
  (BCH-q and the degree one functional `eps`).
-/

namespace PositiveSplitting.UN

open Finset

variable {k N : ℕ}

/-! ### The divided dilation -/

/-- `dlam s x = ∑_{d<N} s^d proj_{d+1} x`. -/
noncomputable def dlam (k N : ℕ) (s : ℂ) (x : TA k N) : TA k N :=
  ∑ d ∈ range N, s ^ d • proj k N (d + 1) x

theorem smul_dlam (s : ℂ) {x : TA k N} (hx : x ∈ tfil k N 1) : s • dlam k N s x = dil k N s x := by
  rw [dlam, dil_eq_sum, sum_range_succ', smul_sum,
    proj_eq_zero_of_mem_tfil hx (by norm_num), smul_zero, add_zero]
  refine sum_congr rfl fun d _ => ?_
  rw [smul_smul, ← pow_succ']

theorem dlam_zero (hN : 1 ≤ N) (x : TA k N) : dlam k N 0 x = proj k N 1 x := by
  rw [dlam, sum_eq_single 0]
  · simp
  · intro d _ hd; rw [zero_pow hd, zero_smul]
  · intro h; exact absurd (mem_range.2 hN) h

theorem dlam_mem_lieL {s : ℂ} (hs : s ≠ 0) {x : TA k N} (hx : x ∈ lieL k N) :
    dlam k N s x ∈ lieL k N := by
  have h := Submodule.smul_mem _ s⁻¹ (dil_mem_lieL s hx)
  rwa [← smul_dlam s (lieL_le_tfil hx), smul_smul, inv_mul_cancel₀ hs, one_smul] at h

/-! ### The degree one functional -/

theorem eps_proj_one (hN : 1 ≤ N) (x : TA k N) : eps hN (proj k N 1 x) = eps hN x := by
  simp only [eps_apply, repr_proj, List.length_singleton, ite_true]

theorem eps_proj_ne_one (hN : 1 ≤ N) {d : ℕ} (hd : d ≠ 1) (x : TA k N) :
    eps hN (proj k N d x) = 0 := by
  rw [eps_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [repr_proj]
  split_ifs with h
  · exact absurd (by simpa using h.symm) hd
  · rfl

theorem eps_dlam (hN : 1 ≤ N) (s : ℂ) (x : TA k N) : eps hN (dlam k N s x) = eps hN x := by
  rw [dlam, map_sum, sum_eq_single 0]
  · rw [pow_zero, one_smul, zero_add, eps_proj_one]
  · intro d _ hd; rw [map_smul, eps_proj_ne_one hN (by omega), smul_zero]
  · intro h; exact absurd (mem_range.2 hN) h

theorem eps_xz (hk : k ≠ 0) (hN : 1 ≤ N) (u : Fin k → ℂ) : eps hN (xz k N u) = 0 := by
  simp [xz, map_sum, eps_zl hk hN]

theorem eps_xw (hk : k ≠ 0) (hN : 1 ≤ N) (u : Fin k → ℂ) : eps hN (xw k N u) = k := by
  rw [xw, map_add, eps_ysum, eps_xz hk hN, add_zero]

theorem eps_nlog (hN : 1 ≤ N) {g : TA k N} (hg : g - 1 ∈ tfil k N 1) :
    eps hN (nlog (N + 1) g) = eps hN (g - 1) := by
  rw [nlog, map_sum, sum_eq_single 1]
  · simp
  · intro n _ hn1
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · rw [map_smul, eps_eq_zero_of_mem_tfil hN ((taFil k N).anti (show 2 ≤ n by omega)
        ((taFil k N).pow_mem hg n)), smul_zero]
  · intro h; exact absurd (mem_range.2 (by omega)) h

theorem eps_prod_texp (hN : 1 ≤ N) (l : List (TA k N)) (hl : ∀ x ∈ l, x ∈ tfil k N 1) :
    eps hN ((l.map (texp k N)).prod - 1) = eps hN l.sum := by
  have h := eps_eq_zero_of_mem_tfil hN (prod_texp_sub_one_sub_sum_mem l hl)
  rwa [map_sub, sub_eq_zero] at h

/-! ### Centred values -/

/-- `u - mean u`. -/
noncomputable def cen (u : Fin k → ℂ) : Fin k → ℂ := fun j => u j - (k : ℂ)⁻¹ * ∑ i, u i

theorem sum_cen (hk : k ≠ 0) (u : Fin k → ℂ) : ∑ j, cen u j = 0 := by
  simp only [cen, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hk), one_mul, sub_self]

theorem xz_cen (u : Fin k → ℂ) : xz k N (cen u) = xz k N u := by
  simp only [xz, cen, sub_smul, sum_sub_distrib]
  rw [← smul_sum, sum_zl_all, smul_zero, sub_zero]

theorem xw_cen (u : Fin k → ℂ) : xw k N (cen u) = xw k N u := by rw [xw, xz_cen, xw]

/-! ### `G` and `Φ` -/

variable (C : NullCell k N)

/-- The exponent of the piece `p` of `G`. -/
noncomputable def gex {K : ℕ} (μ : Fin K → ℕ) (T s : ℂ) (w : Fin K → Fin k → ℂ) (p : Fin K) :
    TA k N :=
  (μ p : ℂ) • dlam k N s (gam C T (cen (w p)))

/-- `G(T, λ, w) = ∏_p exp(μ_p D_λ γ1(T, cen w_p))`. -/
noncomputable def bigG {K : ℕ} (μ : Fin K → ℕ) (T s : ℂ) (w : Fin K → Fin k → ℂ) : TA k N :=
  (List.ofFn fun p => texp k N (gex C μ T s w p)).prod

theorem bigG_zero (hk : k ≠ 0) (hN : 1 ≤ N) {K : ℕ} (μ : Fin K → ℕ) (w : Fin K → Fin k → ℂ) :
    bigG C μ 0 0 w = rprod k N (List.ofFn fun p => ((μ p, w p) : Piece k)) := by
  rw [bigG, rprod, List.map_ofFn]
  congr 1
  refine List.ofFn_inj.2 (funext fun p => ?_)
  simp only [Function.comp_apply, gex, piece, dlam_zero hN, proj_one_gam_eq C hk 0 (sum_cen hk _),
    xw_cen]

/-- `Φ = log(G exp(-c Y))`. -/
noncomputable def phi {K : ℕ} (μ : Fin K → ℕ) (c : ℂ) (T s : ℂ) (w : Fin K → Fin k → ℂ) :
    TA k N :=
  nlog (N + 1) (bigG C μ T s w * texp k N (-c • ysum k N))

theorem gex_mem_tfil {K : ℕ} (μ : Fin K → ℕ) (T s : ℂ) (w : Fin K → Fin k → ℂ) (p : Fin K) :
    gex C μ T s w p ∈ tfil k N 1 := by
  refine Submodule.smul_mem _ _ (sum_mem fun d _ => Submodule.smul_mem _ _ ?_)
  exact tgr_le_tfil _ (proj_mem_tgr _ _) |> tfil_anti (by omega)

theorem bigG_mul_eq {K : ℕ} (μ : Fin K → ℕ) (c T s : ℂ) (w : Fin K → Fin k → ℂ) :
    bigG C μ T s w * texp k N (-c • ysum k N) =
      ((List.ofFn (gex C μ T s w) ++ [-c • ysum k N]).map (texp k N)).prod := by
  rw [List.map_append, List.prod_append, List.map_ofFn, bigG]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rfl

/-- For `T, λ ≠ 0` and `c = ∑ μ_p`, `Φ ∈ I_Z`. -/
theorem phi_mem_lieI (hk : k ≠ 0) (hN : 1 ≤ N) {K : ℕ} (μ : Fin K → ℕ) {T s : ℂ} (hT : T ≠ 0)
    (hs : s ≠ 0) (w : Fin K → Fin k → ℂ) :
    phi C μ (∑ p, (μ p : ℂ)) T s w ∈ lieI k N := by
  set c : ℂ := ∑ p, (μ p : ℂ)
  set l := List.ofFn (gex C μ T s w) ++ [-c • ysum k N] with hl
  have hlL : ∀ x ∈ l, x ∈ lieL k N := by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 h
      exact Submodule.smul_mem _ _ (dlam_mem_lieL hs (gam_mem_lieL C hT _))
    · rw [List.mem_singleton] at h; subst h
      exact Submodule.smul_mem _ _ ysum_mem_lieL
  have hl1 : ∀ x ∈ l, x ∈ tfil k N 1 := fun x hx => lieL_le_tfil (hlL x hx)
  have hmem : phi C μ c T s w ∈ lieL k N := by
    rw [phi, bigG_mul_eq]; exact nlog_prod_texp_mem_lieL l hlL
  refine mem_lieI_of_eps hk hN hmem ?_
  have hP1 : (l.map (texp k N)).prod - 1 ∈ tfil k N 1 := prod_texp_sub_one_mem' l hl1
  rw [phi, bigG_mul_eq, eps_nlog hN hP1, eps_prod_texp hN l hl1, hl, List.sum_append,
    List.sum_ofFn, List.sum_singleton, map_add, map_sum, map_smul, eps_ysum]
  have hp : ∀ p, eps hN (gex C μ T s w p) = (μ p : ℂ) * k := by
    intro p
    rw [gex, map_smul, eps_dlam, ← eps_proj_one, proj_one_gam_eq C hk T (sum_cen hk _),
      eps_xw hk hN, smul_eq_mul]
  simp only [hp, ← sum_mul, smul_eq_mul]
  ring

end PositiveSplitting.UN
