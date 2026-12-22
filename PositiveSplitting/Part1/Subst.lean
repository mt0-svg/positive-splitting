/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Part1.Error

@[expose] public section

/-!
# The dilations `δ_t` and the substitutions `σ_μ`

* `dil k N t` (`δ_t`): the algebra endomorphism `X_j ↦ t X_j`; it multiplies the degree `d` part
  by `t ^ d` (`dil_of_mem_tgr`, `dil_eq_sum`), sends order `m`, time `c`, error `e` to order `m`,
  time `t c`, error `t ^ (m + 1) e` (`HasOrder.dil`, `err_dil`), and is jointly continuous in
  `(t, x)` (`continuous_dil`).
* `sig k N μ` (`σ_μ`): the algebra endomorphism `X_j ↦ Y/k + μ (X_j - Y/k)`; for `k ≠ 0` it fixes
  `Y`, keeps order and time and maps the error to its image (`HasOrder.sig`, `err_sig`); on an
  element of degree `d` it is a polynomial of degree at most `d` in `μ` (`isPolyFn_sig`).
* `IsPolyFn f D`: `f μ = ∑_{e ≤ D} μ ^ e • c e` for fixed `c`.
-/

namespace PositiveSplitting

open Finset Submodule

variable {k N : ℕ}

/-! ### Dilations -/

/-- The dilation `X_j ↦ t X_j`. -/
noncomputable def dil (k N : ℕ) (t : ℂ) : TA k N →ₐ[ℂ] TA k N :=
  tsubst (fun j => t • xl k N j) (fun j => Submodule.smul_mem _ t (xl_mem_tgr j))

theorem dil_xl (t : ℂ) (j : Fin k) : dil k N t (xl k N j) = t • xl k N j := tsubst_xl _ _ j

theorem dil_graded (t : ℂ) (j : Fin k) : dil k N t (xl k N j) ∈ tgr k N 1 := tsubst_graded _ _ j

theorem dil_q_gword (t : ℂ) (w : List (Fin k)) :
    dil k N t (q k N (gword w)) = t ^ w.length • q k N (gword w) := by
  induction w with
  | nil => simp [gword_nil]
  | cons a w ih =>
    rw [gword_cons, map_mul, map_mul, ← xl, dil_xl, ih, smul_mul_smul_comm, List.length_cons,
      pow_succ']

theorem dil_q_of_mem_hom (t : ℂ) {d : ℕ} {a : Alg k} (ha : a ∈ hom k d) :
    dil k N t (q k N a) = t ^ d • q k N a := by
  unfold hom at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [dil_q_gword, show w.length = d from hw]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, map_smul, hx, smul_comm]

theorem dil_of_mem_tgr (t : ℂ) {d : ℕ} {y : TA k N} (hy : y ∈ tgr k N d) :
    dil k N t y = t ^ d • y := by
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hy
  exact dil_q_of_mem_hom t ha

theorem dil_eq_sum (t : ℂ) (x : TA k N) :
    dil k N t x = ∑ d ∈ range (N + 1), t ^ d • proj k N d x := by
  conv_lhs => rw [← sum_proj x]
  rw [map_sum]
  exact sum_congr rfl fun d _ => dil_of_mem_tgr t (proj_mem_tgr d x)

theorem dil_one (x : TA k N) : dil k N 1 x = x := by
  rw [dil_eq_sum]; simp [sum_proj]

theorem proj_dil (t : ℂ) (d : ℕ) (x : TA k N) : proj k N d (dil k N t x) = dil k N t (proj k N d x) :=
  proj_map (dil_graded t) d x

theorem dil_ysum (t : ℂ) : dil k N t (ysum k N) = t • ysum k N := by
  simp [ysum, map_sum, dil_xl, smul_sum]

theorem dil_texp_ysum (t c : ℂ) :
    dil k N t (texp k N (c • ysum k N)) = texp k N ((t * c) • ysum k N) := by
  rw [map_texp, map_smul, dil_ysum, smul_smul, mul_comm]

theorem HasOrder.dil {m : ℕ} {c : ℂ} {P : TA k N} (hP : HasOrder m c P) (t : ℂ) :
    HasOrder m (t * c) (dil k N t P) := by
  rw [HasOrder, ← dil_texp_ysum, ← map_sub]
  exact map_mem_tfil (dil_graded t) hP

theorem err_dil (m : ℕ) (c t : ℂ) (P : TA k N) :
    err m (t * c) (dil k N t P) = t ^ (m + 1) • err m c P := by
  rw [err, ← dil_texp_ysum, ← map_sub, proj_dil, err]
  exact dil_of_mem_tgr t (proj_mem_tgr _ _)

theorem dil_dil (s t : ℂ) (x : TA k N) : dil k N s (dil k N t x) = dil k N (s * t) x := by
  have h : (dil k N s).comp (dil k N t) = dil k N (s * t) := by
    apply Ideal.Quotient.algHom_ext
    apply FreeAlgebra.hom_ext
    funext j
    simp only [AlgHom.comp_apply, Function.comp_apply]
    change dil k N s (dil k N t (xl k N j)) = dil k N (s * t) (xl k N j)
    rw [dil_xl, dil_xl, map_smul, dil_xl, smul_smul, mul_comm]
  exact AlgHom.congr_fun h x

theorem continuous_proj (d : ℕ) : Continuous (proj k N d) :=
  LinearMap.continuous_of_finiteDimensional _

theorem continuous_dil : Continuous fun p : ℂ × TA k N => dil k N p.1 p.2 := by
  simp_rw [dil_eq_sum]
  refine continuous_finsetSum _ fun d _ => ?_
  exact (continuous_fst.pow d).smul ((continuous_proj d).comp continuous_snd)

/-! ### The substitutions `σ_μ` -/

/-- `Z_j = X_j - Y/k`. -/
noncomputable def zl (k N : ℕ) (j : Fin k) : TA k N := xl k N j - (k : ℂ)⁻¹ • ysum k N

theorem zl_mem_tgr (j : Fin k) : zl k N j ∈ tgr k N 1 :=
  sub_mem (xl_mem_tgr j) (Submodule.smul_mem _ _ ysum_mem_tgr)

/-- The image of `X_j` under `σ_μ`. -/
noncomputable def sigImg (k N : ℕ) (μ : ℂ) (j : Fin k) : TA k N :=
  (k : ℂ)⁻¹ • ysum k N + μ • zl k N j

theorem sigImg_mem_tgr (μ : ℂ) (j : Fin k) : sigImg k N μ j ∈ tgr k N 1 :=
  add_mem (Submodule.smul_mem _ _ ysum_mem_tgr) (Submodule.smul_mem _ _ (zl_mem_tgr j))

/-- `σ_μ : X_j ↦ Y/k + μ (X_j - Y/k)`. -/
noncomputable def sig (k N : ℕ) (μ : ℂ) : TA k N →ₐ[ℂ] TA k N :=
  tsubst (sigImg k N μ) (sigImg_mem_tgr μ)

theorem sig_xl (μ : ℂ) (j : Fin k) : sig k N μ (xl k N j) = sigImg k N μ j := tsubst_xl _ _ j

theorem sig_graded (μ : ℂ) (j : Fin k) : sig k N μ (xl k N j) ∈ tgr k N 1 :=
  tsubst_graded _ _ j

theorem sig_ysum (hk : k ≠ 0) (μ : ℂ) : sig k N μ (ysum k N) = ysum k N := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have h1 : ∑ _j : Fin k, ((k : ℂ)⁻¹ • ysum k N) = ysum k N := by
    rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      mul_inv_cancel₀ hk', one_smul]
  have h2 : ∑ j : Fin k, zl k N j = 0 := by
    simp only [zl]
    rw [sum_sub_distrib, h1]
    exact sub_self _
  calc sig k N μ (ysum k N) = ∑ j, sigImg k N μ j := by
        rw [ysum, map_sum]; simp_rw [sig_xl]
    _ = ∑ _j : Fin k, (k : ℂ)⁻¹ • ysum k N + μ • ∑ j, zl k N j := by
        simp only [sigImg, sum_add_distrib, smul_sum]
    _ = ysum k N := by rw [h1, h2, smul_zero, add_zero]

theorem sig_texp_ysum (hk : k ≠ 0) (μ c : ℂ) :
    sig k N μ (texp k N (c • ysum k N)) = texp k N (c • ysum k N) := by
  rw [map_texp, map_smul, sig_ysum hk]

theorem proj_sig (μ : ℂ) (d : ℕ) (x : TA k N) :
    proj k N d (sig k N μ x) = sig k N μ (proj k N d x) :=
  proj_map (sig_graded μ) d x

theorem HasOrder.sig (hk : k ≠ 0) {m : ℕ} {c : ℂ} {P : TA k N} (hP : HasOrder m c P) (μ : ℂ) :
    HasOrder m c (sig k N μ P) := by
  rw [HasOrder, ← sig_texp_ysum hk μ c, ← map_sub]
  exact map_mem_tfil (sig_graded μ) hP

theorem err_sig (hk : k ≠ 0) (m : ℕ) (c μ : ℂ) (P : TA k N) :
    err m c (sig k N μ P) = sig k N μ (err m c P) := by
  rw [err, ← sig_texp_ysum hk μ c, ← map_sub, proj_sig, err]

/-- The coefficients of `σ_μ (X_j)` on the letters. -/
theorem sigImg_eq_sum (μ : ℂ) (j : Fin k) :
    sigImg k N μ j = ∑ i, ((1 - μ) * (k : ℂ)⁻¹ + if i = j then μ else 0) • xl k N i := by
  have hR : ∑ i, ((1 - μ) * (k : ℂ)⁻¹ + if i = j then μ else 0) • xl k N i =
      ((1 - μ) * (k : ℂ)⁻¹) • ysum k N + μ • xl k N j := by
    simp only [add_smul, sum_add_distrib, ← smul_sum, ite_smul, zero_smul, sum_ite_eq', mem_univ,
      ite_true]
    rfl
  rw [hR, sigImg, zl]
  module

/-! ### Polynomial dependence on a scalar -/

/-- `f μ = ∑_{e ≤ D} μ ^ e • c e` for some fixed `c`. -/
def IsPolyFn (f : ℂ → TA k N) (D : ℕ) : Prop :=
  ∃ c : ℕ → TA k N, ∀ μ, f μ = ∑ e ∈ range (D + 1), μ ^ e • c e

theorem IsPolyFn.const (a : TA k N) : IsPolyFn (fun _ => a) 0 :=
  ⟨fun _ => a, fun μ => by simp⟩

theorem IsPolyFn.affine (a b : TA k N) : IsPolyFn (fun μ => a + μ • b) 1 :=
  ⟨fun e => if e = 0 then a else b, fun μ => by simp [sum_range_succ]⟩

theorem IsPolyFn.mono {f : ℂ → TA k N} {D D' : ℕ} (h : IsPolyFn f D) (hD : D ≤ D') :
    IsPolyFn f D' := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun e => if e ≤ D then c e else 0, fun μ => ?_⟩
  rw [hc, ← sum_range_add_sum_Ico _ (show D + 1 ≤ D' + 1 by omega)]
  have h2 : ∑ e ∈ Ico (D + 1) (D' + 1), μ ^ e • (if e ≤ D then c e else 0) = 0 :=
    sum_eq_zero fun e he => by
      rw [mem_Ico] at he
      simp only [show ¬ e ≤ D by omega, ite_false, smul_zero]
  rw [h2, add_zero]
  exact sum_congr rfl fun e he => by
    rw [mem_range] at he
    simp only [show e ≤ D by omega, ite_true]

theorem IsPolyFn.add {f g : ℂ → TA k N} {D : ℕ} (hf : IsPolyFn f D) (hg : IsPolyFn g D) :
    IsPolyFn (fun μ => f μ + g μ) D := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨c', hc'⟩ := hg
  exact ⟨fun e => c e + c' e, fun μ => by simp [hc, hc', smul_add, sum_add_distrib]⟩

theorem IsPolyFn.smul {f : ℂ → TA k N} {D : ℕ} (hf : IsPolyFn f D) (a : ℂ) :
    IsPolyFn (fun μ => a • f μ) D := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨fun e => a • c e, fun μ => by simp [hc, smul_sum, smul_comm a]⟩

theorem IsPolyFn.zero (D : ℕ) : IsPolyFn (fun _ => (0 : TA k N)) D :=
  ⟨fun _ => 0, fun μ => by simp⟩

theorem IsPolyFn.mul {f g : ℂ → TA k N} {D D' : ℕ} (hf : IsPolyFn f D) (hg : IsPolyFn g D') :
    IsPolyFn (fun μ => f μ * g μ) (D + D') := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨c', hc'⟩ := hg
  refine ⟨fun g => ∑ e ∈ range (D + 1), ∑ f ∈ range (D' + 1),
    if e + f = g then c e * c' f else 0, fun μ => ?_⟩
  show f μ * g μ = _
  rw [hc, hc', sum_mul_sum]
  simp_rw [smul_sum, smul_ite, smul_zero]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun f hf => ?_
  rw [sum_ite_eq, ite_eq_left (by rw [mem_range] at he hf ⊢; omega), smul_mul_smul_comm, pow_add]

theorem IsPolyFn.eval_zero {f : ℂ → TA k N} {D : ℕ} (hf : IsPolyFn f D) :
    ∃ c : ℕ → TA k N, c 0 = f 0 ∧ ∀ μ, f μ = ∑ e ∈ range (D + 1), μ ^ e • c e := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨c, ?_, hc⟩
  rw [hc 0, sum_eq_single 0]
  · simp
  · intro e _ he; simp [zero_pow he]
  · simp

theorem isPolyFn_sig_q_gword (w : List (Fin k)) :
    IsPolyFn (fun μ => sig k N μ (q k N (gword w))) w.length := by
  induction w with
  | nil =>
    simp only [gword_nil, map_one]
    exact IsPolyFn.const 1
  | cons a w ih =>
    simp only [gword_cons, map_mul, List.length_cons]
    rw [add_comm]
    have h1 : IsPolyFn (fun μ => sig k N μ (q k N (gen a))) 1 := by
      obtain ⟨c, hc⟩ := IsPolyFn.affine (k := k) (N := N) ((k : ℂ)⁻¹ • ysum k N) (zl k N a)
      exact ⟨c, fun μ => by rw [← hc μ]; exact sig_xl μ a⟩
    exact h1.mul ih

theorem isPolyFn_sig_q_of_mem_hom {d : ℕ} {a : Alg k} (ha : a ∈ hom k d) :
    IsPolyFn (fun μ => sig k N μ (q k N a)) d := by
  unfold hom at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    have := isPolyFn_sig_q_gword (k := k) (N := N) w
    rwa [show w.length = d from hw] at this
  | zero => simpa using IsPolyFn.zero d
  | add x y _ _ hx hy => simpa [map_add] using hx.add hy
  | smul c x _ hx => simpa [map_smul] using hx.smul c

theorem isPolyFn_sig {d : ℕ} {y : TA k N} (hy : y ∈ tgr k N d) :
    IsPolyFn (fun μ => sig k N μ y) d := by
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hy
  exact isPolyFn_sig_q_of_mem_hom ha

end PositiveSplitting
