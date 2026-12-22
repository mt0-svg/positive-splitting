/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Rep
public import PositiveSplitting.Part1.Model

@[expose] public section

/-!
# The five conditions imply order 3

Lemma 7.2 of the paper: a product `exp(a_1 X0) exp(b_1 X1) ⋯ exp(a_s X0) exp(b_s X1)` has
order 3 as soon as `U(end) = 2`, `D(end) = 0`, `∫ D dU = ∫ U D dU = ∫ D^2 dU = 0`. Proof without
coordinates on the free algebra:

* `cr α`, the chain representations `X_j ↦ Σ_p α p j E_{p,p+1}` (4 x 4). Together they detect
  `ghighDeg 2 3` (`mem_ghighDeg_of_cr`): the entry `(0, |v|)` of the image of `x` under the chain
  representation of the indicator of the word `v` is the coefficient of `v` in `x`.
* `Sig`, the signature of the staircase in the coordinates `(U, D)` up to level 3, by Chen's
  rule (`Sig.step`); it satisfies the shuffle identities (`Sig.Shuf`), so the five conditions fix
  all of it (`Sig.eq_target`).
* `chainMat`: the image of the product under `cr α` is multilinear in the signature
  (`prod_chainEx`), and the target `exp(X0 + X1)` has the signature of the straight path.
-/

namespace PositiveSplitting.Stages

open Finset Matrix

noncomputable section

/-! ### Chain representations -/

/-- The image of the letter `j`: `Σ_p α p j E_{p,p+1}`. -/
def chainGen (α : ℕ → Fin 2 → ℂ) (j : Fin 2) : M4 :=
  Matrix.of fun p r => if (r : ℕ) = p + 1 then α p j else 0

/-- The chain representation of parameter `α`. -/
def cr (α : ℕ → Fin 2 → ℂ) : Alg 2 →ₐ[ℂ] M4 := FreeAlgebra.lift ℂ (chainGen α)

/-- The product of the parameters along a word read from position `p`. -/
def wprod (α : ℕ → Fin 2 → ℂ) : ℕ → List (Fin 2) → ℂ
  | _, [] => 1
  | p, j :: v => α p j * wprod α (p + 1) v

theorem cr_gen (α : ℕ → Fin 2 → ℂ) (j : Fin 2) : cr α (gen j) = chainGen α j := by
  rw [cr, gen, FreeAlgebra.lift_ι_apply]

theorem cr_gword (α : ℕ → Fin 2 → ℂ) (v : List (Fin 2)) (p q : Fin 4) :
    cr α (gword v) p q = if (q : ℕ) = p + v.length then wprod α p v else 0 := by
  induction v generalizing p with
  | nil =>
    rw [gword_nil, map_one, Matrix.one_apply]
    simp only [List.length_nil, add_zero, wprod]
    by_cases h : p = q
    · subst h; simp
    · rw [if_neg h, if_neg (fun h' => h (Fin.ext h'.symm))]
  | cons j v ih =>
    rw [gword_cons, map_mul, cr_gen, Matrix.mul_apply]
    by_cases hp : (p : ℕ) + 1 < 4
    · rw [Finset.sum_eq_single ⟨(p : ℕ) + 1, hp⟩]
      · rw [ih]
        simp only [chainGen, Matrix.of_apply, if_true, List.length_cons, wprod]
        by_cases hq : (q : ℕ) = p + 1 + v.length
        · rw [if_pos hq, if_pos (by omega)]
        · rw [if_neg hq, if_neg (by omega), mul_zero]
      · intro r _ hr
        simp only [chainGen, Matrix.of_apply]
        rw [if_neg (fun h => hr (Fin.ext h)), zero_mul]
      · simp
    · have h0 : ∀ r : Fin 4, chainGen α j p r = 0 := by
        intro r
        simp only [chainGen, Matrix.of_apply]
        rw [if_neg (by omega)]
      simp only [h0, zero_mul, Finset.sum_const_zero, List.length_cons]
      rw [if_neg (by omega)]

/-- The indicator parameters of the word `v`. -/
def indW (v : List (Fin 2)) (p : ℕ) (j : Fin 2) : ℂ :=
  if h : p < v.length then (if v[p] = j then 1 else 0) else 0

theorem wprod_indW (v : List (Fin 2)) :
    ∀ (w : List (Fin 2)) (p : ℕ), p + w.length = v.length →
      wprod (indW v) p w = if w = v.drop p then 1 else 0 := by
  intro w
  induction w with
  | nil =>
    intro p hp
    simp only [List.length_nil, add_zero] at hp
    simp [wprod, hp]
  | cons j w ih =>
    intro p hp
    simp only [List.length_cons] at hp
    have hpv : p < v.length := by omega
    have hdrop : v.drop p = v[p] :: v.drop (p + 1) := List.drop_eq_getElem_cons hpv
    rw [wprod, ih (p + 1) (by omega), hdrop]
    simp only [indW, dif_pos hpv, List.cons.injEq]
    by_cases hj : v[p] = j
    · simp [hj]
    · have hj' : ¬ j = v[p] := fun h => hj h.symm
      simp [hj, hj']

/-- The chain representations detect the words of length at most 3. -/
theorem mem_ghighDeg_of_cr (x : Alg 2) (h : ∀ α, cr α x = 0) : x ∈ ghighDeg 2 3 := by
  rw [ghighDeg_eq_fil, fil, mem_span_gword_iff]
  intro v hv
  simp only [Set.mem_setOf_eq]
  by_contra hlen
  push_neg at hlen
  have hv3 : v.length < 4 := by omega
  -- the entry `(0, |v|)` of `cr (indW v) x` is the coefficient of `v`
  have hx : x = ((wbasis 2).repr x).sum fun w c => c • gword w := by
    conv_lhs => rw [← (wbasis 2).linearCombination_repr x]
    rw [Finsupp.linearCombination_apply]
    simp only [coe_wbasis]
  have hentry := congrFun (congrFun (h (indW v)) 0) ⟨v.length, hv3⟩
  rw [hx, map_finsuppSum, Finsupp.sum, Matrix.sum_apply] at hentry
  simp only [map_smul, Matrix.smul_apply, smul_eq_mul, cr_gword, Fin.val_zero, zero_add] at hentry
  rw [Finset.sum_eq_single v] at hentry
  · rw [if_pos rfl, wprod_indW v v 0 (by simp), if_pos (by simp), mul_one] at hentry
    exact hv hentry
  · intro w _ hw
    by_cases hl : v.length = w.length
    · rw [if_pos hl, wprod_indW v w 0 (by omega), if_neg (by simpa using hw), mul_zero]
    · rw [if_neg hl, mul_zero]
  · intro hvs
    rw [Finsupp.notMem_support_iff.1 hvs, zero_mul]

/-! ### The signature in the coordinates `(U, D)` -/

/-- Levels 1 to 3 of the signature of a path in the coordinates `U`, `D`. -/
structure Sig where
  u : ℂ
  d : ℂ
  uu : ℂ
  ud : ℂ
  du : ℂ
  dd : ℂ
  uuu : ℂ
  uud : ℂ
  udu : ℂ
  udd : ℂ
  duu : ℂ
  dud : ℂ
  ddu : ℂ
  ddd : ℂ

/-- The signature of the empty path. -/
def Sig.zero : Sig := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Chen's rule: append a segment with increments `U += c`, `D += σ c`. -/
def Sig.step (S : Sig) (c σ : ℂ) : Sig :=
  { u := S.u + c, d := S.d + σ * c,
    uu := S.uu + S.u * c + c * c / 2,
    ud := S.ud + S.u * (σ * c) + c * (σ * c) / 2,
    du := S.du + S.d * c + (σ * c) * c / 2,
    dd := S.dd + S.d * (σ * c) + (σ * c) * (σ * c) / 2,
    uuu := S.uuu + S.uu * c + S.u * c * c / 2 + c * c * c / 6,
    uud := S.uud + S.uu * (σ * c) + S.u * c * (σ * c) / 2 + c * c * (σ * c) / 6,
    udu := S.udu + S.ud * c + S.u * (σ * c) * c / 2 + c * (σ * c) * c / 6,
    udd := S.udd + S.ud * (σ * c) + S.u * (σ * c) * (σ * c) / 2 + c * (σ * c) * (σ * c) / 6,
    duu := S.duu + S.du * c + S.d * c * c / 2 + (σ * c) * c * c / 6,
    dud := S.dud + S.du * (σ * c) + S.d * c * (σ * c) / 2 + (σ * c) * c * (σ * c) / 6,
    ddu := S.ddu + S.dd * c + S.d * (σ * c) * c / 2 + (σ * c) * (σ * c) * c / 6,
    ddd := S.ddd + S.dd * (σ * c) + S.d * (σ * c) * (σ * c) / 2 +
      (σ * c) * (σ * c) * (σ * c) / 6 }

/-- The signature of the staircase after `k` segments. -/
def sigAt (c : ℕ → ℂ) : ℕ → Sig
  | 0 => Sig.zero
  | k + 1 => (sigAt c k).step (c k) (sgc k)

/-- The shuffle identities up to level 3. -/
structure Sig.Shuf (S : Sig) : Prop where
  h_uu : 2 * S.uu = S.u ^ 2
  h_dd : 2 * S.dd = S.d ^ 2
  h_ud : S.ud + S.du = S.u * S.d
  h1 : S.u * S.uu = 3 * S.uuu
  h2 : S.d * S.uu = S.duu + S.udu + S.uud
  h3 : S.u * S.ud = 2 * S.uud + S.udu
  h4 : S.u * S.du = S.udu + 2 * S.duu
  h5 : S.d * S.dd = 3 * S.ddd
  h6 : S.u * S.dd = S.udd + S.dud + S.ddu
  h7 : S.d * S.du = 2 * S.ddu + S.dud
  h8 : S.d * S.ud = S.dud + 2 * S.udd

theorem Sig.shuf_zero : Sig.zero.Shuf := by
  constructor <;> simp [Sig.zero]

theorem Sig.Shuf.step {S : Sig} (h : S.Shuf) (c σ : ℂ) : (S.step c σ).Shuf := by
  obtain ⟨h_uu, h_dd, h_ud, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  constructor <;> simp only [Sig.step]
  · linear_combination h_uu
  · linear_combination h_dd
  · linear_combination h_ud
  · linear_combination h1 - c * h_uu
  · linear_combination h2 - c * h_ud
  · linear_combination h3 - (σ * c) * h_uu
  · linear_combination h4 - c * h_ud
  · linear_combination h5 - (σ * c) * h_dd
  · linear_combination h6 - (σ * c) * h_ud
  · linear_combination h7 - c * h_dd
  · linear_combination h8 - (σ * c) * h_ud

theorem sigAt_shuf (c : ℕ → ℂ) (k : ℕ) : (sigAt c k).Shuf := by
  induction k with
  | zero => exact Sig.shuf_zero
  | succ k ih => exact ih.step _ _

/-- `∫ U D dU` at node `k`. -/
def jc (c : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ m ∈ range k, c m * (uc c m * dc c m + (uc c m * sgc m * c m + c m * dc c m) / 2 +
    sgc m * c m ^ 2 / 3)

theorem sigAt_links (c : ℕ → ℂ) (k : ℕ) :
    (sigAt c k).u = uc c k ∧ (sigAt c k).d = dc c k ∧ (sigAt c k).du = ic c k ∧
      2 * (sigAt c k).ddu = qc c k ∧ (sigAt c k).udu + (sigAt c k).duu = jc c k := by
  induction k with
  | zero => simp [sigAt, Sig.zero, uc, dc, ic, qc, jc]
  | succ k ih =>
    obtain ⟨hu, hd, hi, hq, hj⟩ := ih
    have hsh := sigAt_shuf c k
    have hσ := sgc_sq k
    simp only [sigAt, Sig.step, uc, dc, ic, qc, jc, sum_range_succ]
    simp only [uc, dc, ic, qc, jc] at hu hd hi hq hj
    rw [hu, hd]
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · rw [hi]; ring
    · have hdd := hsh.h_dd
      rw [hd] at hdd
      linear_combination hq + c k * hdd + (c k ^ 3 / 3) * hσ
    · have hud := hsh.h_ud
      rw [hu, hd] at hud
      linear_combination hj + c k * hud

/-- The signature of the straight path `exp(X0 + X1)`: `U = 2`, `D = 0`. -/
def Sig.target : Sig := ⟨2, 0, 2, 0, 0, 0, 4 / 3, 0, 0, 0, 0, 0, 0, 0⟩

/-- The five conditions and the shuffle identities fix the signature. -/
theorem Sig.eq_target {S : Sig} (h : S.Shuf) (hu : S.u = 2) (hd : S.d = 0) (hdu : S.du = 0)
    (hddu : S.ddu = 0) (hj : S.udu + S.duu = 0) : S = Sig.target := by
  obtain ⟨h_uu, h_dd, h_ud, h1, h2, _, h4, h5, h6, h7, _⟩ := h
  have huu : S.uu = 2 := by linear_combination h_uu / 2 + (S.u + 2) / 2 * hu
  have hdd : S.dd = 0 := by linear_combination h_dd / 2 + S.d / 2 * hd
  have hud : S.ud = 0 := by linear_combination h_ud - hdu + S.u * hd
  have hduu : S.duu = 0 := by linear_combination -h4 - hj + S.du * hu + 2 * hdu
  have hudu : S.udu = 0 := by linear_combination hj - hduu
  have huud : S.uud = 0 := by linear_combination -h2 - hduu - hudu + S.uu * hd
  have huuu : S.uuu = 4 / 3 := by
    linear_combination -h1 / 3 + S.uu / 3 * hu + 2 / 3 * huu
  have hddd : S.ddd = 0 := by linear_combination -h5 / 3 + S.dd / 3 * hd
  have hdud : S.dud = 0 := by linear_combination -h7 - 2 * hddu + S.du * hd
  have hudd : S.udd = 0 := by linear_combination -h6 - hdud - hddu + S.u * hdd
  cases S
  simp only [Sig.target, Sig.mk.injEq]
  exact ⟨hu, hd, huu, hud, hdu, hdd, huuu, huud, hudu, hudd, hduu, hdud, hddu, hddd⟩

/-! ### The chain image of a staircase -/

/-- The `U`-coefficient of channel `p`. -/
def μc (α : ℕ → Fin 2 → ℂ) (p : ℕ) : ℂ := (α p 0 + α p 1) / 2

/-- The `D`-coefficient of channel `p`. -/
def νc (α : ℕ → Fin 2 → ℂ) (p : ℕ) : ℂ := (α p 0 - α p 1) / 2

/-- The image under `cr α` of a path of signature `S`: channel `p` is `μ_p U + ν_p D`. -/
def chainMat (α : ℕ → Fin 2 → ℂ) (S : Sig) : M4 :=
  let m0 := μc α 0; let m1 := μc α 1; let m2 := μc α 2
  let n0 := νc α 0; let n1 := νc α 1; let n2 := νc α 2
  !![1, m0 * S.u + n0 * S.d,
      m0 * m1 * S.uu + m0 * n1 * S.ud + n0 * m1 * S.du + n0 * n1 * S.dd,
      m0 * m1 * m2 * S.uuu + m0 * m1 * n2 * S.uud + m0 * n1 * m2 * S.udu + m0 * n1 * n2 * S.udd +
        n0 * m1 * m2 * S.duu + n0 * m1 * n2 * S.dud + n0 * n1 * m2 * S.ddu + n0 * n1 * n2 * S.ddd;
    0, 1, m1 * S.u + n1 * S.d,
      m1 * m2 * S.uu + m1 * n2 * S.ud + n1 * m2 * S.du + n1 * n2 * S.dd;
    0, 0, 1, m2 * S.u + n2 * S.d;
    0, 0, 0, 1]

/-- The image of `exp(c X_j)` under `cr α`. -/
def chainEx (α : ℕ → Fin 2 → ℂ) (j : Fin 2) (c : ℂ) : M4 :=
  !![1, c * α 0 j, c ^ 2 * (α 0 j * α 1 j) / 2, c ^ 3 * (α 0 j * α 1 j * α 2 j) / 6;
    0, 1, c * α 1 j, c ^ 2 * (α 1 j * α 2 j) / 2;
    0, 0, 1, c * α 2 j;
    0, 0, 0, 1]

theorem chainMat_zero (α : ℕ → Fin 2 → ℂ) : chainMat α Sig.zero = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [chainMat, Sig.zero]

theorem chainMat_mul_ex0 (α : ℕ → Fin 2 → ℂ) (S : Sig) (c : ℂ) :
    chainMat α S * chainEx α 0 c = chainMat α (S.step c 1) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [chainMat, chainEx, Sig.step, μc, νc, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem chainMat_mul_ex1 (α : ℕ → Fin 2 → ℂ) (S : Sig) (c : ℂ) :
    chainMat α S * chainEx α 1 c = chainMat α (S.step c (-1)) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [chainMat, chainEx, Sig.step, μc, νc, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The truncated exponential of a strictly upper triangular 4 x 4 matrix, cut after degree 3. -/
theorem expSum_three (A : M4) :
    ∑ n ∈ range (3 + 1), ((n.factorial : ℂ)⁻¹) • A ^ n =
      1 + A + (1 / 2 : ℂ) • A ^ 2 + (1 / 6 : ℂ) • A ^ 3 := by
  simp [sum_range_succ, Nat.factorial]

theorem cr_exp (α : ℕ → Fin 2 → ℂ) (j : Fin 2) (c : ℂ) :
    cr α (gexpTrunc 3 (c • gen j)) = chainEx α j c := by
  have h : cr α (gexpTrunc 3 (c • gen j)) =
      ∑ n ∈ range (3 + 1), ((n.factorial : ℂ)⁻¹) • cr α (c • gen j) ^ n := by
    simp only [gexpTrunc, map_sum, map_smul, map_pow]
  rw [h, map_smul, cr_gen, expSum_three]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [chainEx, chainGen, sq, pow_succ, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem cr_block (α : ℕ → Fin 2 → ℂ) (v : Fin 2 → ℂ) :
    cr α (block 3 v) = chainEx α 0 (v 0) * chainEx α 1 (v 1) := by
  rw [block, map_list_prod, List.map_ofFn]
  simp [List.ofFn_succ, Function.comp_def, cr_exp]

theorem prod_chainEx (α : ℕ → Fin 2 → ℂ) (f₀ f₁ : ℕ → ℂ) (n : ℕ) :
    (List.ofFn fun i : Fin n => chainEx α 0 (f₀ i) * chainEx α 1 (f₁ i)).prod =
      chainMat α (sigAt (cseq f₀ f₁) (2 * n)) := by
  induction n with
  | zero => simp [sigAt, chainMat_zero]
  | succ n ih =>
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, ← mul_assoc, chainMat_mul_ex0, chainMat_mul_ex1,
      show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    have h0 : cseq f₀ f₁ (2 * n) = f₀ n := by
      have e1 : 2 * n % 2 = 0 := by omega
      have e2 : 2 * n / 2 = n := by omega
      simp only [cseq, e1, e2, ite_true]
    have h1 : cseq f₀ f₁ (2 * n + 1) = f₁ n := by
      have e1 : (2 * n + 1) % 2 = 1 := by omega
      have e2 : (2 * n + 1) / 2 = n := by omega
      simp only [cseq, e1, e2, one_ne_zero, ite_false]
    have s0 : sgc (2 * n) = 1 := by simp [sgc, pow_mul]
    have s1 : sgc (2 * n + 1) = -1 := by simp [sgc, pow_succ, pow_mul]
    simp only [sigAt, h0, h1, s0, s1]

theorem cr_target (α : ℕ → Fin 2 → ℂ) :
    cr α (gexpTrunc 3 (∑ j, gen j)) = chainMat α Sig.target := by
  rw [gexpTrunc, map_sum]
  simp only [map_smul, map_pow, Fin.sum_univ_two, map_add, cr_gen]
  rw [expSum_three]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [chainMat, chainGen, Sig.target, μc, νc, sq, pow_succ, Matrix.mul_apply,
      Fin.sum_univ_four] <;> ring

/-- Lemma 7.2 of the paper: the five conditions imply order 3. -/
theorem order3_of_conds (s : ℕ) (a : Fin s → Fin 2 → ℂ) (f₀ f₁ : ℕ → ℂ)
    (hf : ∀ i : Fin s, f₀ i = a i 0 ∧ f₁ i = a i 1)
    (hU : uc (cseq f₀ f₁) (2 * s) = 2) (hD : dc (cseq f₀ f₁) (2 * s) = 0)
    (hI : ic (cseq f₀ f₁) (2 * s) = 0) (hJ : jc (cseq f₀ f₁) (2 * s) = 0)
    (hQ : qc (cseq f₀ f₁) (2 * s) = 0) :
    (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 := by
  apply mem_ghighDeg_of_cr
  intro α
  rw [map_sub, sub_eq_zero, map_list_prod, List.map_ofFn, cr_target]
  have hfun : (⇑(cr α) ∘ fun i => block 3 (a i)) =
      fun i : Fin s => chainEx α 0 (f₀ i) * chainEx α 1 (f₁ i) := by
    funext i
    rw [Function.comp_apply, cr_block, (hf i).1, (hf i).2]
  rw [hfun, prod_chainEx]
  congr 1
  obtain ⟨hu, hd, hi, hq, hj⟩ := sigAt_links (cseq f₀ f₁) (2 * s)
  exact Sig.eq_target (sigAt_shuf _ _) (hu.trans hU) (hd.trans hD) (hi.trans hI)
    (by linear_combination hq / 2 + hQ / 2) (hj.trans hJ)

end

end PositiveSplitting.Stages
