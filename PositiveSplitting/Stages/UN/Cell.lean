/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.UN.Tele
public import PositiveSplitting.Stages.UN.Reg

@[expose] public section

/-!
# The rescaled cells (Section 8 of the paper)

A null cell (`NullCell`): positive reals `l b j` with column sums `1` and
`∏_b ∏_j exp(l_bj Z_j) = 1`. For `T ∈ ℂ` and values `u ∈ ℂ^k`, the rescaled cell is
`C̃(T, u) = ∏_{b,j} exp(l_bj (1 + T u_j)(T Y/k + Z_j))` (`cellT`), the image under `σ_{1/T}` of a
staircase cell with step `T` and slow profile `T u`, before the dilation by `λ`.

* Route choice D2 (no division by `T`): `C̃ = 1 + T S` with `S = cS` explicit (`cellT_eq`), from the
  telescoping identities; `γ1 = ∑_n c_n T^(n-1) S^n` (`gam`) with `T γ1 = log C̃` (`smul_gam`) and
  `C̃ = exp(T γ1)` (`texp_smul_gam`).
* `gam_mem_lieL` (`T ≠ 0`): `γ1` is a Lie element, by (BCH-q).
* `proj_one_gam`: the degree one part of `γ1` is `Y + ∑_j u_j Z_j` when `∑_j u_j = 0`, for every `T`.
-/

namespace PositiveSplitting.UN

open Finset

variable {k N : ℕ}

/-- A null cell. -/
structure NullCell (k N : ℕ) where
  /-- The number of blocks. -/
  m : ℕ
  /-- The coefficients. -/
  l : Fin m → Fin k → ℝ
  pos : ∀ b j, 0 < l b j
  sum_one : ∀ j, ∑ b, l b j = 1
  prod_one : (List.ofFn fun b => (List.ofFn fun j => texp k N ((l b j : ℂ) • zl k N j)).prod).prod = 1

/-- The flattened index list `(b, j)` of a cell, `b` outer. -/
def cidx (m k : ℕ) : List (Fin m × Fin k) :=
  (List.finRange m).flatMap fun b => (List.finRange k).map fun j => (b, j)

theorem prod_flatMap' {α M : Type*} [Monoid M] (L : List α) (g : α → List M) :
    (L.flatMap g).prod = (L.map fun a => (g a).prod).prod := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.flatMap_cons, List.prod_append, ih, List.map_cons, List.prod_cons]

theorem sum_flatMap' {α M : Type*} [AddMonoid M] (L : List α) (g : α → List M) :
    (L.flatMap g).sum = (L.map fun a => (g a).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem prod_cidx {M : Type*} [Monoid M] (m k : ℕ) (f : Fin m × Fin k → M) :
    ((cidx m k).map f).prod = (List.ofFn fun b => (List.ofFn fun j => f (b, j)).prod).prod := by
  rw [cidx, List.map_flatMap, prod_flatMap', List.ofFn_eq_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  rw [List.map_map, List.ofFn_eq_map]
  rfl

theorem sum_cidx {M : Type*} [AddCommMonoid M] (m k : ℕ) (f : Fin m × Fin k → M) :
    ((cidx m k).map f).sum = ∑ b, ∑ j, f (b, j) := by
  rw [cidx, List.map_flatMap, sum_flatMap']
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  refine sum_congr rfl fun b _ => ?_
  rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  rfl

variable (C : NullCell k N)

/-- `A_i = l_bj Z_j`, the exponent at `T = 0`. -/
noncomputable def cA (i : Fin C.m × Fin k) : TA k N := (C.l i.1 i.2 : ℂ) • zl k N i.2

/-- `β_i = l_bj ((1 + T u_j) Y/k + u_j Z_j)`, so that the exponent is `A_i + T β_i`. -/
noncomputable def cB (T : ℂ) (u : Fin k → ℂ) (i : Fin C.m × Fin k) : TA k N :=
  (C.l i.1 i.2 : ℂ) • ((1 + T * u i.2) • ((k : ℂ)⁻¹ • ysum k N) + u i.2 • zl k N i.2)

/-- The exponent `l_bj (1 + T u_j)(T Y/k + Z_j) = A_i + T β_i`. -/
noncomputable def cE (T : ℂ) (u : Fin k → ℂ) (i : Fin C.m × Fin k) : TA k N :=
  cA C i + T • cB C T u i

/-- The rescaled cell. -/
noncomputable def cellT (T : ℂ) (u : Fin k → ℂ) : TA k N :=
  ((cidx C.m k).map fun i => texp k N (cE C T u i)).prod

/-- The telescoped quotient, recursively over a list of indices. -/
noncomputable def cS (T : ℂ) (u : Fin k → ℂ) : List (Fin C.m × Fin k) → TA k N
  | [] => 0
  | i :: l => nexpDiff (N + 1) (cA C i) (cB C T u i) T * (l.map fun i => texp k N (cA C i)).prod +
      texp k N (cE C T u i) * cS T u l

theorem cS_spec (T : ℂ) (u : Fin k → ℂ) (l : List (Fin C.m × Fin k)) :
    (l.map fun i => texp k N (cE C T u i)).prod - (l.map fun i => texp k N (cA C i)).prod =
      T • cS C T u l := by
  induction l with
  | nil => simp [cS]
  | cons i l ih =>
    have hi : texp k N (cE C T u i) - texp k N (cA C i) =
        T • nexpDiff (N + 1) (cA C i) (cB C T u i) T :=
      nexp_add_smul_sub (N + 1) (cA C i) (cB C T u i) T
    simp only [List.map_cons, List.prod_cons, cS]
    rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← hi, ← ih]
    noncomm_ring

theorem prod_texp_cA : ((cidx C.m k).map fun i => texp k N (cA C i)).prod = 1 := by
  rw [prod_cidx]; exact C.prod_one

/-- `S(T, u)`. -/
noncomputable def cSS (T : ℂ) (u : Fin k → ℂ) : TA k N := cS C T u (cidx C.m k)

theorem cellT_eq (T : ℂ) (u : Fin k → ℂ) : cellT C T u = 1 + T • cSS C T u := by
  have h := cS_spec C T u (cidx C.m k)
  rw [prod_texp_cA] at h
  rw [cSS, ← h, cellT]; abel

/-! ### Membership in the filtration -/

theorem cA_mem (i : Fin C.m × Fin k) : cA C i ∈ lieL k N :=
  Submodule.smul_mem _ _ (zl_mem_lieL i.2)

theorem cB_mem (T : ℂ) (u : Fin k → ℂ) (i : Fin C.m × Fin k) : cB C T u i ∈ lieL k N :=
  Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ysum_mem_lieL))
    (Submodule.smul_mem _ _ (zl_mem_lieL i.2)))

theorem cE_mem (T : ℂ) (u : Fin k → ℂ) (i : Fin C.m × Fin k) : cE C T u i ∈ lieL k N :=
  add_mem (cA_mem C i) (Submodule.smul_mem _ _ (cB_mem C T u i))

theorem nexpDiff_mem {a b : TA k N} (_ha : a ∈ tfil k N 1) (hb : b ∈ tfil k N 1) (M : ℕ) (t : ℂ) :
    nexpDiff M a b t ∈ tfil k N 1 := by
  refine sum_mem fun n _ => Submodule.smul_mem _ _ (sum_mem fun i _ => ?_)
  exact (taFil k N).mul_mem_right _ ((taFil k N).mul_mem_left _ hb)

theorem prod_texp_sub_one_mem' (l : List (TA k N)) (hl : ∀ x ∈ l, x ∈ tfil k N 1) :
    (l.map (texp k N)).prod - 1 ∈ tfil k N 1 :=
  (taFil k N).prod_nexp_sub_one_mem (Nat.succ_pos N) l hl

theorem cS_mem (T : ℂ) (u : Fin k → ℂ) (l : List (Fin C.m × Fin k)) :
    cS C T u l ∈ tfil k N 1 := by
  induction l with
  | nil => exact zero_mem _
  | cons i l ih =>
    refine add_mem ((taFil k N).mul_mem_right _ (nexpDiff_mem (lieL_le_tfil (cA_mem C i))
      (lieL_le_tfil (cB_mem C T u i)) _ _)) ((taFil k N).mul_mem_left _ ih)

theorem cSS_mem (T : ℂ) (u : Fin k → ℂ) : cSS C T u ∈ tfil k N 1 := cS_mem C T u _

/-! ### `γ1` -/

/-- `γ1 = ∑_{n ≥ 1} c_n T^(n-1) S^n`, `c_n` the coefficients of `log (1 + X)`. -/
noncomputable def gam (T : ℂ) (u : Fin k → ℂ) : TA k N :=
  ∑ n ∈ range (N + 1), PowerSeries.coeff n (PowerSeries.log ℂ) • (T ^ (n - 1) • cSS C T u ^ n)

theorem smul_gam (T : ℂ) (u : Fin k → ℂ) : T • gam C T u = nlog (N + 1) (cellT C T u) := by
  rw [gam, nlog, cellT_eq, add_sub_cancel_left, smul_sum]
  refine sum_congr rfl fun n _ => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [smul_comm T, smul_smul T, ← pow_succ', Nat.sub_add_cancel hn, smul_pow]

theorem texp_smul_gam (T : ℂ) (u : Fin k → ℂ) : texp k N (T • gam C T u) = cellT C T u := by
  rw [smul_gam, texp_eq_nexp]
  refine nexp_nlog' ((taFil k N).pow_eq_zero ?_)
  have h : (((cidx C.m k).map fun i => cE C T u i).map (texp k N)).prod - 1 ∈ tfil k N 1 :=
    prod_texp_sub_one_mem' _ fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact lieL_le_tfil (cE_mem C T u i)
  rw [List.map_map] at h
  exact h

/-- For `T ≠ 0`, `γ1` is a Lie element (BCH-q). -/
theorem gam_mem_lieL {T : ℂ} (hT : T ≠ 0) (u : Fin k → ℂ) : gam C T u ∈ lieL k N := by
  have h : T • gam C T u ∈ lieL k N := by
    have h := nlog_prod_texp_mem_lieL ((cidx C.m k).map fun i => cE C T u i) fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact cE_mem C T u i
    rw [List.map_map] at h
    rw [smul_gam, cellT]
    exact h
  have := Submodule.smul_mem _ T⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hT, one_smul] at this

/-! ### The degree one part of `γ1` -/

omit C in
theorem proj_one_mul_right {x g : TA k N} (hx : x ∈ tfil k N 1) (hg : g - 1 ∈ tfil k N 1) :
    proj k N 1 (x * g) = proj k N 1 x := by
  have h : x * g = x + x * (g - 1) := by noncomm_ring
  rw [h, map_add, proj_eq_zero_of_mem_tfil ((taFil k N).mul_mem hx hg) (by norm_num), add_zero]

omit C in
theorem proj_one_mul_left {x g : TA k N} (hx : x ∈ tfil k N 1) (hg : g - 1 ∈ tfil k N 1) :
    proj k N 1 (g * x) = proj k N 1 x := by
  have h : g * x = x + (g - 1) * x := by noncomm_ring
  rw [h, map_add, proj_eq_zero_of_mem_tfil ((taFil k N).mul_mem hg hx) (by norm_num), add_zero]

omit C in
theorem proj_one_nexpDiff {a b : TA k N} (ha : a ∈ tfil k N 1) (hb : b ∈ tfil k N 1) (t : ℂ) :
    proj k N 1 (nexpDiff (N + 1) a b t) = proj k N 1 b := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [proj_eq_zero_of_lt (by norm_num), proj_eq_zero_of_lt (by norm_num)]
  have hx : a + t • b ∈ tfil k N 1 := add_mem ha (Submodule.smul_mem _ _ hb)
  rw [nexpDiff, map_sum, sum_eq_single 1]
  · simp
  · intro n _ hn1
    rw [map_smul, map_sum, sum_eq_zero, smul_zero]
    intro i hi
    rw [mem_range] at hi
    refine proj_eq_zero_of_mem_tfil (d := 2) ?_ (by norm_num)
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [pow_zero, one_mul]
      have hj : 1 ≤ n - 1 - 0 := by omega
      have := (taFil k N).mul_mem hb ((taFil k N).pow_mem_of_mem ha (n := n - 1 - 0) (by omega))
      exact (taFil k N).anti (by norm_num) this
    · have h1 := (taFil k N).mul_mem ((taFil k N).pow_mem_of_mem hx hi0) hb
      exact (taFil k N).mul_mem_right _ h1
  · intro h; exact absurd (mem_range.2 (by omega)) h

theorem proj_one_cS (T : ℂ) (u : Fin k → ℂ) (l : List (Fin C.m × Fin k)) :
    proj k N 1 (cS C T u l) = (l.map fun i => proj k N 1 (cB C T u i)).sum := by
  induction l with
  | nil => simp [cS]
  | cons i l ih =>
    have hH : (l.map fun i => texp k N (cA C i)).prod - 1 ∈ tfil k N 1 := by
      have h := prod_texp_sub_one_mem' (l.map fun i => cA C i) fun x hx => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact lieL_le_tfil (cA_mem C j)
      rwa [List.map_map] at h
    have hg : texp k N (cE C T u i) - 1 ∈ tfil k N 1 :=
      texp_sub_one_mem (lieL_le_tfil (cE_mem C T u i))
    have hA := lieL_le_tfil (cA_mem C i)
    have hB := lieL_le_tfil (cB_mem C T u i)
    rw [cS, map_add, proj_one_mul_right (nexpDiff_mem hA hB _ _) hH, proj_one_nexpDiff hA hB,
      proj_one_mul_left (cS_mem C T u l) hg, ih, List.map_cons, List.sum_cons]

theorem proj_one_gam (T : ℂ) (u : Fin k → ℂ) : proj k N 1 (gam C T u) = proj k N 1 (cSS C T u) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [proj_eq_zero_of_lt (by norm_num), proj_eq_zero_of_lt (by norm_num)]
  rw [gam, map_sum, sum_eq_single 1]
  · simp
  · intro n _ hn1
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · rw [map_smul, map_smul, proj_eq_zero_of_mem_tfil (d := 2) ((taFil k N).anti
        (show 2 ≤ n by omega) ((taFil k N).pow_mem (cSS_mem C T u) n)) (by norm_num), smul_zero,
        smul_zero]
  · intro h; exact absurd (mem_range.2 (by omega)) h

theorem sum_zl_all : ∑ j, zl k N j = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  simp only [zl, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hk.ne'),
    one_smul, ysum, sub_self]

theorem sum_cB (T : ℂ) (u : Fin k → ℂ) :
    ((cidx C.m k).map fun i => cB C T u i).sum =
      (∑ j, (1 + T * u j)) • ((k : ℂ)⁻¹ • ysum k N) + xz k N u := by
  rw [sum_cidx, sum_comm]
  simp only [cB, ← sum_smul]
  rw [xz, sum_smul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h := C.sum_one j
  have h' : (∑ b, (C.l b j : ℂ)) = 1 := by exact_mod_cast h
  rw [h', one_smul, add_smul]

omit C in
theorem xw_mem_tgr (w : Fin k → ℂ) : xw k N w ∈ tgr k N 1 :=
  add_mem ysum_mem_tgr (sum_mem fun j _ => Submodule.smul_mem _ _ (zl_mem_tgr j))

/-- The degree one part of `γ1(T, u)` is `X(u)` when `∑_j u_j = 0`, for every `T`. -/
theorem proj_one_gam_eq (hk : k ≠ 0) (T : ℂ) {u : Fin k → ℂ} (hu : ∑ j, u j = 0) :
    proj k N 1 (gam C T u) = xw k N u := by
  rw [proj_one_gam, cSS, proj_one_cS]
  have e : ((cidx C.m k).map fun i => proj k N 1 (cB C T u i)).sum =
      proj k N 1 ((cidx C.m k).map fun i => cB C T u i).sum := by
    rw [map_list_sum, List.map_map]; rfl
  rw [e, sum_cB]
  have hs : ∑ j, (1 + T * u j) = (k : ℂ) := by
    rw [sum_add_distrib, ← mul_sum, hu, mul_zero, add_zero, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hs, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hk), one_smul, ← xw]
  rw [proj_of_mem_tgr (xw_mem_tgr u), ite_eq_left rfl]

end PositiveSplitting.UN
