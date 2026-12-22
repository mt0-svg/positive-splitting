/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Truncated exponential and logarithm of a nilpotent element

For a `ℂ`-algebra `A` (not necessarily commutative) and `u : A` with `u ^ M = 0`:

* `nexp M u = ∑_{n<M} u^n / n!` and `nlog M g = ∑_{n<M} c_n (g - 1)^n`, `c_n` the coefficients of
  `log (1 + X)`.
* `nexp_nlog`, `nlog_nexp`: they are inverse. Proof: the truncated evaluation
  `evN M u f = ∑_{n<M} f_n u^n` of a power series is multiplicative when `u ^ M = 0`
  (`evN_mul`), and `evN M u (f.subst g) = ∑_{d<M} f_d (evN M u g)^d` (`evN_subst`); apply it to
  Mathlib's `PowerSeries.subst_exp_log` and `PowerSeries.subst_log_exp_sub_one`.
* `map_nexp`, `map_nlog`: algebra morphisms commute with both.
* `nexp_eq_exp`, `nexp_add_of_commute`, `nexp_mul_nexp_neg`: through Mathlib's `IsNilpotent.exp`.
-/

namespace PositiveSplitting.UN

open Finset PowerSeries

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The exponential series cut below `M`. -/
noncomputable def nexp (M : ℕ) (u : A) : A := ∑ n ∈ range M, ((n.factorial : ℂ)⁻¹) • u ^ n

/-- The logarithm series of `g = 1 + (g - 1)`, cut below `M`. -/
noncomputable def nlog (M : ℕ) (g : A) : A :=
  ∑ n ∈ range M, (coeff n (log ℂ)) • (g - 1) ^ n

/-- Evaluation of a power series at `u`, cut below `M`. -/
noncomputable def evN (M : ℕ) (u : A) (f : PowerSeries ℂ) : A := ∑ n ∈ range M, coeff n f • u ^ n

theorem evN_eq_aeval (M : ℕ) (u : A) (f : PowerSeries ℂ) :
    evN M u f = Polynomial.aeval u (trunc M f) := by
  rw [Polynomial.aeval_def, eval₂_trunc_eq_sum_range, evN]
  refine sum_congr rfl fun n _ => ?_
  rw [Algebra.smul_def]

theorem aeval_trunc_coe {M : ℕ} {u : A} (hu : u ^ M = 0) (p : Polynomial ℂ) :
    Polynomial.aeval u (trunc M (p : PowerSeries ℂ)) = Polynomial.aeval u p := by
  have hdvd : (Polynomial.X : Polynomial ℂ) ^ M ∣ p - trunc M (p : PowerSeries ℂ) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, coeff_trunc, ite_eq_left hd, Polynomial.coeff_coe, sub_self]
  obtain ⟨r, hr⟩ := hdvd
  have h := congrArg (Polynomial.aeval u) hr
  rw [map_sub, map_mul, map_pow, Polynomial.aeval_X, hu, zero_mul, sub_eq_zero] at h
  exact h.symm

theorem evN_mul {M : ℕ} {u : A} (hu : u ^ M = 0) (f g : PowerSeries ℂ) :
    evN M u (f * g) = evN M u f * evN M u g := by
  rw [evN_eq_aeval, evN_eq_aeval, evN_eq_aeval, ← trunc_trunc_mul_trunc, ← Polynomial.coe_mul,
    aeval_trunc_coe hu, map_mul]

theorem evN_add (M : ℕ) (u : A) (f g : PowerSeries ℂ) :
    evN M u (f + g) = evN M u f + evN M u g := by
  simp [evN, add_smul, sum_add_distrib]

theorem evN_sub (M : ℕ) (u : A) (f g : PowerSeries ℂ) :
    evN M u (f - g) = evN M u f - evN M u g := by
  simp [evN, sub_smul, sum_sub_distrib]

theorem evN_smul (M : ℕ) (u : A) (c : ℂ) (f : PowerSeries ℂ) :
    evN M u (c • f) = c • evN M u f := by
  simp [evN, smul_sum, smul_smul]

theorem evN_sum (M : ℕ) (u : A) {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℂ) :
    evN M u (∑ i ∈ s, f i) = ∑ i ∈ s, evN M u (f i) := by
  simp only [evN, map_sum, sum_smul]
  exact sum_comm

omit [Algebra ℂ A] in
/-- A ring in which `u ^ 0 = 0` is trivial. -/
theorem eq_of_pow_zero_eq_zero {u : A} (hu : u ^ 0 = 0) (a b : A) : a = b := by
  rw [pow_zero] at hu
  exact (subsingleton_of_zero_eq_one hu.symm).elim _ _

theorem evN_one {M : ℕ} (hM : 0 < M) (u : A) : evN M u 1 = 1 := by
  rw [evN, sum_eq_single 0]
  · simp
  · intro n _ hn; simp [coeff_one, hn]
  · intro h; exact absurd (mem_range.2 hM) h

theorem evN_X {M : ℕ} {u : A} (hu : u ^ M = 0) : evN M u X = u := by
  rcases Nat.lt_or_ge 1 M with hM | hM
  · rw [evN, sum_eq_single 1]
    · simp
    · intro n _ hn; simp [coeff_X, hn]
    · intro h; exact absurd (mem_range.2 hM) h
  · have : u = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hM with h | h
      · subst h; exact eq_of_pow_zero_eq_zero hu _ _
      · subst h; simpa using hu
    rw [this]
    interval_cases M <;> simp [evN]

theorem evN_pow {M : ℕ} {u : A} (hu : u ^ M = 0) (f : PowerSeries ℂ) (d : ℕ) :
    evN M u (f ^ d) = evN M u f ^ d := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; exact eq_of_pow_zero_eq_zero hu _ _
  induction d with
  | zero => simp [evN_one hM]
  | succ d ih => rw [pow_succ, evN_mul hu, ih, pow_succ]

/-- `evN` only reads the coefficients below `M`. -/
theorem evN_congr {M : ℕ} (u : A) {f g : PowerSeries ℂ} (h : ∀ n < M, coeff n f = coeff n g) :
    evN M u f = evN M u g :=
  sum_congr rfl fun n hn => by rw [h n (mem_range.1 hn)]

theorem coeff_pow_of_lt {g : PowerSeries ℂ} (hg : constantCoeff g = 0) {e d : ℕ} (h : e < d) :
    coeff e (g ^ d) = 0 := by
  have hX : X ∣ g := by rwa [X_dvd_iff]
  obtain ⟨r, hr⟩ := pow_dvd_pow_of_dvd hX d
  rw [hr, coeff_X_pow_mul', ite_eq_right (by omega)]

theorem evN_subst {M : ℕ} {u : A} (hu : u ^ M = 0) {g : PowerSeries ℂ}
    (hg : constantCoeff g = 0) (f : PowerSeries ℂ) :
    evN M u (f.subst g) = ∑ d ∈ range M, coeff d f • evN M u g ^ d := by
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  have h1 : evN M u (f.subst g) = evN M u ((trunc M f : PowerSeries ℂ).subst g) := by
    refine evN_congr u fun e he => ?_
    rw [coeff_subst' hs, coeff_subst' hs]
    refine finsum_congr fun d => ?_
    rcases Nat.lt_or_ge d M with hd | hd
    · rw [Polynomial.coeff_coe, coeff_trunc, ite_eq_left hd]
    · rw [coeff_pow_of_lt hg (by omega), smul_zero, smul_zero]
  have h2 : (trunc M f : PowerSeries ℂ).subst g = ∑ d ∈ range M, coeff d f • g ^ d := by
    rw [subst_coe hs, Polynomial.aeval_def, eval₂_trunc_eq_sum_range]
    simp only [Algebra.smul_def]
  rw [h1, h2, evN_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [evN_smul, evN_pow hu]

theorem coeff_exp_eq (n : ℕ) : coeff n (exp ℂ) = ((n.factorial : ℂ)⁻¹) := by
  rw [coeff_exp]; simp

theorem nexp_eq_evN (M : ℕ) (u : A) : nexp M u = evN M u (exp ℂ) := by
  refine sum_congr rfl fun n _ => ?_
  rw [coeff_exp_eq]

theorem nlog_one_add (M : ℕ) (u : A) : nlog M (1 + u) = evN M u (log ℂ) := by
  simp [nlog, evN]

/-- `nexp` and `nlog` are inverse: `exp (log (1 + u)) = 1 + u` for `u ^ M = 0`. -/
theorem nexp_nlog {M : ℕ} {u : A} (hu : u ^ M = 0) : nexp M (nlog M (1 + u)) = 1 + u := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; exact eq_of_pow_zero_eq_zero hu _ _
  have h := congrArg (evN M u) (subst_exp_log ℂ)
  rw [evN_subst hu constantCoeff_log, evN_add, evN_X hu, evN_one hM] at h
  refine Eq.trans ?_ h
  rw [nlog_one_add, nexp]
  refine sum_congr rfl fun n _ => ?_
  rw [coeff_exp_eq]

/-- `nexp` and `nlog` are inverse: `log (exp u) = u` for `u ^ M = 0`. -/
theorem nlog_nexp {M : ℕ} {u : A} (hu : u ^ M = 0) : nlog M (nexp M u) = u := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; exact eq_of_pow_zero_eq_zero hu _ _
  have h0 : constantCoeff (exp ℂ - 1) = 0 := by simp [constantCoeff_exp]
  have h := congrArg (evN M u) (subst_log_exp_sub_one ℂ)
  rw [evN_subst hu h0, evN_X hu, evN_sub, evN_one hM, ← nexp_eq_evN] at h
  exact h

theorem nexp_nlog' {M : ℕ} {g : A} (hg : (g - 1) ^ M = 0) : nexp M (nlog M g) = g := by
  have h := nexp_nlog hg
  rwa [add_sub_cancel] at h

/-! ### Algebra morphisms -/

theorem map_nexp {B : Type*} [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (M : ℕ) (u : A) :
    φ (nexp M u) = nexp M (φ u) := by
  simp [nexp, map_sum, map_smul, map_pow]

theorem map_nlog {B : Type*} [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (M : ℕ) (g : A) :
    φ (nlog M g) = nlog M (φ g) := by
  rw [nlog, nlog, map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [map_smul, map_pow, map_sub, map_one]

/-! ### Through Mathlib's `IsNilpotent.exp` -/

theorem nexp_eq_exp {M : ℕ} {u : A} (hu : u ^ M = 0) :
    letI : Module ℚ A := Module.compHom A (algebraMap ℚ ℂ)
    nexp M u = IsNilpotent.exp u := by
  let : Module ℚ A := Module.compHom A (algebraMap ℚ ℂ)
  rw [IsNilpotent.exp_eq_sum hu, nexp]
  refine sum_congr rfl fun n _ => ?_
  change _ = (algebraMap ℚ ℂ (n.factorial : ℚ)⁻¹) • u ^ n
  rw [map_inv₀, map_natCast]

theorem nexp_add_of_commute {M : ℕ} {a b : A} (ha : a ^ M = 0) (hb : b ^ M = 0)
    (hab : (a + b) ^ M = 0) (h : Commute a b) : nexp M (a + b) = nexp M a * nexp M b := by
  let : Module ℚ A := Module.compHom A (algebraMap ℚ ℂ)
  rw [nexp_eq_exp ha, nexp_eq_exp hb, nexp_eq_exp hab]
  exact IsNilpotent.exp_add_of_commute h ⟨_, ha⟩ ⟨_, hb⟩

theorem nexp_zero {M : ℕ} (hM : 0 < M) : nexp M (0 : A) = 1 := by
  rw [nexp, sum_eq_single 0]
  · simp
  · intro n _ hn; simp [zero_pow hn]
  · intro h; exact absurd (mem_range.2 hM) h

theorem nexp_mul_nexp_neg {M : ℕ} {u : A} (hu : u ^ M = 0) : nexp M u * nexp M (-u) = 1 := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; exact eq_of_pow_zero_eq_zero hu _ _
  have hn : (-u) ^ M = 0 := by rw [neg_pow, hu, mul_zero]
  rw [← nexp_add_of_commute hu hn (by rw [add_neg_cancel, zero_pow hM.ne']) (Commute.neg_right
    (Commute.refl u)), add_neg_cancel, nexp_zero hM]

theorem nexp_neg_mul_nexp {M : ℕ} {u : A} (hu : u ^ M = 0) : nexp M (-u) * nexp M u = 1 := by
  have hn : (-u) ^ M = 0 := by rw [neg_pow, hu, mul_zero]
  have h := nexp_mul_nexp_neg hn
  rwa [neg_neg] at h

/-- The cut-off does not matter once it is past the nilpotency index. -/
theorem nexp_of_le {M K : ℕ} {u : A} (hu : u ^ M = 0) (hMK : M ≤ K) : nexp K u = nexp M u := by
  rw [nexp, nexp, ← sum_range_add_sum_Ico _ hMK, add_eq_left]
  refine sum_eq_zero fun n hn => ?_
  rw [mem_Ico] at hn
  rw [← Nat.add_sub_cancel' hn.1, pow_add, hu, zero_mul, smul_zero]

end PositiveSplitting.UN
