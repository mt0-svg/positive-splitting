/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Chain

@[expose] public section

/-!
# The family of Theorem 7.1 and its closed forms

Section 7 of the paper, (q, r) = (82, 12): `s = 82 n` cells `exp(a_j X0) exp(b_j X1)`,
`a_j = λ_j (1 + y u_j + w φ_j)`, `b_j = a_{s+1-j}`, `λ_1 = 1/2`, `λ_j = 1` otherwise, `u_j` the
even bang-bang profile read off by index (switches after `J = 12 n`, `s/2`, `s - J + 1`), `φ_j = ±1`
on the two halves. With `p = 1 + y + w`, `q = 1 - y - w`, `r = 1 + y - w`, `t = 1 - y + w`, the cells
come in 8 blocks on which `(a, b)` is constant (0-indexed cells, `h = s/2 = 41 n`):

| cells | `[0, 1)` | `[1, J-1)` | `[J-1, J)` | `[J, h)` | `[h, s-J)` | `[s-J, s-J+1)` | `[s-J+1, s-1)` | `[s-1, s)` |
| `(a, b)` | `(p/2, q)` | `(p, q)` | `(p, r)` | `(t, r)` | `(r, t)` | `(r, p)` | `(q, p)` | `(q, p/2)` |

* `st5`: the five staircase quantities `U`, `D`, `∫ D dU`, `∫ U D dU`, `∫ D^2 dU` at a node;
  `st5_block`: over a block of `m` equal cells they are polynomials in `m` (`block5`, closed forms
  computed with PARI/GP and proved here by induction).
* `fam_st5`: the composition over the 8 blocks: `U(end) = 2 κ`, `D(end) = 0`,
  `∫ U D dU = κ ∫ D dU` with `κ = Σ a = 82 n - 1/2 + (3 y - w)/2`, and
  `∫ D dU`, `∫ D^2 dU` the polynomials `famI`, `famQ` of `block.out`.
* `famI_scaled`, `famQ_scaled`: with `e = 1/n`, `y = e Y`, `w = e W`, they are `n G2(Y, W, e)` and
  `n G3(Y, W, e)`, the scaled system `G` of `upperx.gp`.
* `st5_scale`: the quantities are homogeneous of degrees 1, 1, 2, 3, 3.
-/

namespace PositiveSplitting.Stages

open Finset

noncomputable section

/-! ### Five staircase quantities -/

/-- `U`, `D`, `∫ D dU`, `∫ U D dU`, `∫ D^2 dU`. -/
structure Q5 where
  u : ℂ
  d : ℂ
  i : ℂ
  k : ℂ
  q : ℂ

/-- One segment of coefficient `c` and sign `σ`. -/
def seg5 (S : Q5) (c σ : ℂ) : Q5 :=
  ⟨S.u + c, S.d + σ * c, S.i + c * (S.d + σ * c / 2),
    S.k + c * (S.u * S.d + (S.u * σ * c + c * S.d) / 2 + σ * c ^ 2 / 3),
    S.q + c * (S.d ^ 2 + σ * c * S.d + c ^ 2 / 3)⟩

/-- The five quantities at node `k`. -/
def st5 (c : ℕ → ℂ) (k : ℕ) : Q5 := ⟨uc c k, dc c k, ic c k, jc c k, qc c k⟩

theorem st5_zero (c : ℕ → ℂ) : st5 c 0 = ⟨0, 0, 0, 0, 0⟩ := by
  simp [st5, uc, dc, ic, jc, qc]

theorem st5_succ (c : ℕ → ℂ) (k : ℕ) : st5 c (k + 1) = seg5 (st5 c k) (c k) (sgc k) := by
  simp only [st5, seg5, uc, dc, ic, jc, qc, sum_range_succ]

/-- One cell `exp(a X0) exp(b X1)`. -/
def cell5 (S : Q5) (a b : ℂ) : Q5 := seg5 (seg5 S a 1) b (-1)

theorem st5_cell (f₀ f₁ : ℕ → ℂ) (i : ℕ) :
    st5 (cseq f₀ f₁) (2 * (i + 1)) = cell5 (st5 (cseq f₀ f₁) (2 * i)) (f₀ i) (f₁ i) := by
  have h0 : cseq f₀ f₁ (2 * i) = f₀ i := by
    have e1 : 2 * i % 2 = 0 := by omega
    have e2 : 2 * i / 2 = i := by omega
    simp only [cseq, e1, e2, ite_true]
  have h1 : cseq f₀ f₁ (2 * i + 1) = f₁ i := by
    have e1 : (2 * i + 1) % 2 = 1 := by omega
    have e2 : (2 * i + 1) / 2 = i := by omega
    simp only [cseq, e1, e2, one_ne_zero, ite_false]
  have s0 : sgc (2 * i) = 1 := by simp [sgc, pow_mul]
  have s1 : sgc (2 * i + 1) = -1 := by simp [sgc, pow_succ, pow_mul]
  rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, st5_succ, st5_succ, h0, h1, s0, s1, cell5]

/-- The five quantities after `m` equal cells `(a, b)` from the state `S`. -/
def block5 (S : Q5) (a b m : ℂ) : Q5 :=
  ⟨S.u + (m * a + m * b),
    S.d + (m * a - m * b),
    (m * a + m * b) * S.d + (S.i + (1 / 2 * m ^ 2 * a ^ 2 + m * b * a - 1 / 2 * m ^ 2 * b ^ 2)),
    ((m * a + m * b) * S.d + (1 / 2 * m ^ 2 * a ^ 2 + m * b * a - 1 / 2 * m ^ 2 * b ^ 2)) * S.u +
      ((1 / 2 * m ^ 2 * a ^ 2 + m ^ 2 * b * a + 1 / 2 * m ^ 2 * b ^ 2) * S.d +
        (S.k + (1 / 3 * m ^ 3 * a ^ 3 + (1 / 3 * m ^ 3 + 1 / 2 * m ^ 2 + 1 / 6 * m) * b * a ^ 2 +
          (-1 / 3 * m ^ 3 + 1 / 2 * m ^ 2 - 1 / 6 * m) * b ^ 2 * a - 1 / 3 * m ^ 3 * b ^ 3))),
    (m * a + m * b) * S.d ^ 2 + (m ^ 2 * a ^ 2 + 2 * m * b * a - m ^ 2 * b ^ 2) * S.d +
      (S.q + (1 / 3 * m ^ 3 * a ^ 3 + (-1 / 3 * m ^ 3 + m ^ 2 + 1 / 3 * m) * b * a ^ 2 +
        (-1 / 3 * m ^ 3 - m ^ 2 + 1 / 3 * m) * b ^ 2 * a + 1 / 3 * m ^ 3 * b ^ 3))⟩

theorem block5_zero (S : Q5) (a b : ℂ) : block5 S a b 0 = S := by
  cases S
  simp only [block5, Q5.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem block5_succ (S : Q5) (a b m : ℂ) : block5 S a b (m + 1) = cell5 (block5 S a b m) a b := by
  simp only [block5, cell5, seg5, Q5.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem st5_block (f₀ f₁ : ℕ → ℂ) (lo m : ℕ) (a b : ℂ)
    (h : ∀ i, lo ≤ i → i < lo + m → f₀ i = a ∧ f₁ i = b) :
    st5 (cseq f₀ f₁) (2 * (lo + m)) = block5 (st5 (cseq f₀ f₁) (2 * lo)) a b m := by
  induction m with
  | zero => simp [block5_zero]
  | succ m ih =>
    rw [show lo + (m + 1) = lo + m + 1 by ring, st5_cell,
      ih (fun i h1 h2 => h i h1 (by omega)), (h (lo + m) (by omega) (by omega)).1,
      (h (lo + m) (by omega) (by omega)).2, Nat.cast_succ, block5_succ]

/-! ### The family -/

/-- The `X0` coefficients `a_{i+1}` of the family, cell `i` (0-indexed), before normalisation. -/
def famA (n : ℕ) (y w : ℂ) (i : ℕ) : ℂ :=
  if i = 0 then (1 + y + w) / 2 else if i < 12 * n then 1 + y + w
  else if i < 41 * n then 1 - y + w else if i < 70 * n + 1 then 1 + y - w else 1 - y - w

/-- The `X1` coefficients `b_{i+1} = a_{s-i}` of the family. -/
def famB (n : ℕ) (y w : ℂ) (i : ℕ) : ℂ :=
  if i + 1 < 12 * n then 1 - y - w else if i < 41 * n then 1 + y - w
  else if i < 70 * n then 1 - y + w else if i + 1 < 82 * n then 1 + y + w else (1 + y + w) / 2

/-- `κ = Σ a = 82 n - 1/2 + (3 y - w)/2`. -/
def famK (n : ℕ) (y w : ℂ) : ℂ := 82 * n - 1 / 2 + 3 / 2 * y - 1 / 2 * w

/-- `∫ D dU` of the family (`block.out`, `I`). -/
def famI (n : ℕ) (y w : ℂ) : ℂ :=
  (14 * n - 23 / 4) * y ^ 2 + (-4 * n ^ 2 + (164 * w - 314) * n + (-3 / 2 * w - 3 / 2)) * y +
    (6724 * w * n ^ 2 + (-82 * w ^ 2 - 82 * w) * n + (1 / 4 * w ^ 2 + 1 / 2 * w + 1 / 4))

/-- `∫ D^2 dU` of the family (`block.out`, `Q`). -/
def famQ (n : ℕ) (y w : ℂ) : ℂ :=
  (2308 * n ^ 2 + 26 * n + 41 / 4) * y ^ 3 +
    (133904 / 3 * n ^ 3 + (-4428 * w + 2324) * n ^ 2 + (-834 * w + 2005 / 3) * n +
      (23 / 4 * w + 23 / 4)) * y ^ 2 +
    (-324256 / 3 * w * n ^ 3 + (13452 * w ^ 2 - 31312 * w) * n ^ 2 + (150 * w ^ 2 + 586 / 3 * w) * n +
      (3 / 4 * w ^ 2 + 3 / 2 * w + 3 / 4)) * y +
    (1102736 / 3 * w ^ 2 * n ^ 3 + (-6724 * w ^ 3 - 6724 * w ^ 2) * n ^ 2 +
      (82 * w ^ 3 + 205 / 3 * w ^ 2 + 41 / 3) * n + (-1 / 12 * w ^ 3 - 1 / 4 * w ^ 2 - 1 / 4 * w - 1 / 12))

theorem fam_st5 (n : ℕ) (hn : 1 ≤ n) (y w : ℂ) :
    st5 (cseq (famA n y w) (famB n y w)) (2 * (82 * n)) =
      ⟨2 * famK n y w, 0, famI n y w, famK n y w * famI n y w, famQ n y w⟩ := by
  set f₀ := famA n y w
  set f₁ := famB n y w
  set p := 1 + y + w
  set q := 1 - y - w
  set r := 1 + y - w
  set t := 1 - y + w
  have b1 := st5_block f₀ f₁ 0 1 (p / 2) q (fun i h1 h2 => by
    simp only [f₀, f₁, famA, famB]; constructor <;> split_ifs <;> first | rfl | omega)
  have b2 := st5_block f₀ f₁ 1 (12 * n - 2) p q (fun i h1 h2 => by
    simp only [f₀, f₁, famA, famB]; constructor <;> split_ifs <;> first | rfl | omega)
  have b3 := st5_block f₀ f₁ (12 * n - 1) 1 p r (fun i h1 h2 => by
    simp only [f₀, f₁, famA, famB]; constructor <;> split_ifs <;> first | rfl | omega)
  have b4 := st5_block f₀ f₁ (12 * n) (29 * n) t r (fun i h1 h2 => by
    simp only [f₀, f₁, famA, famB]; constructor <;> split_ifs <;> first | rfl | omega)
  have b5 := st5_block f₀ f₁ (41 * n) (29 * n) r t (fun i h1 h2 => by
    simp only [f₀, f₁, famA, famB]; constructor <;> split_ifs <;> first | rfl | omega)
  have b6 := st5_block f₀ f₁ (70 * n) 1 r p (fun i h1 h2 => by
    simp only [f₀, f₁, famA, famB]; constructor <;> split_ifs <;> first | rfl | omega)
  have b7 := st5_block f₀ f₁ (70 * n + 1) (12 * n - 2) q p (fun i h1 h2 => by
    simp only [f₀, f₁, famA, famB]; constructor <;> split_ifs <;> first | rfl | omega)
  have b8 := st5_block f₀ f₁ (82 * n - 1) 1 q (p / 2) (fun i h1 h2 => by
    simp only [f₀, f₁, famA, famB]; constructor <;> split_ifs <;> first | rfl | omega)
  rw [show 0 + 1 = 1 by rfl] at b1
  rw [show 1 + (12 * n - 2) = 12 * n - 1 by omega] at b2
  rw [show 12 * n - 1 + 1 = 12 * n by omega] at b3
  rw [show 12 * n + 29 * n = 41 * n by ring] at b4
  rw [show 41 * n + 29 * n = 70 * n by ring] at b5
  rw [show 70 * n + 1 + (12 * n - 2) = 82 * n - 1 by omega] at b7
  rw [show 82 * n - 1 + 1 = 82 * n by omega] at b8
  rw [b8, b7, b6, b5, b4, b3, b2, b1, show 2 * 0 = 0 by rfl, st5_zero]
  have c1 : ((12 * n - 2 : ℕ) : ℂ) = 12 * (n : ℂ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c2 : ((29 * n : ℕ) : ℂ) = 29 * (n : ℂ) := by push_cast; ring
  rw [c1, c2]
  simp only [block5, famK, famI, famQ, Q5.mk.injEq, p, q, r, t, Nat.cast_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-! ### Homogeneity -/

/-- Scaling of the five quantities: degrees 1, 1, 2, 3, 3. -/
def scale5 (l : ℂ) (S : Q5) : Q5 := ⟨l * S.u, l * S.d, l ^ 2 * S.i, l ^ 3 * S.k, l ^ 3 * S.q⟩

theorem st5_scale (c : ℕ → ℂ) (l : ℂ) (k : ℕ) :
    st5 (fun m => c m * l) k = scale5 l (st5 c k) := by
  induction k with
  | zero => simp [st5_zero, scale5]
  | succ k ih =>
    rw [st5_succ, st5_succ, ih]
    simp only [scale5, seg5, Q5.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem cseq_scale (f₀ f₁ : ℕ → ℂ) (l : ℂ) :
    cseq (fun i => f₀ i * l) (fun i => f₁ i * l) = fun m => cseq f₀ f₁ m * l := by
  funext m
  simp only [cseq]
  split_ifs <;> rfl

/-! ### The scaled system -/

/-- `G2 = e ∫ D dU` at `n = 1/e`, `y = e Y`, `w = e W` (`upperx.gp`, (82, 12)). -/
def G2 (Y W e : ℂ) : ℂ :=
  (-23 / 4 * Y ^ 2 - 3 / 2 * W * Y + 1 / 4 * W ^ 2) * e ^ 3 +
    (14 * Y ^ 2 + (164 * W - 3 / 2) * Y + (-82 * W ^ 2 + 1 / 2 * W)) * e ^ 2 +
    (-314 * Y + (-82 * W + 1 / 4)) * e + (-4 * Y + 6724 * W)

/-- `G3 = e ∫ D^2 dU` at `n = 1/e`, `y = e Y`, `w = e W` (`upperx.gp`, (82, 12)). -/
def G3 (Y W e : ℂ) : ℂ :=
  (41 / 4 * Y ^ 3 + 23 / 4 * W * Y ^ 2 + 3 / 4 * W ^ 2 * Y - 1 / 12 * W ^ 3) * e ^ 4 +
    (26 * Y ^ 3 + (-834 * W + 23 / 4) * Y ^ 2 + (150 * W ^ 2 + 3 / 2 * W) * Y +
      (82 * W ^ 3 - 1 / 4 * W ^ 2)) * e ^ 3 +
    (2308 * Y ^ 3 + (-4428 * W + 2005 / 3) * Y ^ 2 + (13452 * W ^ 2 + 586 / 3 * W + 3 / 4) * Y +
      (-6724 * W ^ 3 + 205 / 3 * W ^ 2 - 1 / 4 * W)) * e ^ 2 +
    (2324 * Y ^ 2 - 31312 * W * Y + (-6724 * W ^ 2 - 1 / 12)) * e +
    (133904 / 3 * Y ^ 2 - 324256 / 3 * W * Y + (1102736 / 3 * W ^ 2 + 41 / 3))

theorem famI_scaled (n : ℕ) (hn : 1 ≤ n) (Y W : ℂ) :
    famI n (Y / n) (W / n) = n * G2 Y W (1 / n) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [famI, G2]
  field_simp
  ring

theorem famQ_scaled (n : ℕ) (hn : 1 ≤ n) (Y W : ℂ) :
    famQ n (Y / n) (W / n) = n * G3 Y W (1 / n) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [famQ, G3]
  field_simp
  ring

end

end PositiveSplitting.Stages
