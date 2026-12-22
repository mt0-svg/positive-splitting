/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import PositiveSplitting.Stages.Family

@[expose] public section

/-!
# The family of a design (Section 9.1 of the paper)

`s = q n` cells `exp(a_j X0) exp(b_j X1)`, `a_j = λ_j (1 + y u_j + w φ_j)`,
`b_j = a_{s+1-j}`, `λ_1 = 1/2`, `λ_j = 1` otherwise. The cells are written with the block lengths
`J = r n` and `M = m n`, `m = q/2 - r`, as free natural numbers (`J ≥ 2`, `M ≥ 1`); with
`p = 1 + y + w`, `q' = 1 - y - w`, `r' = 1 + y - w`, `t = 1 - y + w` the 8 blocks of equal cells
(0-indexed) are

| cells | `[0, 1)` | `[1, J-1)` | `[J-1, J)` | `[J, J+M)` | `[J+M, J+2M)` | `[J+2M, J+2M+1)` | `[J+2M+1, 2J+2M-1)` | `[2J+2M-1, 2J+2M)` |
| `(a, b)` | `(p/2, q')` | `(p, q')` | `(p, r')` | `(t, r')` | `(r', t)` | `(r', p)` | `(q', p)` | `(q', p/2)` |

(the table of `Stages/Family.lean` at `J = 12 n`, `M = 29 n`).

* `fam_st5`: the five staircase quantities at the end, from the block closed forms `block5` of
  `Stages/Family.lean` (no Faulhaber sum: `block5` is polynomial in the block length):
  `U(end) = 2 κ`, `D(end) = 0`, `∫ U D dU = κ ∫ D dU`, `∫ D dU = famI`, `∫ D^2 dU = famQ`,
  `κ = Σ a = 2 J + 2 M - 1/2 + (3 y - w)/2`.
* `famI_scaled`, `famQ_scaled`: at `J = r n`, `M = m n`, `y = Y/n`, `w = W/n` they are
  `n G2(Y, W, 1/n)`, `n G3(Y, W, 1/n)` with `q = 2 (r + m)`, the closed form `G` (Lemma 9.2 of the paper).

The closed forms were computed with PARI/GP; every identity below is proved.
-/

namespace PositiveSplitting.K3

open Finset PositiveSplitting.Stages

noncomputable section

/-- The `X0` coefficients `a_{i+1}` of the family, cell `i` (0-indexed), before normalisation. -/
def famA (J M : ℕ) (y w : ℂ) (i : ℕ) : ℂ :=
  if i = 0 then (1 + y + w) / 2 else if i < J then 1 + y + w
  else if i < J + M then 1 - y + w else if i < J + 2 * M + 1 then 1 + y - w else 1 - y - w

/-- The `X1` coefficients `b_{i+1} = a_{s-i}` of the family. -/
def famB (J M : ℕ) (y w : ℂ) (i : ℕ) : ℂ :=
  if i + 1 < J then 1 - y - w else if i < J + M then 1 + y - w
  else if i < J + 2 * M then 1 - y + w else if i + 1 < 2 * J + 2 * M then 1 + y + w
  else (1 + y + w) / 2

/-- `κ = Σ a = 2 J + 2 M - 1/2 + (3 y - w)/2`. -/
def famK (J M : ℕ) (y w : ℂ) : ℂ := 2 * (J : ℂ) + 2 * (M : ℂ) - 1 / 2 + 3 / 2 * y - 1 / 2 * w

/-- `∫ D dU` of the family (`gen.out`, `famI(J, M)`). -/
def famI (J M y w : ℂ) : ℂ :=
  (6*J + (-2*M - 23/4))*y^2 + ((4*J + (4*M - 3/2))*w + (4*J^2 + (8*M - 2)*J +
    (-4*M^2 - 10*M - 3/2)))*y + ((-2*J + (-2*M + 1/4))*w^2 + (4*J^2 + (8*M - 2)*J +
    (4*M^2 - 2*M + 1/2))*w + 1/4)

/-- `∫ D^2 dU` of the family (`gen.out`, `famQ(J, M)`). -/
def famQ (J M y w : ℂ) : ℂ :=
  (12*J^2 + (-8*M - 22)*J + (4*M^2 + 10*M + 41/4))*y^3 + ((20*J^2 + (8*M - 26)*J +
    (-12*M^2 - 18*M + 23/4))*w + (16/3*J^3 + (16*M - 4)*J^2 + (-16*M^2 - 40*M - 19/3)*J +
    (16/3*M^3 + 20*M^2 + 77/3*M + 23/4)))*y^2 + ((4*J^2 + (8*M - 2)*J + (12*M^2 + 6*M + 3/4))*w^2 +
    (32/3*J^3 + (32*M - 8)*J^2 + (-48*M - 14/3)*J + (-32/3*M^3 - 16*M^2 + 26/3*M + 3/2))*w +
    3/4)*y + ((-4*J^2 + (-8*M + 2)*J + (-4*M^2 + 2*M - 1/12))*w^3 + (16/3*J^3 + (16*M - 4)*J^2 +
    (16*M^2 - 8*M + 5/3)*J + (16/3*M^3 - 4*M^2 + 5/3*M - 1/4))*w^2 - 1/4*w +
    (1/3*J + (1/3*M - 1/12)))

theorem fam_st5 (J M : ℕ) (hJ : 2 ≤ J) (hM : 1 ≤ M) (y w : ℂ) :
    st5 (cseq (famA J M y w) (famB J M y w)) (2 * (2 * J + 2 * M)) =
      ⟨2 * famK J M y w, 0, famI J M y w, famK J M y w * famI J M y w, famQ J M y w⟩ := by
  set f₀ := famA J M y w
  set f₁ := famB J M y w
  set p := 1 + y + w
  set q := 1 - y - w
  set r := 1 + y - w
  set t := 1 - y + w
  have b1 := st5_block f₀ f₁ 0 1 (p / 2) q (fun i h1 h2 => by
    simp only [f₀, f₁, famA, famB]; constructor <;> split_ifs <;> first | rfl | omega)
  have b2 := st5_block f₀ f₁ 1 (J - 2) p q (fun i h1 h2 => by
    simp only [f₀, f₁, famA, famB]; constructor <;> split_ifs <;> first | rfl | omega)
  have b3 := st5_block f₀ f₁ (J - 1) 1 p r (fun i h1 h2 => by
    simp only [f₀, f₁, famA, famB]; constructor <;> split_ifs <;> first | rfl | omega)
  have b4 := st5_block f₀ f₁ J M t r (fun i h1 h2 => by
    simp only [f₀, f₁, famA, famB]; constructor <;> split_ifs <;> first | rfl | omega)
  have b5 := st5_block f₀ f₁ (J + M) M r t (fun i h1 h2 => by
    simp only [f₀, f₁, famA, famB]; constructor <;> split_ifs <;> first | rfl | omega)
  have b6 := st5_block f₀ f₁ (J + 2 * M) 1 r p (fun i h1 h2 => by
    simp only [f₀, f₁, famA, famB]; constructor <;> split_ifs <;> first | rfl | omega)
  have b7 := st5_block f₀ f₁ (J + 2 * M + 1) (J - 2) q p (fun i h1 h2 => by
    simp only [f₀, f₁, famA, famB]; constructor <;> split_ifs <;> first | rfl | omega)
  have b8 := st5_block f₀ f₁ (2 * J + 2 * M - 1) 1 q (p / 2) (fun i h1 h2 => by
    simp only [f₀, f₁, famA, famB]; constructor <;> split_ifs <;> first | rfl | omega)
  rw [show 0 + 1 = 1 by rfl] at b1
  rw [show 1 + (J - 2) = J - 1 by omega] at b2
  rw [show J - 1 + 1 = J by omega] at b3
  rw [show J + M + M = J + 2 * M by ring] at b5
  rw [show J + 2 * M + 1 + (J - 2) = 2 * J + 2 * M - 1 by omega] at b7
  rw [show 2 * J + 2 * M - 1 + 1 = 2 * J + 2 * M by omega] at b8
  rw [b8, b7, b6, b5, b4, b3, b2, b1, show 2 * 0 = 0 by rfl, st5_zero]
  have c1 : ((J - 2 : ℕ) : ℂ) = (J : ℂ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [c1]
  simp only [block5, famK, famI, famQ, Q5.mk.injEq, p, q, r, t, Nat.cast_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-! ### The scaled system -/

/-- `G2 = e ∫ D dU` at `n = 1/e`, `y = e Y`, `w = e W` (Lemma 9.2 of the paper). -/
def G2 (q r Y W e : ℂ) : ℂ :=
  (-Y + W)*q^2 + (8*Y*r + ((-Y^2 + 2*W*Y - W^2)*e^2 + (-5*Y - W)*e))*q + (-8*Y*r^2 +
    (8*Y^2*e^2 + 8*Y*e)*r + ((-23/4*Y^2 - 3/2*W*Y + 1/4*W^2)*e^3 + (-3/2*Y + 1/2*W)*e^2 + 1/4*e))

/-- `G3 = e ∫ D^2 dU` at `n = 1/e`, `y = e Y`, `w = e W` (Lemma 9.2 of the paper). -/
def G3 (q r Y W e : ℂ) : ℂ :=
  (2/3*Y^2 - 4/3*W*Y + 2/3*W^2)*q^3 + ((-8*Y^2 + 8*W*Y)*r + ((Y^3 - 3*W*Y^2 + 3*W^2*Y - W^3)*e^2 +
    (5*Y^2 - 4*W*Y - W^2)*e))*q^2 + (32*Y^2*r^2 + ((-8*Y^3 + 16*W*Y^2 - 8*W^2*Y)*e^2 +
    (-40*Y^2 - 8*W*Y)*e)*r + ((5*Y^3 - 9*W*Y^2 + 3*W^2*Y + W^3)*e^3 +
    (77/6*Y^2 + 13/3*W*Y + 5/6*W^2)*e^2 + 1/6))*q + ((-32*Y^2 - 32/3*W*Y)*r^3 +
    ((24*Y^3 + 8*W^2*Y)*e^2 + (56*Y^2 + 24*W*Y)*e)*r^2 + ((-32*Y^3 - 8*W*Y^2 - 8*W^2*Y)*e^3 +
    (-32*Y^2 - 40/3*W*Y)*e^2)*r + ((41/4*Y^3 + 23/4*W*Y^2 + 3/4*W^2*Y - 1/12*W^3)*e^4 +
    (23/4*Y^2 + 3/2*W*Y - 1/4*W^2)*e^3 + (3/4*Y - 1/4*W)*e^2 - 1/12*e))

theorem famI_scaled (r m n : ℂ) (hn : n ≠ 0) (Y W : ℂ) :
    famI (r * n) (m * n) (Y / n) (W / n) = n * G2 (2 * (r + m)) r Y W (1 / n) := by
  simp only [famI, G2]
  field_simp
  ring

theorem famQ_scaled (r m n : ℂ) (hn : n ≠ 0) (Y W : ℂ) :
    famQ (r * n) (m * n) (Y / n) (W / n) = n * G3 (2 * (r + m)) r Y W (1 / n) := by
  simp only [famQ, G3]
  field_simp
  ring

end

end PositiveSplitting.K3
