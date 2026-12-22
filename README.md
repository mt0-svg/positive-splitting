<h1 align="center">Splitting methods of arbitrary order with all coefficients in an arbitrarily narrow sector</h1>

<p align="center">
  <a href="https://github.com/mt0-svg/positive-splitting/releases/latest/download/positive-splitting.pdf"><img alt="Paper" src="https://img.shields.io/badge/Paper-PDF-b31b1b"></a>
  <a href="https://doi.org/10.5281/zenodo.25512952"><img alt="DOI" src="https://zenodo.org/badge/DOI/10.5281/zenodo.25512952.svg"></a>
  <a href="https://mt0-svg.github.io/positive-splitting/run.html"><img alt="Lean Proved" src="https://img.shields.io/endpoint?url=https%3A%2F%2Fraw.githubusercontent.com%2Fmt0-svg%2Fpositive-splitting%2Fbadges%2Flean.json"></a>
  <a href="https://mt0-svg.github.io/positive-splitting/run.html"><img alt="Lean Comparator" src="https://img.shields.io/endpoint?url=https%3A%2F%2Fraw.githubusercontent.com%2Fmt0-svg%2Fpositive-splitting%2Fbadges%2Fcomparator.json"></a>
  <a href="LICENSE"><img alt="License" src="https://img.shields.io/badge/License-Apache%202.0-blue"></a>
</p>

<p align="center"><i>This is AI-generated research: the results, proofs and code were found and written by AI.<br>Credit goes to all the humans whose work it builds on.</i></p>

## The result

A splitting method approximates the flow of a sum of vector fields by a composition of flows of the summands, each run for a complex multiple of the time step. For parabolic problems these multiples must lie in a sector $`\lvert\arg z\rvert\le\theta`$ around the positive axis. We prove that for every number of summands and every order there are such methods in every sector, and that from order $`3`$ on the least number of stages they need is of the order of $`1/\theta`$. A method of order at least $`3`$ needs at least $`1/(2\sin\theta)`$ stages, and at least $`(\kappa-o(1))/\theta`$ as $`\theta\to0`$, where $`\kappa=1/\sqrt{6\sqrt2-8}\approx1.4355`$; for each order, a constant times $`1/\theta`$ stages suffice. At order $`3`$ with two summands, the least number of stages is asymptotic to $`\kappa/\theta`$. For two summands the existence answers a question of Beauchard, Busnot Laurent and Marbach. All theorems are proved in Lean 4.

The least number of stages of a splitting method of order 3 for two summands with every coefficient in the sector $`\lvert\arg z\rvert\le\theta`$:

| $`\theta`$ | from below | from above | known before |
| :-- | :-: | :-: | :-: |
| $`30^\circ`$ | 1 | 3 | 3 |
| $`10^\circ`$ | 3 | 246 | none |
| $`1^\circ`$ | 57 | 246 | none |
| $`0.1^\circ`$ | 726 | 902 | none |
| $`0.01^\circ`$ | 7414 | 8856 | none |
| $`\theta\to0`$ | $`\kappa/\theta\approx1.4355/\theta`$ | $`\kappa/\theta\approx1.4355/\theta`$ | none |

The bounds come from Theorems 1.1, 6.1 and 7.1 of the paper; the lower bounds hold at every order $`N\ge3`$ and for any number of summands, and in the last row, from Theorem 1.1(iv), $`\kappa=1/\sqrt{6\sqrt2-8}\approx1.4355`$. The last column gives the methods printed in the sources of Section 10 of the paper. The upper bound 3 at $`30^\circ`$, the method known before, with three stages and largest argument $`27.724^\circ`$, is a palindromic scheme of Auzinger, Hofstätter, Ketcheson and Koch.

The main theorems in Lean, for `k` summands, with `block N (a i)` the product of the truncated exponentials of the `a i j • gen j` and `ghighDeg k N` the span of the words of length greater than `N`:

```lean
theorem PositiveSplitting.stages_lower_arg (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (θ : ℝ) (hθ : 0 < θ)
    (hθ' : θ < Real.pi / 2) (s : ℕ) (a : Fin s → Fin k → ℂ)
    (ha : ∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ)
    (horder : (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N) :
    1 / (2 * Real.sin θ) ≤ s

theorem PositiveSplitting.stages_liminf_kappa_arg (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) (δ : ℝ) (hδ : 0 < δ) :
    ∃ θ₀ > 0, ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∀ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) →
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N →
      (1 / Real.sqrt (6 * Real.sqrt 2 - 8) - δ) / θ ≤ s

theorem PositiveSplitting.stages_upper_every_arg (k N : ℕ) :
    ∃ C : ℝ, ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 → ∃ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (s : ℝ) ≤ C / θ ∧
      (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) ∧
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N

theorem PositiveSplitting.stages_kappa_arg (δ : ℝ) (hδ : 0 < δ) :
    ∃ θ₀ > 0, ∀ θ : ℝ, 0 < θ → θ < θ₀ →
      (∃ (s : ℕ) (a : Fin s → Fin 2 → ℂ),
        (s : ℝ) ≤ (1 / Real.sqrt (6 * Real.sqrt 2 - 8) + δ) / θ ∧
        (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) ∧
        (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3) ∧
      ∀ (s : ℕ) (a : Fin s → Fin 2 → ℂ),
        (∀ i j, a i j ≠ 0 ∧ |Complex.arg (a i j)| ≤ θ) →
        (List.ofFn fun i => block 3 (a i)).prod - gexpTrunc 3 (∑ j, gen j) ∈ ghighDeg 2 3 →
        (1 / Real.sqrt (6 * Real.sqrt 2 - 8) - δ) / θ ≤ s

theorem PositiveSplitting.flow_positive_splitting (N : ℕ) :
    ∃ (s : ℕ) (α β : Fin s → ℂ), (∀ i, 0 < (α i).re ∧ 0 < (β i).re) ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (x₀ : E)
        (f₀ f₁ : E → E) (Φ₀ Φ₁ Ψ : ℂ → E → E),
        AnalyticAt ℂ f₀ x₀ → AnalyticAt ℂ f₁ x₀ → IsLocalFlow f₀ Φ₀ x₀ → IsLocalFlow f₁ Φ₁ x₀ →
        IsLocalFlow (f₀ + f₁) Ψ x₀ →
        ∃ C δ : ℝ, 0 < δ ∧ ∀ T : ℂ, ‖T‖ < δ →
          ‖Ψ T x₀ - ((List.finRange s).flatMap fun i => [Φ₀ (α i * T), Φ₁ (β i * T)]).foldr
            (fun g x => g x) x₀‖ ≤ C * ‖T‖ ^ (N + 1)
```

`PositiveSplitting.sector_iff_arg` identifies the sector $`0<\operatorname{Re}z`$, $`\lvert\operatorname{Im}z\rvert\le\tan\theta\,\operatorname{Re}z`$ with the nonzero $`z`$ of argument at most $`\theta`$ in absolute value.

## What is checked

- **Lean 4.** Every theorem of the paper is proved in Lean 4, with no hypothesis beyond those of its statement. [`STATEMENTS.md`](STATEMENTS.md) gives the Lean declarations of each numbered statement of the paper.
- **Axioms and Comparator.** The twenty-five theorems below use only the axioms `propext`, `Classical.choice` and `Quot.sound`: no `sorry`, no `native_decide`. CI runs Comparator on them against statement files that import only Mathlib, with nanoda, a second implementation of the Lean kernel, checking every declaration they depend on.

| Configuration | Statements | Theorems |
| --- | --- | --- |
| `config.json` | existence of the methods, in the free algebra and for flows (`PositiveSplitting/Challenge.lean`) | `sector_splitting`, `positive_splitting`, `flow_sector_splitting`, `flow_positive_splitting`, `exists_isLocalFlow`, `IsLocalFlow.unique` |
| `config-stages.json` | the number of stages (`PositiveSplitting/ChallengeStages.lean`) | `sector_iff_arg`, `stages_lower`, `stages_lower_arg`, `stages_lower_two`, `stages_liminf_two`, `stages_upper`, `stages_upper_eps`, `stages_upper_lim`, `stages_upper_every`, `stages_liminf_two_arg`, `stages_upper_every_arg`, `stages_upper_lim_arg`, `integral_sq_le_of_moments`, `integral_sq_attained`, `stages_liminf_kappa`, `stages_liminf_kappa_arg`, `stages_upper_kappa`, `stages_upper_kappa_arg`, `stages_kappa_arg` |

CI (`.github/workflows/ci.yml`) reruns all of it before every release: the Lean build, the axioms, a scan of the sources of `PositiveSplitting/`, and Comparator with nanoda. The logs of that run give the time of each step.

## Layout

| Path | Content |
| --- | --- |
| `PositiveSplitting/Part1/` | the existence of the methods in the truncated free algebra (Sections 2 to 4 of the paper); `Defs.lean` holds the definitions of their statements |
| `PositiveSplitting/Flow/` | the statements on flows (Section 5); `Defs.lean` holds the definitions of their statements |
| `PositiveSplitting/Stages/` | the lower bounds (Section 6) and the family at order 3 with its contraction (Section 7) |
| `PositiveSplitting/Stages/UN/` | the upper bound at every order (Section 8) |
| `PositiveSplitting/Stages/M1/` | the extremal problem and the constant of the lower bound (Lemma 6.6 and Theorem 6.7) |
| `PositiveSplitting/Stages/K3/` | the constant at order 3 for two operators (Section 9) |
| `PositiveSplitting/Challenge*.lean`, `PositiveSplitting/Solution.lean`, `config.json`, `config-stages.json` | the statements with `sorry`, their proofs, and the Comparator configurations |
| `code/formal-proof/` | the build script of CI, the axiom check and the facts of the badges |
| `code/numbers/` | the PARI/GP scripts that compute the numbers of the table and the constants the paper prints, and check the polynomials of Section 9 as printed, with their outputs |
| `paper/` | the TeX source and `statement_map.sh` (which writes `STATEMENTS.md`) |

## Check and reuse

Fast check, with the build of the release:

```sh
lake exe cache get          # Mathlib, from its cache
lake build :release         # this package, from the release archive
lake build --no-build       # nothing left to build
rm -f .lake/build/{lib/lean,ir}/PositiveSplitting/Challenge*
# then Comparator, as the job comparator of .github/workflows/ci.yml runs it, once per configuration
```

Full check, from source, then Comparator with nanoda on the twenty-five theorems:

```sh
lake exe cache get
lake build
lake env lean code/formal-proof/main_axioms.lean
# then Comparator, as the job comparator of .github/workflows/ci.yml runs it, once per configuration
```

As a dependency:

```toml
[[require]]
name = "positive-splitting"
git = "https://github.com/mt0-svg/positive-splitting"
rev = "v2.2.0"
```

with the toolchain `leanprover/lean4:v4.34.1` and Mathlib `v4.34.1`; then `lake update positive-splitting`, `lake exe cache get` and `lake build`, which downloads the build archive of the release.

## Built on

- [Mathlib](https://github.com/leanprover-community/mathlib4) (Apache 2.0): the free algebra, two-sided quotients, normed algebras and the exponential of nilpotent elements, the geometric Hahn-Banach theorem, roots of unity, analytic maps, the mean value inequality, the Picard and Lindelöf theorem, Gronwall's inequality, the uniqueness of solutions of Lipschitz differential equations, the implicit function theorem, interval integrals and the complex argument; required as a Lake dependency.
- [Comparator](https://github.com/leanprover/comparator), [landrun](https://github.com/Zouuup/landrun) and [nanoda](https://github.com/ammkrn/nanoda_lib): the statement check and the second kernel of CI.
- [PARI/GP](https://pari.math.u-bordeaux.fr): the numbers of the table, and the data of the contraction at order 3 and the closed forms of Lemma 9.2, which the Lean proof checks.
- The mathematics it answers and builds on is credited in the paper: the question is Open problem 1 of K. Beauchard, A. Busnot Laurent and F. Marbach, Control theory and splitting methods, [arXiv:2407.02127](https://arxiv.org/abs/2407.02127), and the upper bound at every order follows their construction of Section 5.4 there.

## Citation

```bibtex
@misc{positive-splitting,
  author = {{Mt0-svg}},
  title  = {Splitting methods of arbitrary order with all coefficients in an arbitrarily narrow sector},
  year   = {2026},
  doi    = {10.5281/zenodo.25512952},
  url    = {https://github.com/mt0-svg/positive-splitting}
}
```

## Contact

Questions, corrections and comments: [open an issue](https://github.com/mt0-svg/positive-splitting/issues/new/choose).

## License

Apache 2.0, see [`LICENSE`](LICENSE).
