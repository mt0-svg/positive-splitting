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

A splitting method approximates the flow of a sum of vector fields by a composition of flows of the summands, run for complex multiples of the time step. We prove that for every number of summands, every order and every angle $`0<\theta<\pi/2`$, there is a splitting method of that order all of whose coefficients have positive real part and argument at most $`\theta`$ in absolute value. For two summands this answers the question of Beauchard, Busnot Laurent and Marbach whether splitting methods of arbitrary order exist with all coefficients of positive real part. The proof is an induction on the order in the truncated free associative algebra. The leading errors of the methods of a given order form a convex cone; averaging a separating linear form over a substitution twisted by roots of unity shows that this cone is a linear space, and dilated methods then cancel any leading error. The result is an existence theorem, and its proof is formalized in Lean 4 with Mathlib.

```lean
theorem PositiveSplitting.sector_splitting (k N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : ℕ) (a : Fin s → Fin k → ℂ),
      (∀ i j, 0 < (a i j).re ∧ |(a i j).im| ≤ ε * (a i j).re) ∧
      (List.ofFn fun i => block N (a i)).prod - gexpTrunc N (∑ j, gen j) ∈ ghighDeg k N

theorem PositiveSplitting.positive_splitting (N : ℕ) :
    ∃ (s : ℕ) (a b : Fin s → ℂ), (∀ i, 0 < (a i).re ∧ 0 < (b i).re) ∧
      (List.ofFn fun i => expTrunc N (a i • X 0) * expTrunc N (b i • X 1)).prod
        - expTrunc N (X 0 + X 1) ∈ highDeg N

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

## What is checked

- **Lean 4.** `PositiveSplitting.sector_splitting` and `PositiveSplitting.positive_splitting` state Theorem 1.2 and Corollary 1.3 of the paper, the identities in the truncated free algebra; `PositiveSplitting.flow_sector_splitting` and `PositiveSplitting.flow_positive_splitting` state Theorem 5.3 and Corollary 5.4, the estimates on compositions of local flows of maps analytic at a point of a complex Banach space; `PositiveSplitting.exists_isLocalFlow` and `PositiveSplitting.IsLocalFlow.unique` are Proposition 5.2, the existence and uniqueness of the local flow of a field analytic at a point. The definitions they use are those of `PositiveSplitting/Challenge.lean`; Section 7 of the paper says how they encode the statements. The short argument after Corollary 5.4 that the flows of the question are these local flows is written in the paper.
- **Axioms and Comparator.** The six theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`: no `sorry`, no `native_decide`. CI runs Comparator on them against `PositiveSplitting/Challenge.lean`, which imports only Mathlib, with nanoda, a second implementation of the Lean kernel, checking every declaration they depend on. [`STATEMENTS.md`](STATEMENTS.md) gives, for each numbered statement of the paper, its Lean declarations.

CI (`.github/workflows/ci.yml`) reruns all of it before every release: the Lean build, the axioms, a scan of the sources of `PositiveSplitting/`, and Comparator with nanoda. The logs of that run give the time of each step.

## Layout

| Path                                                                       | Content                                                                                              |
| -------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------- |
| `PositiveSplitting/Part1/`                                                 | the proof of the identities (Lean and Mathlib `v4.34.1`); `Defs.lean` holds the definitions of their statements |
| `PositiveSplitting/Flow/`                                                  | the proof of the statements on flows; `Defs.lean` holds the definitions of their statements          |
| `PositiveSplitting/Challenge.lean`, `PositiveSplitting/Solution.lean`, `config.json` | the six statements with `sorry`, their proofs, and the Comparator configuration           |
| `code/formal-proof/`                                                       | the build script of CI, the axiom check and the facts of the badges                                  |
| `paper/`                                                                   | the TeX source and `statement_map.sh` (which writes `STATEMENTS.md`)                                 |

## Check and reuse

Fast check, with the build of the release:

```sh
lake exe cache get          # Mathlib, from its cache
lake build :release         # this package, from the release archive
lake build --no-build       # nothing left to build
rm -f .lake/build/lib/lean/PositiveSplitting/Challenge.* .lake/build/ir/PositiveSplitting/Challenge.*
# then Comparator, as the job comparator of .github/workflows/ci.yml runs it
```

Full check, from source, then Comparator with nanoda on the six theorems (times measured on one machine with an AMD Ryzen 9 5900X processor and 64 GB of memory):

```sh
lake exe cache get    # Mathlib, from its cache: about 2 minutes
lake build           # this package: about 2 minutes
lake env lean code/formal-proof/main_axioms.lean
# then Comparator, as the job comparator of .github/workflows/ci.yml runs it: about 2 minutes
```

As a dependency:

```toml
[[require]]
name = "positive-splitting"
git = "https://github.com/mt0-svg/positive-splitting"
rev = "v1.0.0"
```

with the toolchain `leanprover/lean4:v4.34.1` and Mathlib `v4.34.1`; then `lake update positive-splitting`, `lake exe cache get` and `lake build`, which downloads the build archive of the release.

## Built on

- [Mathlib](https://github.com/leanprover-community/mathlib4) (Apache 2.0): the free algebra, two-sided quotients, normed algebras and the exponential of nilpotent elements, the geometric Hahn-Banach theorem, roots of unity, analytic maps, the mean value inequality, the Picard and Lindelöf theorem, Gronwall's inequality and the uniqueness of solutions of Lipschitz differential equations; required as a Lake dependency.
- [Comparator](https://github.com/leanprover/comparator) and [nanoda](https://github.com/ammkrn/nanoda_lib) (Apache 2.0): the statement check and the second kernel of CI.
- The mathematics it answers and builds on is credited in the paper: the question is Open problem 1 of K. Beauchard, A. Busnot Laurent and F. Marbach, Control theory and splitting methods, [arXiv:2407.02127](https://arxiv.org/abs/2407.02127).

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
