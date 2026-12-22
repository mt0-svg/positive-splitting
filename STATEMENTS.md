# From the paper to the proof

The Lean declarations behind each numbered statement of the paper, all proved, with the axioms `propext`, `Classical.choice` and `Quot.sound` only. `paper/statement_map.sh` writes this table from the TeX source.

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.2 | `PositiveSplitting.sector_splitting`, `PositiveSplitting.exists_stair` | `PositiveSplitting/Part1/Main.lean` |
| Corollary 1.3 | `PositiveSplitting.positive_splitting` | `PositiveSplitting/Part1/Main.lean` |
| Definition 2.1 | `PositiveSplitting.stair`, `PositiveSplitting.relax`, `PositiveSplitting.IsStair`, `PositiveSplitting.IsRelax` | `PositiveSplitting/Part1/Words.lean` |
| Lemma 2.2 | `PositiveSplitting.err_mul`, `PositiveSplitting.HasOrder.mul` | `PositiveSplitting/Part1/Error.lean` |
| Lemma 2.3 | `PositiveSplitting.err_dil`, `PositiveSplitting.IsStair.dil`, `PositiveSplitting.isPolyFn_sig` | `PositiveSplitting/Part1/Subst.lean` |
| Proposition 2.4 | `PositiveSplitting.claimA`, `PositiveSplitting.claimA_one`, `PositiveSplitting.claimA_succ` | `PositiveSplitting/Part1/Induction.lean`, `PositiveSplitting/Part1/Words.lean` |
| Lemma 3.1 | `PositiveSplitting.sig_zero_err` | `PositiveSplitting/Part1/Words.lean` |
| Lemma 3.2 | `PositiveSplitting.IsPolyFn.sum_roots`, `PositiveSplitting.sum_omega_pow` | `PositiveSplitting/Part1/Roots.lean` |
| Lemma 3.3 | `PositiveSplitting.eventually_inS_sigList`, `PositiveSplitting.sig_stair`, `PositiveSplitting.err_sig` | `PositiveSplitting/Part1/Words.lean`, `PositiveSplitting/Part1/Subst.lean` |
| Lemma 3.4 | `PositiveSplitting.neg_mem_closure_errCone`, `PositiveSplitting.neg_err_mem_closure`, `PositiveSplitting.exists_dual_pos`, `PositiveSplitting.sum_pow_mul_eq_zero_of_Ioc` | `PositiveSplitting/Part1/Induction.lean`, `PositiveSplitting/Part1/Separation.lean`, `PositiveSplitting/Part1/Poly.lean` |
| Lemma 4.1 | `PositiveSplitting.claimA_one`, `PositiveSplitting.tendsto_trotter` | `PositiveSplitting/Part1/Words.lean`, `PositiveSplitting/Part1/Trotter.lean` |
| Lemma 4.2 | `PositiveSplitting.cone_decomp` | `PositiveSplitting/Part1/Separation.lean` |
| Lemma 4.3 | `PositiveSplitting.claimA_succ` | `PositiveSplitting/Part1/Induction.lean` |
| Definition 5.1 | `PositiveSplitting.IsLocalFlow` | `PositiveSplitting/Flow/Defs.lean` |
| Proposition 5.2 | `PositiveSplitting.exists_isLocalFlow`, `PositiveSplitting.IsLocalFlow.unique`, `PositiveSplitting.exists_isLocalFlow_aux`, `PositiveSplitting.IsLocalFlow.unique_of_analyticAt` | `PositiveSplitting/Flow/Main.lean`, `PositiveSplitting/Flow/Exist.lean`, `PositiveSplitting/Flow/Unique.lean` |
| Theorem 5.3 | `PositiveSplitting.flow_sector_splitting`, `PositiveSplitting.flow_sector_of_mem` | `PositiveSplitting/Flow/Main.lean`, `PositiveSplitting/Flow/Composite.lean` |
| Corollary 5.4 | `PositiveSplitting.flow_positive_splitting` | `PositiveSplitting/Flow/Main.lean` |
| Lemma 5.5 | `PositiveSplitting.oneFlow_taylor` | `PositiveSplitting/Flow/OneFlow.lean` |
| Lemma 5.6 | `PositiveSplitting.flowComp_asymp`, `PositiveSplitting.rhoT_isBigO_of_mem` | `PositiveSplitting/Flow/Composite.lean` |
