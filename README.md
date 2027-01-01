# Effective Algebraic Independence Measures for e and the Thue–Morse Constant

David J. Christle · Lean 4.37.1 · Mathlib v4.37.1

This library formalizes the complete proof of **Theorem 1** and **Corollary 1**, including the univariate input and the arguments of Sections 2–6. For an integer base $B \ge 2$, let $t_n$ be the parity of the binary digit sum of $n$ and set $T_B = \sum_{n\ge 0} t_n B^{-n}$.

Fix nonnegative degree bounds $d_1,d_2$. For every nonzero $P \in \mathbb Z[X,Y]$ of degrees at most $d_1,d_2$ and maximum absolute coefficient at most $H \ge 1$, Theorem 1 gives

$$
|P(e,T_B)| \ge (CBH)^{-\kappa}.
$$

The constants $C,\kappa \ge 1$ depend only on the degree bounds. Corollary 1 gives the same inequality with $e^r$ in place of $e$ for each fixed nonzero rational $r$, allowing the constants to depend on $r$ as well. Both constants are computable natural numbers.

## Explicit constants

Theorem 1 uses `eThueMorseC` and `eThueMorseKappa`. Corollary 1 uses `expRatThueMorseC` and `expRatThueMorseKappa`. The coefficient can be too large to evaluate in practice. The exponent is a short arithmetic expression.

```lean
import EffectiveEM
open EffectiveEM

#eval eThueMorseKappa 2 1  -- 8128537106671469572
#check effective_polynomial_measure_e_thueMorse_explicit
#check effective_polynomial_measure_exp_rat_thueMorse_explicit
```

For **Remark 5.3**, `eThueMorseKappa_le_poly` proves $\kappa\le 2959992348186919682\,(d_1+1)^2(d_2+1)^{14}$. See [Computable constants and uniform measures](THEOREMS.md) for the formula and the hypotheses of both results.

## Build and verify

With Elan installed, run the following commands in the repository root. The toolchain file selects Lean 4.37.1 and the manifest pins Mathlib to `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.

```sh
lake exe cache get
lake --wfail build EffectiveEM
lake env leanchecker -v --fresh EffectiveEM
```

Use `import EffectiveEM` to access the library. The [umbrella module](EffectiveEM.lean) checks 72 declarations with `#print axioms`. The four constant functions depend on no axioms. The theorem dependencies lie in `{propext, Classical.choice, Quot.sound}`. The last command replays the umbrella and its dependencies in a fresh environment.

## Results by section

| Result | Lean declaration | Source |
| --- | --- | --- |
| §1 · Theorem A | `EffectiveEM.Hermite.exp_polynomial_measure` | [ExponentialMeasure.lean:128](EffectiveEM/Hermite/ExponentialMeasure.lean#L128) |
| §2 · Lemma 2.1 | `EffectiveEM.Subspace.Differential.weighted_two_point_order` | [DifferentialWronskian.lean:883](EffectiveEM/Subspace/DifferentialWronskian.lean#L883) |
| §2 · Lemma 2.2, submodularity | `EffectiveEM.Subspace.filtrationCost_submodular` | [SubspaceSlope.lean:54](EffectiveEM/Subspace/SubspaceSlope.lean#L54) |
| §2 · Lemma 2.2, minimal slope | `EffectiveEM.Subspace.existsUnique_maximal_minimal_slope` | [SubspaceSlope.lean:132](EffectiveEM/Subspace/SubspaceSlope.lean#L132) |
| §2 · Theorem 2 | `EffectiveEM.Subspace.effective_exponential_subspace_box` | [EffectiveBox.lean:756](EffectiveEM/Subspace/EffectiveBox.lean#L756) |
| §2 · Proposition 2.3 | `EffectiveEM.Subspace.polynomial_matrix_lift` | [PolynomialMatrixLift.lean:454](EffectiveEM/Subspace/PolynomialMatrixLift.lean#L454) |
| §2 · Two-coordinate witness | `EffectiveEM.Subspace.TwoCoordinateWitness.effective_box_nonvacuous` | [Verification.lean:146](EffectiveEM/Subspace/Verification.lean#L146) |
| §3 · Proposition 3.1 | `EffectiveEM.Mahler.mahler_transcendence_measure_uniform` | [MahlerTranscendenceMeasure.lean:586](EffectiveEM/Mahler/MahlerTranscendenceMeasure.lean#L586) |
| §4 · Lemma 4.1 | `EffectiveEM.Cascade.mahler_cascade_kernel` | [MahlerCascadeKernel.lean:365](EffectiveEM/Cascade/MahlerCascadeKernel.lean#L365) |
| §4 · Lemma 4.2 | `EffectiveEM.Cascade.uniform_kernel_exclusion` | [KernelExclusion.lean:237](EffectiveEM/Cascade/KernelExclusion.lean#L237) |
| §5 · Lemma 5.1 | `EffectiveEM.Descent.fixed_descent_step_of_rows` | [FixedMatrixDescent.lean:198](EffectiveEM/Descent/FixedMatrixDescent.lean#L198) |
| §5 · Lemma 5.2 | `EffectiveEM.Descent.fixed_pattern_step` | [FixedMatrixDescent.lean:276](EffectiveEM/Descent/FixedMatrixDescent.lean#L276) |
| §§1, 5 · Theorem 1 with computable constants | `EffectiveEM.effective_polynomial_measure_e_thueMorse_explicit` | [MainTheorem.lean:313](EffectiveEM/Main/MainTheorem.lean#L313) |
| §§1, 5 · Theorem 1 in existential form | `EffectiveEM.effective_polynomial_measure_e_thueMorse` | [MainTheorem.lean:351](EffectiveEM/Main/MainTheorem.lean#L351) |
| §§1, 6 · Corollary 1 with computable constants | `EffectiveEM.effective_polynomial_measure_exp_rat_thueMorse_explicit` | [MainTheorem.lean:339](EffectiveEM/Main/MainTheorem.lean#L339) |
| §§1, 6 · Corollary 1 in existential form | `EffectiveEM.effective_polynomial_measure_exp_rat_thueMorse` | [MainTheorem.lean:364](EffectiveEM/Main/MainTheorem.lean#L364) |
| Remark 5.3, degree dependence | `EffectiveEM.eThueMorseKappa_le_poly` | [DegreeBound.lean:92](EffectiveEM/Main/DegreeBound.lean#L92) |
| §6 · $X^2-Y$ witness | `EffectiveEM.effective_polynomial_measure_x_squared_sub_y` | [MainTheorem.lean:377](EffectiveEM/Main/MainTheorem.lean#L377) |

The [theorem map](THEOREM-MAP.md) follows the proof from the coefficient arrays and the Hermite bound to the descent and resultant arguments. It includes the supporting results for both witnesses.

## Attribution

The exponential subspace argument builds on [Truth Mines](https://github.com/tomato414941/truth-mines) by `tomato414941`. [PR #408](https://github.com/tomato414941/truth-mines/pull/408) treats rational Taylor exponential sums. [PR #411](https://github.com/tomato414941/truth-mines/pull/411) applies the polynomial lift to exponential and Mahler disjointness. Here minimal-slope selection gives bounds for the basis height and the scale threshold.

The monomial growth and relation-space arguments in Section 5 follow the moving-target methods of N. Steinmetz (1986), *J. Reine Angew. Math.* **368**, 134–141, and M. Ru and P. Vojta (1997), *Invent. Math.* **127**, 51–65.

The [companion archive](https://doi.org/10.5281/zenodo.25856481) contains the univariate measure and an explicit bilinear estimate. This repository includes its own proof of Theorem A.

## Citation and license

See [CITATION.cff](CITATION.cff) for citation details. Released under the [Apache License 2.0](LICENSE).
