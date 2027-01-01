# Theorem map

*Effective Algebraic Independence Measures for e and the Thue–Morse Constant*

The links point to the first line of each Lean declaration. [EffectiveEM.lean](EffectiveEM.lean) imports the entire proof and prints the dependencies of 72 declarations. [Computable constants and uniform measures](THEOREMS.md) gives the formulas and examples. The tables also include definitions and intermediate steps that connect the statements to the manuscript.

## 1. Introduction and univariate input

The coefficient array has shape `Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ`. Its indices are the exponents of $X$ and $Y$ in ascending order. Nonvanishing means that some entry is nonzero. The height condition bounds every absolute coefficient by a real number $H \ge 1$.

| Result | Lean declaration | Source |
| --- | --- | --- |
| Binary digit parity | `EffectiveEM.Mahler.thueMorseBit` | [ThueMorse.lean:38](EffectiveEM/Mahler/ThueMorse.lean#L38) |
| Generating series for $T_B$ at $1/B$ | `EffectiveEM.Mahler.tmSeries` | [ThueMorse.lean:21](EffectiveEM/Mahler/ThueMorse.lean#L21) |
| Evaluation of the array | `EffectiveEM.bivariateEval` | [MeasureStatement.lean:12](EffectiveEM/Main/MeasureStatement.lean#L12) |
| Uniform measure at a real argument | `EffectiveEM.HasPolynomialMeasure` | [MeasureStatement.lean:17](EffectiveEM/Main/MeasureStatement.lean#L17) |
| Theorem 1 with computable constants | `EffectiveEM.effective_polynomial_measure_e_thueMorse_explicit` | [MainTheorem.lean:313](EffectiveEM/Main/MainTheorem.lean#L313) |
| Theorem 1 in existential form | `EffectiveEM.effective_polynomial_measure_e_thueMorse` | [MainTheorem.lean:351](EffectiveEM/Main/MainTheorem.lean#L351) |
| Corollary 1 with computable constants | `EffectiveEM.effective_polynomial_measure_exp_rat_thueMorse_explicit` | [MainTheorem.lean:339](EffectiveEM/Main/MainTheorem.lean#L339) |
| Corollary 1 in existential form | `EffectiveEM.effective_polynomial_measure_exp_rat_thueMorse` | [MainTheorem.lean:364](EffectiveEM/Main/MainTheorem.lean#L364) |
| Remark 5.3, degree dependence | `EffectiveEM.eThueMorseKappa_le_poly` | [DegreeBound.lean:92](EffectiveEM/Main/DegreeBound.lean#L92) |

Theorem A takes $K_d$ to be `expCost d 1 1`. The general bound uses exponent $d+\eta$ for $\eta>0$ and only bounds the positive-degree coefficients. Setting $\eta=1$ gives the stated polynomial inequality, including degree zero.

| Result | Lean declaration | Source |
| --- | --- | --- |
| Full rank at every positive Hermite order | `EffectiveEM.Hermite.hermite_det_ne_zero_all` | [HermiteAllOrder.lean:78](EffectiveEM/Hermite/HermiteAllOrder.lean#L78) |
| Denominator of the constant | `EffectiveEM.Hermite.expCost` | [MeasureCost.lean:15](EffectiveEM/Hermite/MeasureCost.lean#L15) |
| General exponent | `EffectiveEM.Hermite.exp_polynomial_measure_all` | [ExponentialMeasure.lean:117](EffectiveEM/Hermite/ExponentialMeasure.lean#L117) |
| Theorem A | `EffectiveEM.Hermite.exp_polynomial_measure` | [ExponentialMeasure.lean:128](EffectiveEM/Hermite/ExponentialMeasure.lean#L128) |

## 2. Effective exponential subspace box

### Lemmas 2.1 and 2.2

The two-point estimate adds the terminal vanishing order at $1$ to the weighted order at $0$. A maximum-weight basis computes the filtration cost on the orbit span. Submodularity gives a unique largest invariant subspace among the nonzero subspaces of least slope.

| Result | Lean declaration | Source |
| --- | --- | --- |
| Diagonal differential identity | `EffectiveEM.Subspace.Differential.iterate_derivative_diagonal_exponential` | [DifferentialWronskian.lean:127](EffectiveEM/Subspace/DifferentialWronskian.lean#L127) |
| Independence of exponential modes | `EffectiveEM.Subspace.Differential.exponential_modes_independent` | [DifferentialWronskian.lean:102](EffectiveEM/Subspace/DifferentialWronskian.lean#L102) |
| Wronskian nonvanishing | `EffectiveEM.Subspace.Differential.wronskian_ne_zero_of_linearIndependent` | [DifferentialWronskian.lean:260](EffectiveEM/Subspace/DifferentialWronskian.lean#L260) |
| Lemma 2.1, origin estimate | `EffectiveEM.Subspace.Differential.weighted_origin_order` | [DifferentialWronskian.lean:867](EffectiveEM/Subspace/DifferentialWronskian.lean#L867) |
| Lemma 2.1, two-point estimate | `EffectiveEM.Subspace.Differential.weighted_two_point_order` | [DifferentialWronskian.lean:883](EffectiveEM/Subspace/DifferentialWronskian.lean#L883) |
| Maximum-weight basis | `EffectiveEM.Subspace.WeightBasis.exists_weight_max_basis` | [WeightBasis.lean:29](EffectiveEM/Subspace/WeightBasis.lean#L29) |
| Filtration cost in basis coordinates | `EffectiveEM.Subspace.exists_basis_weight_eq_filtrationCost` | [SubspaceSlope.lean:246](EffectiveEM/Subspace/SubspaceSlope.lean#L246) |
| Lemma 2.2, submodularity | `EffectiveEM.Subspace.filtrationCost_submodular` | [SubspaceSlope.lean:54](EffectiveEM/Subspace/SubspaceSlope.lean#L54) |
| Lemma 2.2, maximal minimizer | `EffectiveEM.Subspace.existsUnique_maximal_minimal_slope` | [SubspaceSlope.lean:132](EffectiveEM/Subspace/SubspaceSlope.lean#L132) |
| Separation of slopes | `EffectiveEM.Subspace.slope_separation` | [SubspaceSlope.lean:305](EffectiveEM/Subspace/SubspaceSlope.lean#L305) |

### Theorem 2 and Proposition 2.3

The starting scale $4m^2$ recovers the minimizing subspace from the origin equations. The basis height and scale threshold occur in the conclusion of Theorem 2. In Proposition 2.3 the integral normal is chosen before the real size parameter $M_0$, so one normal works for all allowed $M_0$.

| Result | Lean declaration | Source |
| --- | --- | --- |
| Starting scale | `EffectiveEM.Subspace.startingScale` | [SiegelSmallSolutions.lean:25](EffectiveEM/Subspace/SiegelSmallSolutions.lean#L25) |
| Origin multiplier $R$ | `EffectiveEM.Subspace.originMultiplier` | [SiegelSmallSolutions.lean:16](EffectiveEM/Subspace/SiegelSmallSolutions.lean#L16) |
| Small integral solutions | `EffectiveEM.Subspace.exists_small_kernel_vector_at_scale` | [SiegelSmallSolutions.lean:377](EffectiveEM/Subspace/SiegelSmallSolutions.lean#L377) |
| Orbit spans of small solutions | `EffectiveEM.Subspace.Differential.iSup_small_kernel_orbitSpan_eq` | [SiegelSmallSolutions.lean:1572](EffectiveEM/Subspace/SiegelSmallSolutions.lean#L1572) |
| Recovery from the origin system | `EffectiveEM.Subspace.ambient_origin_orbits_span` | [SiegelSmallSolutions.lean:824](EffectiveEM/Subspace/SiegelSmallSolutions.lean#L824) |
| Integral basis from the origin orbits | `EffectiveEM.Subspace.Differential.exists_integral_basis_originOrbit` | [SiegelSmallSolutions.lean:1354](EffectiveEM/Subspace/SiegelSmallSolutions.lean#L1354) |
| Basis height $E_0$ | `EffectiveEM.Subspace.effectiveBoxBasisHeight` | [EffectiveBox.lean:739](EffectiveEM/Subspace/EffectiveBox.lean#L739) |
| Spanning by bounded auxiliaries | `EffectiveEM.Subspace.boundedAuxiliaries_span` | [EffectiveBox.lean:617](EffectiveEM/Subspace/EffectiveBox.lean#L617) |
| Taylor expansion in the box | `EffectiveEM.Subspace.Differential.discrete_box_taylor` | [EffectiveBox.lean:79](EffectiveEM/Subspace/EffectiveBox.lean#L79) |
| Terminal vanishing by integrality | `EffectiveEM.Subspace.terminal_jets_zero_of_discrete_box` | [EffectiveBox.lean:369](EffectiveEM/Subspace/EffectiveBox.lean#L369) |
| Scale threshold $t_*$ | `EffectiveEM.Subspace.effectiveBoxThreshold` | [EffectiveBox.lean:746](EffectiveEM/Subspace/EffectiveBox.lean#L746) |
| Theorem 2 | `EffectiveEM.Subspace.effective_exponential_subspace_box` | [EffectiveBox.lean:756](EffectiveEM/Subspace/EffectiveBox.lean#L756) |
| Lift identity | `EffectiveEM.Subspace.polynomial_matrix_lift_identity` | [PolynomialMatrixLift.lean:119](EffectiveEM/Subspace/PolynomialMatrixLift.lean#L119) |
| Strict cost bound | `EffectiveEM.Subspace.matrix_lift_cost_lt` | [PolynomialMatrixLift.lean:326](EffectiveEM/Subspace/PolynomialMatrixLift.lean#L326) |
| Nonzero degree moment | `EffectiveEM.Subspace.exists_nonzero_degree_moment` | [PolynomialMatrixLift.lean:257](EffectiveEM/Subspace/PolynomialMatrixLift.lean#L257) |
| Proposition 2.3 | `EffectiveEM.Subspace.polynomial_matrix_lift` | [PolynomialMatrixLift.lean:454](EffectiveEM/Subspace/PolynomialMatrixLift.lean#L454) |
| Lift with integer height and threshold bounds | `EffectiveEM.Subspace.polynomial_matrix_lift_bounded` | [IntegerBounds.lean:125](EffectiveEM/Subspace/IntegerBounds.lean#L125) |

The two-coordinate witness uses eigenvalues $0,-1$, weights $0,1$ and the second coordinate row. The row is nonzero and belongs to the box at every scale.

| Result | Lean declaration | Source |
| --- | --- | --- |
| Nonzero row | `EffectiveEM.Subspace.TwoCoordinateWitness.y_ne_zero` | [Verification.lean:115](EffectiveEM/Subspace/Verification.lean#L115) |
| Box membership | `EffectiveEM.Subspace.TwoCoordinateWitness.y_inDiscreteBox` | [Verification.lean:127](EffectiveEM/Subspace/Verification.lean#L127) |
| Two-coordinate non-vacuity witness | `EffectiveEM.Subspace.TwoCoordinateWitness.effective_box_nonvacuous` | [Verification.lean:146](EffectiveEM/Subspace/Verification.lean#L146) |

## 3. Base-uniform transcendence measure

The signed series $f$ satisfies $f(z)=(1-z)f(z^2)$. At $z=1/B$ its value is $\xi=B/(B-1)-2T_B$. Proposition 3.1 bounds nonzero integer polynomials at $\xi$ uniformly in $B$.

| Result | Lean declaration | Source |
| --- | --- | --- |
| Sign from the binary digit sum | `EffectiveEM.Mahler.mahlerSign_eq_of_digits` | [MahlerProduct.lean:44](EffectiveEM/Mahler/MahlerProduct.lean#L44) |
| Functional equation | `EffectiveEM.Mahler.mahlerF_functional` | [MahlerProduct.lean:114](EffectiveEM/Mahler/MahlerProduct.lean#L114) |
| Infinite product | `EffectiveEM.Mahler.mahlerF_eq_tprod` | [MahlerProduct.lean:162](EffectiveEM/Mahler/MahlerProduct.lean#L162) |
| Value at the reciprocal base | `EffectiveEM.Mahler.xi` | [MahlerProduct.lean:71](EffectiveEM/Mahler/MahlerProduct.lean#L71) |
| Relation to $T_B$ | `EffectiveEM.Mahler.xi_eq_tmSeries` | [MahlerProduct.lean:280](EffectiveEM/Mahler/MahlerProduct.lean#L280) |
| High-contact auxiliary polynomial | `EffectiveEM.Mahler.exists_high_contact_polynomial` | [MahlerAuxiliary.lean:160](EffectiveEM/Mahler/MahlerAuxiliary.lean#L160) |
| Contact and factor height | `EffectiveEM.Mahler.exists_bounded_mahler_auxiliary` | [BoundedAuxiliary.lean:99](EffectiveEM/Mahler/BoundedAuxiliary.lean#L99) |
| Proposition 3.1 | `EffectiveEM.Mahler.mahler_transcendence_measure_uniform` | [MahlerTranscendenceMeasure.lean:586](EffectiveEM/Mahler/MahlerTranscendenceMeasure.lean#L586) |
| Quadratic Mahler exponent | `EffectiveEM.Mahler.mahler_transcendence_measure_explicit` | [MahlerTranscendenceMeasure.lean:567](EffectiveEM/Mahler/MahlerTranscendenceMeasure.lean#L567) |

## 4. Auxiliary construction

The affine substitution clears denominators before the cascade. For positive second degree $d+1$, Lemma 4.1 uses $D=16(d+1)$ and produces a polynomial matrix with a scalar identity block. Lemma 4.2 excludes short integral relations on the cascade vector at sufficiently large dyadic scales.

| Result | Lean declaration | Source |
| --- | --- | --- |
| Affine substitution | `EffectiveEM.Cascade.affineNumerator_eval` | [AffineTransform.lean:66](EffectiveEM/Cascade/AffineTransform.lean#L66) |
| Common exponent in pseudo-division | `EffectiveEM.Cascade.pseudoDivision_commonExponent` | [CascadePseudoDivision.lean:80](EffectiveEM/Cascade/CascadePseudoDivision.lean#L80) |
| Truncated inverse series | `EffectiveEM.Cascade.truncatedInvCoeff_uniform` | [CascadeInverseSeries.lean:311](EffectiveEM/Cascade/CascadeInverseSeries.lean#L311) |
| Cascade tail | `EffectiveEM.Cascade.cascade_row_tail` | [CascadeTail.lean:20](EffectiveEM/Cascade/CascadeTail.lean#L20) |
| Kernel from minors | `EffectiveEM.Cascade.exists_cramer_kernel` | [CascadeMinors.lean:44](EffectiveEM/Cascade/CascadeMinors.lean#L44) |
| Polynomial kernel and height | `EffectiveEM.Cascade.cascade_polynomial_kernel` | [MahlerCascadeKernel.lean:58](EffectiveEM/Cascade/MahlerCascadeKernel.lean#L58) |
| Lemma 4.1, cascade kernel | `EffectiveEM.Cascade.mahler_cascade_kernel` | [MahlerCascadeKernel.lean:365](EffectiveEM/Cascade/MahlerCascadeKernel.lean#L365) |
| Cascade with explicit constants | `EffectiveEM.Cascade.mahler_cascade_kernel_explicit` | [MahlerCascadeKernel.lean:195](EffectiveEM/Cascade/MahlerCascadeKernel.lean#L195) |
| Lemma 4.2, uniform kernel exclusion | `EffectiveEM.Cascade.uniform_kernel_exclusion` | [KernelExclusion.lean:237](EffectiveEM/Cascade/KernelExclusion.lean#L237) |
| Exclusion with separate coefficient | `EffectiveEM.Cascade.kernel_exclusion_explicit` | [KernelExclusion.lean:248](EffectiveEM/Cascade/KernelExclusion.lean#L248) |

## 5. Fixed matrices and finite-dimensional descent

Lemma 5.1 is split into determinant, weight, normal and dimension arguments. Lemma 5.2 combines the strict enlargement with preservation of vanishing at the specialization. Iterating reaches a space containing $1$, which cannot vanish.

| Result | Lean declaration | Source |
| --- | --- | --- |
| Nested monomial bases | `EffectiveEM.Descent.exists_descent_monomial_bases` | [FixedMatrixGrading.lean:177](EffectiveEM/Descent/FixedMatrixGrading.lean#L177) |
| Explicit grading cutoff | `EffectiveEM.Descent.descent_cutoff` | [FixedMatrixGrading.lean:212](EffectiveEM/Descent/FixedMatrixGrading.lean#L212) |
| Universal matrix specialization | `EffectiveEM.Descent.fixed_template_specialize` | [FixedMatrixTemplate.lean:51](EffectiveEM/Descent/FixedMatrixTemplate.lean#L51) |
| Integral quotient reduction | `EffectiveEM.Descent.fixed_integral_reduction` | [FixedMatrixReduction.lean:31](EffectiveEM/Descent/FixedMatrixReduction.lean#L31) |
| Cramer bound on reduction | `EffectiveEM.Descent.bounded_integral_reduction` | [BoundedReduction.lean:97](EffectiveEM/Descent/BoundedReduction.lean#L97) |
| Lemma 5.1, determinant | `EffectiveEM.Descent.fixed_descent_det_ne_zero` | [BoundedRows.lean:176](EffectiveEM/Descent/BoundedRows.lean#L176) |
| Nonvanishing at $e$ | `EffectiveEM.Descent.evalAtE_ne_zero` | [BoundedRows.lean:15](EffectiveEM/Descent/BoundedRows.lean#L15) |
| Lemma 5.1, weights | `EffectiveEM.Descent.fixed_descent_weight_bounds` | [BoundedRows.lean:145](EffectiveEM/Descent/BoundedRows.lean#L145) |
| Lemma 5.1, fixed normal | `EffectiveEM.Descent.fixed_normal_for_rows` | [BoundedRows.lean:290](EffectiveEM/Descent/BoundedRows.lean#L290) |
| Bounded row normal | `EffectiveEM.Descent.fixed_normal_for_rows_bounded` | [BoundedRows.lean:201](EffectiveEM/Descent/BoundedRows.lean#L201) |
| Lemma 5.1, strict enlargement | `EffectiveEM.Descent.add_normal_relations_strict` | [FixedMatrixDescent.lean:176](EffectiveEM/Descent/FixedMatrixDescent.lean#L176) |
| Lemma 5.1, fixed-matrix step | `EffectiveEM.Descent.fixed_descent_step_of_rows` | [FixedMatrixDescent.lean:198](EffectiveEM/Descent/FixedMatrixDescent.lean#L198) |
| Data for a fixed pattern | `EffectiveEM.Descent.FixedPatternInput` | [FixedMatrixDescent.lean:254](EffectiveEM/Descent/FixedMatrixDescent.lean#L254) |
| Reduced rows at a specialization | `EffectiveEM.Descent.specialize_reduced_rows` | [FixedMatrixReduction.lean:160](EffectiveEM/Descent/FixedMatrixReduction.lean#L160) |
| Contraction of the normal | `EffectiveEM.Descent.contract_fixed_normal` | [FixedMatrixDescent.lean:141](EffectiveEM/Descent/FixedMatrixDescent.lean#L141) |
| Lemma 5.2, specialization invariant | `EffectiveEM.Descent.fixed_pattern_step` | [FixedMatrixDescent.lean:276](EffectiveEM/Descent/FixedMatrixDescent.lean#L276) |
| Finite descent chain | `EffectiveEM.Descent.fixed_descent_chain` | [FixedMatrixDescent.lean:47](EffectiveEM/Descent/FixedMatrixDescent.lean#L47) |
| Contradiction uniform over patterns | `EffectiveEM.Descent.fixed_matrix_descent_contradiction` | [FixedMatrixDescent.lean:442](EffectiveEM/Descent/FixedMatrixDescent.lean#L442) |
| Uniform bound for the descent | `EffectiveEM.Descent.bounded_matrix_descent_contradiction` | [BoundedDescent.lean:376](EffectiveEM/Descent/BoundedDescent.lean#L376) |

The cascade handles positive $Y$-degree. The Hermite measure handles degree zero. Taking common bounds over the finitely many exact degrees proves Theorem 1.

| Result | Lean declaration | Source |
| --- | --- | --- |
| Positive-degree threshold | `EffectiveEM.dyadic_value_threshold` | [MainTheorem.lean:150](EffectiveEM/Main/MainTheorem.lean#L150) |
| Scale with explicit coefficient and exponent | `EffectiveEM.dyadic_value_threshold_explicit` | [MainTheorem.lean:111](EffectiveEM/Main/MainTheorem.lean#L111) |
| Degree zero | `EffectiveEM.hasExactPolynomialMeasure_exp_one_zero` | [MeasureByDegree.lean:146](EffectiveEM/Main/MeasureByDegree.lean#L146) |
| Passage to bounded degree | `EffectiveEM.hasPolynomialMeasure_of_exact` | [MeasureByDegree.lean:92](EffectiveEM/Main/MeasureByDegree.lean#L92) |
| Assembly of the measure | `EffectiveEM.hasPolynomialMeasure_of_dyadic_thresholds` | [MainTheorem.lean:252](EffectiveEM/Main/MainTheorem.lean#L252) |
| Theorem 1 with computable constants | `EffectiveEM.effective_polynomial_measure_e_thueMorse_explicit` | [MainTheorem.lean:313](EffectiveEM/Main/MainTheorem.lean#L313) |
| Theorem 1 in existential form | `EffectiveEM.effective_polynomial_measure_e_thueMorse` | [MainTheorem.lean:351](EffectiveEM/Main/MainTheorem.lean#L351) |

## 6. Rational powers and formalization

The resultant argument first treats a positive rational power. Reversing the coefficients in $X$ transfers the bound to its reciprocal. Corollary 1 instantiates this reduction with Theorem 1. The quadratic example takes $B=2$, $H=1$ and bidegree $(2,1)$.

| Result | Lean declaration | Source |
| --- | --- | --- |
| Rational-exponent reduction | `EffectiveEM.hasPolynomialMeasure_exp_rat` | [RationalExponent.lean:645](EffectiveEM/Main/RationalExponent.lean#L645) |
| Rational transfer with prescribed constants | `EffectiveEM.rationalMeasure_explicit` | [RationalExponent.lean:654](EffectiveEM/Main/RationalExponent.lean#L654) |
| Corollary 1 with computable constants | `EffectiveEM.effective_polynomial_measure_exp_rat_thueMorse_explicit` | [MainTheorem.lean:339](EffectiveEM/Main/MainTheorem.lean#L339) |
| Corollary 1 in existential form | `EffectiveEM.effective_polynomial_measure_exp_rat_thueMorse` | [MainTheorem.lean:364](EffectiveEM/Main/MainTheorem.lean#L364) |
| Remark 5.3, degree dependence | `EffectiveEM.eThueMorseKappa_le_poly` | [DegreeBound.lean:92](EffectiveEM/Main/DegreeBound.lean#L92) |
| Non-vacuity witness for $X^2-Y$ | `EffectiveEM.effective_polynomial_measure_x_squared_sub_y` | [MainTheorem.lean:377](EffectiveEM/Main/MainTheorem.lean#L377) |

The explicit theorems evaluate the bound with natural-number functions of the degrees and, for Corollary 1, the exponent. The existential forms use these same constants.

## Attribution

The exponential subspace argument builds on [Truth Mines](https://github.com/tomato414941/truth-mines) by `tomato414941`. [PR #408](https://github.com/tomato414941/truth-mines/pull/408) treats rational Taylor exponential sums. [PR #411](https://github.com/tomato414941/truth-mines/pull/411) applies the polynomial lift to exponential and Mahler disjointness. Here minimal-slope selection gives bounds for the basis height and the scale threshold.

The monomial growth and relation-space arguments in Section 5 follow the moving-target methods of N. Steinmetz (1986), *J. Reine Angew. Math.* **368**, 134–141, and M. Ru and P. Vojta (1997), *Invent. Math.* **127**, 51–65.
