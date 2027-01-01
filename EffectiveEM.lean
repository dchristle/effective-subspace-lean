import EffectiveEM.Main.MainTheorem
import EffectiveEM.Subspace.Verification

/-! # Effective algebraic independence measures for e and the Thue–Morse constant -/

set_option warningAsError true

-- Theorem A
#print axioms EffectiveEM.Hermite.hermite_det_ne_zero_all
#print axioms EffectiveEM.Hermite.exp_polynomial_measure_all
#print axioms EffectiveEM.Hermite.exp_polynomial_measure

-- Section 2 · Exponential subspace box
#print axioms EffectiveEM.Subspace.WeightBasis.exists_weight_max_basis
#print axioms EffectiveEM.Subspace.filtrationCost_submodular
#print axioms EffectiveEM.Subspace.exists_basis_weight_eq_filtrationCost
#print axioms EffectiveEM.Subspace.existsUnique_maximal_minimal_slope
#print axioms EffectiveEM.Subspace.slope_separation
#print axioms EffectiveEM.Subspace.Differential.iterate_derivative_diagonal_exponential
#print axioms EffectiveEM.Subspace.Differential.exponential_modes_independent
#print axioms EffectiveEM.Subspace.Differential.wronskian_ne_zero_of_linearIndependent
#print axioms EffectiveEM.Subspace.Differential.weighted_origin_order
#print axioms EffectiveEM.Subspace.Differential.weighted_two_point_order
#print axioms EffectiveEM.Subspace.Differential.discrete_box_taylor
#print axioms EffectiveEM.Subspace.exists_small_kernel_vector_at_scale
#print axioms EffectiveEM.Subspace.Differential.iSup_small_kernel_orbitSpan_eq
#print axioms EffectiveEM.Subspace.ambient_origin_orbits_span
#print axioms EffectiveEM.Subspace.Differential.exists_integral_basis_originOrbit
#print axioms EffectiveEM.Subspace.boundedAuxiliaries_span
#print axioms EffectiveEM.Subspace.terminal_jets_zero_of_discrete_box
#print axioms EffectiveEM.Subspace.effective_exponential_subspace_box
#print axioms EffectiveEM.Subspace.polynomial_matrix_lift_identity
#print axioms EffectiveEM.Subspace.matrix_lift_cost_lt
#print axioms EffectiveEM.Subspace.exists_nonzero_degree_moment
#print axioms EffectiveEM.Subspace.polynomial_matrix_lift
#print axioms EffectiveEM.Subspace.TwoCoordinateWitness.y_ne_zero
#print axioms EffectiveEM.Subspace.TwoCoordinateWitness.y_inDiscreteBox
#print axioms EffectiveEM.Subspace.TwoCoordinateWitness.effective_box_nonvacuous

-- Section 3 · Uniform Mahler measure
#print axioms EffectiveEM.Mahler.mahlerSign_eq_of_digits
#print axioms EffectiveEM.Mahler.mahlerF_functional
#print axioms EffectiveEM.Mahler.mahlerF_eq_tprod
#print axioms EffectiveEM.Mahler.xi_eq_tmSeries
#print axioms EffectiveEM.Mahler.mahler_transcendence_measure_uniform
#print axioms EffectiveEM.Mahler.exists_bounded_mahler_auxiliary
#print axioms EffectiveEM.Mahler.mahler_transcendence_measure_explicit

-- Section 4 · Auxiliary construction
#print axioms EffectiveEM.Cascade.cascade_polynomial_kernel
#print axioms EffectiveEM.Cascade.mahler_cascade_kernel
#print axioms EffectiveEM.Cascade.uniform_kernel_exclusion
#print axioms EffectiveEM.Cascade.mahler_cascade_kernel_explicit
#print axioms EffectiveEM.Cascade.kernel_exclusion_explicit

-- Section 5 · Fixed matrices and descent
#print axioms EffectiveEM.Descent.evalAtE_ne_zero
#print axioms EffectiveEM.Descent.fixed_descent_det_ne_zero
#print axioms EffectiveEM.Descent.fixed_descent_weight_bounds
#print axioms EffectiveEM.Descent.fixed_normal_for_rows
#print axioms EffectiveEM.Descent.add_normal_relations_strict
#print axioms EffectiveEM.Descent.specialize_reduced_rows
#print axioms EffectiveEM.Descent.contract_fixed_normal
#print axioms EffectiveEM.Descent.fixed_descent_step_of_rows
#print axioms EffectiveEM.Descent.fixed_pattern_step
#print axioms EffectiveEM.Descent.fixed_descent_chain
#print axioms EffectiveEM.Descent.fixed_matrix_descent_contradiction
#print axioms EffectiveEM.Descent.descent_cutoff
#print axioms EffectiveEM.Descent.bounded_matrix_descent_contradiction

-- Sections 5 and 6 · Theorem 1, Corollary 1 and the quadratic example
#print axioms EffectiveEM.dyadic_value_threshold
#print axioms EffectiveEM.hasExactPolynomialMeasure_exp_one_zero
#print axioms EffectiveEM.hasPolynomialMeasure_of_dyadic_thresholds
#print axioms EffectiveEM.hasPolynomialMeasure_exp_rat
#print axioms EffectiveEM.effective_polynomial_measure_e_thueMorse
#print axioms EffectiveEM.effective_polynomial_measure_exp_rat_thueMorse
#print axioms EffectiveEM.effective_polynomial_measure_x_squared_sub_y
#print axioms EffectiveEM.eThueMorseC
#print axioms EffectiveEM.eThueMorseKappa
#print axioms EffectiveEM.expRatThueMorseC
#print axioms EffectiveEM.expRatThueMorseKappa
#print axioms EffectiveEM.one_le_eThueMorseC
#print axioms EffectiveEM.one_le_eThueMorseKappa
#print axioms EffectiveEM.one_le_expRatThueMorseC
#print axioms EffectiveEM.one_le_expRatThueMorseKappa
#print axioms EffectiveEM.dyadic_value_threshold_explicit
#print axioms EffectiveEM.effective_polynomial_measure_e_thueMorse_explicit
#print axioms EffectiveEM.effective_polynomial_measure_exp_rat_thueMorse_explicit
#print axioms EffectiveEM.eThueMorseKappa_le_poly
