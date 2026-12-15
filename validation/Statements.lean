import Paper
import Mathlib.Util.AssertNoSorry

-- 1. Theorems 1.1 and 1.2, Corollary 1.4 and Theorem 1.5 (base proofs)
#check MAKH.AB.Front.theorem_A_compactness
assert_no_sorry MAKH.AB.Front.theorem_A_compactness
#print axioms MAKH.AB.Front.theorem_A_compactness
#check MAKH.AB.Front.theorem_B_compactness
assert_no_sorry MAKH.AB.Front.theorem_B_compactness
#print axioms MAKH.AB.Front.theorem_B_compactness
#check MAKH.PaperOne.theorem_1_1
assert_no_sorry MAKH.PaperOne.theorem_1_1
#print axioms MAKH.PaperOne.theorem_1_1
#check MAKH.PaperOne.theorem_1_3_prescribed_trace
assert_no_sorry MAKH.PaperOne.theorem_1_3_prescribed_trace
#print axioms MAKH.PaperOne.theorem_1_3_prescribed_trace
#check MAKH.TwoPoint.trace_converse_sup
assert_no_sorry MAKH.TwoPoint.trace_converse_sup
#print axioms MAKH.TwoPoint.trace_converse_sup
#check MAKH.Flat.prescribed_trace_operator_iff
assert_no_sorry MAKH.Flat.prescribed_trace_operator_iff
#print axioms MAKH.Flat.prescribed_trace_operator_iff

-- 2. Projection, compactness and approximation
#check MAKH.Abp.trace_identity
assert_no_sorry MAKH.Abp.trace_identity
#print axioms MAKH.Abp.trace_identity
#check MAKH.Abp.lemma_2_1
assert_no_sorry MAKH.Abp.lemma_2_1
#print axioms MAKH.Abp.lemma_2_1
#check MAKH.AB.Front.simultaneous_approximation
assert_no_sorry MAKH.AB.Front.simultaneous_approximation
#print axioms MAKH.AB.Front.simultaneous_approximation

-- 3. The scale and the smooth bound
#check MAKH.AB.Front.top_interpolation
assert_no_sorry MAKH.AB.Front.top_interpolation
#print axioms MAKH.AB.Front.top_interpolation
#check MAKH.AB.Front.ratio_small_of_compactness
assert_no_sorry MAKH.AB.Front.ratio_small_of_compactness
#print axioms MAKH.AB.Front.ratio_small_of_compactness
#check MAKH.AB.Front.smooth_apriori
assert_no_sorry MAKH.AB.Front.smooth_apriori
#print axioms MAKH.AB.Front.smooth_apriori

-- 4. Curvature, support and continuity
#check MAKH.AB.Section41.fourth_uniform
assert_no_sorry MAKH.AB.Section41.fourth_uniform
#print axioms MAKH.AB.Section41.fourth_uniform
#check MAKH.AB.Front.log_lower_support
assert_no_sorry MAKH.AB.Front.log_lower_support
#print axioms MAKH.AB.Front.log_lower_support
#check MAKH.AB.gradient_inequality
assert_no_sorry MAKH.AB.gradient_inequality
#print axioms MAKH.AB.gradient_inequality
#check MAKH.AB.Front.reciprocal_at_every_point
assert_no_sorry MAKH.AB.Front.reciprocal_at_every_point
#print axioms MAKH.AB.Front.reciprocal_at_every_point
#check MAKH.AB.Auxiliary.weighted_eigenvalue_from_geometry
assert_no_sorry MAKH.AB.Auxiliary.weighted_eigenvalue_from_geometry
#print axioms MAKH.AB.Auxiliary.weighted_eigenvalue_from_geometry
#check MAKH.AB.Auxiliary.solve
assert_no_sorry MAKH.AB.Auxiliary.solve
#print axioms MAKH.AB.Auxiliary.solve

-- 5. Comparison and the first loss
#check MAKH.AB.SecondVariation.second_jacobi
assert_no_sorry MAKH.AB.SecondVariation.second_jacobi
#print axioms MAKH.AB.SecondVariation.second_jacobi
#check MAKH.AB.Section51.corrected_acceleration
assert_no_sorry MAKH.AB.Section51.corrected_acceleration
#print axioms MAKH.AB.Section51.corrected_acceleration
#check MAKH.AB.Section51.radial_variations
assert_no_sorry MAKH.AB.Section51.radial_variations
#print axioms MAKH.AB.Section51.radial_variations
#check MAKH.AB.Section51.radial_sum
assert_no_sorry MAKH.AB.Section51.radial_sum
#print axioms MAKH.AB.Section51.radial_sum
#check MAKH.AB.Lift.Patch.trace_bound
assert_no_sorry MAKH.AB.Lift.Patch.trace_bound
#print axioms MAKH.AB.Lift.Patch.trace_bound
#check MAKH.AB.mixed_error
assert_no_sorry MAKH.AB.mixed_error
#print axioms MAKH.AB.mixed_error
#check MAKH.AB.Section55.hessian_parts
assert_no_sorry MAKH.AB.Section55.hessian_parts
#print axioms MAKH.AB.Section55.hessian_parts
#check MAKH.AB.Section55.weak_hessian_limit
assert_no_sorry MAKH.AB.Section55.weak_hessian_limit
#print axioms MAKH.AB.Section55.weak_hessian_limit
#check MAKH.AB.no_refinement
assert_no_sorry MAKH.AB.no_refinement
#print axioms MAKH.AB.no_refinement

-- 6. Prescribed trace and sharpness
#check MAKH.Frozen.extend_exact
assert_no_sorry MAKH.Frozen.extend_exact
#print axioms MAKH.Frozen.extend_exact
#check MAKH.Frozen.extend_concave
assert_no_sorry MAKH.Frozen.extend_concave
#print axioms MAKH.Frozen.extend_concave
#check MAKH.Frozen.extend_elliptic
assert_no_sorry MAKH.Frozen.extend_elliptic
#print axioms MAKH.Frozen.extend_elliptic
#check MAKH.Frozen.project_lipschitz
assert_no_sorry MAKH.Frozen.project_lipschitz
#print axioms MAKH.Frozen.project_lipschitz
#check MAKH.Frozen.affine_coefficient
assert_no_sorry MAKH.Frozen.affine_coefficient
#print axioms MAKH.Frozen.affine_coefficient
#check MAKH.TraceForward.global_forward
assert_no_sorry MAKH.TraceForward.global_forward
#print axioms MAKH.TraceForward.global_forward
#check MAKH.Flat.torus_controlled_operator
assert_no_sorry MAKH.Flat.torus_controlled_operator
#print axioms MAKH.Flat.torus_controlled_operator

-- 7. Existence and identification
#check MAKH.AB.Section71.log_segment
assert_no_sorry MAKH.AB.Section71.log_segment
#print axioms MAKH.AB.Section71.log_segment
#check MAKH.AB.Section71.averaged_symbol
assert_no_sorry MAKH.AB.Section71.averaged_symbol
#print axioms MAKH.AB.Section71.averaged_symbol
#check MAKH.AH.solution_unique
assert_no_sorry MAKH.AH.solution_unique
#print axioms MAKH.AH.solution_unique
#check MAKH.AH.ordinary_completion
assert_no_sorry MAKH.AH.ordinary_completion
#print axioms MAKH.AH.ordinary_completion
#check MAKH.AH.viscosity_iff_solution_of_exists
assert_no_sorry MAKH.AH.viscosity_iff_solution_of_exists
#print axioms MAKH.AH.viscosity_iff_solution_of_exists
#check MAKH.KahlerMass.balanced_iff_unit
assert_no_sorry MAKH.KahlerMass.balanced_iff_unit
#print axioms MAKH.KahlerMass.balanced_iff_unit
#check MAKH.KahlerMass.normalized_classical_mass
assert_no_sorry MAKH.KahlerMass.normalized_classical_mass
#print axioms MAKH.KahlerMass.normalized_classical_mass
#check MAKH.PaperOne.kahler_product_dini
assert_no_sorry MAKH.PaperOne.kahler_product_dini
#print axioms MAKH.PaperOne.kahler_product_dini
#check MAKH.PaperOne.kahler_product_holder_mean
assert_no_sorry MAKH.PaperOne.kahler_product_holder_mean
#print axioms MAKH.PaperOne.kahler_product_holder_mean

-- 8. Fixed background, cutoff derivatives and effective modulus
#check MAKH.ABSharp.sharp_dilation_steps
assert_no_sorry MAKH.ABSharp.sharp_dilation_steps
#print axioms MAKH.ABSharp.sharp_dilation_steps
#check MAKH.ABSharp.Plane.sharp_cutoff_jets
assert_no_sorry MAKH.ABSharp.Plane.sharp_cutoff_jets
#print axioms MAKH.ABSharp.Plane.sharp_cutoff_jets
#check MAKH.ABSharp.Plane.first_jet_series
assert_no_sorry MAKH.ABSharp.Plane.first_jet_series
#print axioms MAKH.ABSharp.Plane.first_jet_series
#check MAKH.AB.build_cutoffs_with_C1
assert_no_sorry MAKH.AB.build_cutoffs_with_C1
#print axioms MAKH.AB.build_cutoffs_with_C1
#check MAKH.AB.theorem_B_nonDini_at_center
assert_no_sorry MAKH.AB.theorem_B_nonDini_at_center
#print axioms MAKH.AB.theorem_B_nonDini_at_center
#check MAKH.AB.theorem_B_effective
assert_no_sorry MAKH.AB.theorem_B_effective
#print axioms MAKH.AB.theorem_B_effective
#check MAKH.AB.effective_nonDini_at_center
assert_no_sorry MAKH.AB.effective_nonDini_at_center
#print axioms MAKH.AB.effective_nonDini_at_center

-- Numbered edition. Main results
#check MAKH.Numbered.theorem_1_1
assert_no_sorry MAKH.Numbered.theorem_1_1
#print axioms MAKH.Numbered.theorem_1_1
#check MAKH.Numbered.theorem_1_2
assert_no_sorry MAKH.Numbered.theorem_1_2
#print axioms MAKH.Numbered.theorem_1_2
#check MAKH.Numbered.corollary_1_4
assert_no_sorry MAKH.Numbered.corollary_1_4
#print axioms MAKH.Numbered.corollary_1_4
#check MAKH.Numbered.theorem_1_5_forward
assert_no_sorry MAKH.Numbered.theorem_1_5_forward
#print axioms MAKH.Numbered.theorem_1_5_forward
#check MAKH.Numbered.theorem_1_5_iff
assert_no_sorry MAKH.Numbered.theorem_1_5_iff
#print axioms MAKH.Numbered.theorem_1_5_iff
#check MAKH.Numbered.theorem_1_5_nonDini
assert_no_sorry MAKH.Numbered.theorem_1_5_nonDini
#print axioms MAKH.Numbered.theorem_1_5_nonDini

-- Numbered edition. Sections 4 and 6
#check MAKH.AB.Front.log_lower_support_real_exponent
assert_no_sorry MAKH.AB.Front.log_lower_support_real_exponent
#print axioms MAKH.AB.Front.log_lower_support_real_exponent
#check MAKH.AB.gradient_inequality_in_columns
assert_no_sorry MAKH.AB.gradient_inequality_in_columns
#print axioms MAKH.AB.gradient_inequality_in_columns
#check MAKH.AB.Auxiliary.finite_weighted_eigenvalue_from_geometry
assert_no_sorry MAKH.AB.Auxiliary.finite_weighted_eigenvalue_from_geometry
#print axioms MAKH.AB.Auxiliary.finite_weighted_eigenvalue_from_geometry
#check MAKH.Frozen.op_lipschitz_symmetric
assert_no_sorry MAKH.Frozen.op_lipschitz_symmetric
#print axioms MAKH.Frozen.op_lipschitz_symmetric
#check MAKH.TraceForward.frozen_operator_on_manifold
assert_no_sorry MAKH.TraceForward.frozen_operator_on_manifold
#print axioms MAKH.TraceForward.frozen_operator_on_manifold

-- Numbered edition. Holomorphic coordinates and the local product
#check MAKH.LocalPotential.solve_direction
assert_no_sorry MAKH.LocalPotential.solve_direction
#print axioms MAKH.LocalPotential.solve_direction
#check MAKH.LocalPotential.potential_germ
assert_no_sorry MAKH.LocalPotential.potential_germ
#print axioms MAKH.LocalPotential.potential_germ
#check MAKH.LocalPotential.cover_of_holomorphic
assert_no_sorry MAKH.LocalPotential.cover_of_holomorphic
#print axioms MAKH.LocalPotential.cover_of_holomorphic
#check MAKH.BT.Represents.recursion
assert_no_sorry MAKH.BT.Represents.recursion
#print axioms MAKH.BT.Represents.recursion
#check MAKH.BT.mixed_iff_contraction
assert_no_sorry MAKH.BT.mixed_iff_contraction
#print axioms MAKH.BT.mixed_iff_contraction
#check MAKH.BT.equal_on_smooth_tests
assert_no_sorry MAKH.BT.equal_on_smooth_tests
#print axioms MAKH.BT.equal_on_smooth_tests
#check MAKH.BT.represents_iff_recursive
assert_no_sorry MAKH.BT.represents_iff_recursive
#print axioms MAKH.BT.represents_iff_recursive
#check MAKH.BT.exists_unique_recursive
assert_no_sorry MAKH.BT.exists_unique_recursive
#print axioms MAKH.BT.exists_unique_recursive

-- Numbered edition. Corollary 7.3
#check MAKH.PaperOne.recursive_iff_bounded
assert_no_sorry MAKH.PaperOne.recursive_iff_bounded
#print axioms MAKH.PaperOne.recursive_iff_bounded
#check MAKH.PaperOne.corollary_7_3
assert_no_sorry MAKH.PaperOne.corollary_7_3
#print axioms MAKH.PaperOne.corollary_7_3
#check MAKH.PaperOne.corollary_7_3_holder
assert_no_sorry MAKH.PaperOne.corollary_7_3_holder
#print axioms MAKH.PaperOne.corollary_7_3_holder
#check MAKH.PaperOne.corollary_7_3_holder_mean
assert_no_sorry MAKH.PaperOne.corollary_7_3_holder_mean
#print axioms MAKH.PaperOne.corollary_7_3_holder_mean
#check MAKH.BT.Radial.sphere_hasDerivAt
assert_no_sorry MAKH.BT.Radial.sphere_hasDerivAt
#print axioms MAKH.BT.Radial.sphere_hasDerivAt
#check MAKH.BT.Radial.flux_ball
assert_no_sorry MAKH.BT.Radial.flux_ball
#print axioms MAKH.BT.Radial.flux_ball

-- Additional steps and geometric identifications.
#check MAKH.Abp.estimate_2_3_riemannian
assert_no_sorry MAKH.Abp.estimate_2_3_riemannian
#print axioms MAKH.Abp.estimate_2_3_riemannian
#check MAKH.Sharp.exact_intrinsic_atlas
assert_no_sorry MAKH.Sharp.exact_intrinsic_atlas
#print axioms MAKH.Sharp.exact_intrinsic_atlas
#check MAKH.AH.viscosity_iff_touch
assert_no_sorry MAKH.AH.viscosity_iff_touch
#print axioms MAKH.AH.viscosity_iff_touch
#check MAKH.ABEffective.riemannian_reduction
assert_no_sorry MAKH.ABEffective.riemannian_reduction
#print axioms MAKH.ABEffective.riemannian_reduction
#check MAKH.AB.Auxiliary.chain_exists
assert_no_sorry MAKH.AB.Auxiliary.chain_exists
#print axioms MAKH.AB.Auxiliary.chain_exists
#check MAKH.AB.Auxiliary.regularized_chains
assert_no_sorry MAKH.AB.Auxiliary.regularized_chains
#print axioms MAKH.AB.Auxiliary.regularized_chains
#check MAKH.AB.Auxiliary.graph_bounds
assert_no_sorry MAKH.AB.Auxiliary.graph_bounds
#print axioms MAKH.AB.Auxiliary.graph_bounds
#check MAKH.AB.Front.smooth_top_of_compactness
assert_no_sorry MAKH.AB.Front.smooth_top_of_compactness
#print axioms MAKH.AB.Front.smooth_top_of_compactness
#check MAKH.AB.Front.smooth_hessian_of_compactness
assert_no_sorry MAKH.AB.Front.smooth_hessian_of_compactness
#print axioms MAKH.AB.Front.smooth_hessian_of_compactness
#check MAKH.AB.smooth_data
assert_no_sorry MAKH.AB.smooth_data
#print axioms MAKH.AB.smooth_data
#check MAKH.AB.SecondVariation.initial_derivative
assert_no_sorry MAKH.AB.SecondVariation.initial_derivative
#print axioms MAKH.AB.SecondVariation.initial_derivative
#check MAKH.KahlerMass.balanced_iff
assert_no_sorry MAKH.KahlerMass.balanced_iff
#print axioms MAKH.KahlerMass.balanced_iff
#check MAKH.PaperOne.PotentialBall.classical_product
assert_no_sorry MAKH.PaperOne.PotentialBall.classical_product
#print axioms MAKH.PaperOne.PotentialBall.classical_product
#check MAKH.BT.decreasing_of_submean
assert_no_sorry MAKH.BT.decreasing_of_submean
#print axioms MAKH.BT.decreasing_of_submean
#check MAKH.BT.minor_expansion
assert_no_sorry MAKH.BT.minor_expansion
#print axioms MAKH.BT.minor_expansion
#check MAKH.LocalPotential.radial_primitive
assert_no_sorry MAKH.LocalPotential.radial_primitive
#print axioms MAKH.LocalPotential.radial_primitive
#check MAKH.BT.Radial.mean_hasDerivAt
assert_no_sorry MAKH.BT.Radial.mean_hasDerivAt
#print axioms MAKH.BT.Radial.mean_hasDerivAt
#check MAKH.BT.Radial.sphere_mono
assert_no_sorry MAKH.BT.Radial.sphere_mono
#print axioms MAKH.BT.Radial.sphere_mono
#check MAKH.BT.Radial.kernel_exists
assert_no_sorry MAKH.BT.Radial.kernel_exists
#print axioms MAKH.BT.Radial.kernel_exists
#check MAKH.BT.Radial.Kernel.monotone
assert_no_sorry MAKH.BT.Radial.Kernel.monotone
#print axioms MAKH.BT.Radial.Kernel.monotone
#check MAKH.BT.Radial.Kernel.levi_nonneg
assert_no_sorry MAKH.BT.Radial.Kernel.levi_nonneg
#print axioms MAKH.BT.Radial.Kernel.levi_nonneg
#check MAKH.BT.Radial.Kernel.hessian
assert_no_sorry MAKH.BT.Radial.Kernel.hessian
#print axioms MAKH.BT.Radial.Kernel.hessian
#check MAKH.AB.Largest.moving_smooth_at
assert_no_sorry MAKH.AB.Largest.moving_smooth_at
#print axioms MAKH.AB.Largest.moving_smooth_at
#check MAKH.AB.Largest.Spectrum.support_on_frame_ball
assert_no_sorry MAKH.AB.Largest.Spectrum.support_on_frame_ball
#print axioms MAKH.AB.Largest.Spectrum.support_on_frame_ball
#check MAKH.AB.Front.log_lower_support_ball
assert_no_sorry MAKH.AB.Front.log_lower_support_ball
#print axioms MAKH.AB.Front.log_lower_support_ball
#check MAKH.BT.Radial.Kernel.uniform_c2
assert_no_sorry MAKH.BT.Radial.Kernel.uniform_c2
#print axioms MAKH.BT.Radial.Kernel.uniform_c2
#check MAKH.BT.Radial.Kernel.local_c2
assert_no_sorry MAKH.BT.Radial.Kernel.local_c2
#print axioms MAKH.BT.Radial.Kernel.local_c2
#check MAKH.BT.Radial.Kernel.decreases
assert_no_sorry MAKH.BT.Radial.Kernel.decreases
#print axioms MAKH.BT.Radial.Kernel.decreases
#check MAKH.BT.Radial.Kernel.radial_product
assert_no_sorry MAKH.BT.Radial.Kernel.radial_product
#print axioms MAKH.BT.Radial.Kernel.radial_product

-- Further checks for the 62-page manuscript
#check MAKH.Numbered.dyadic_dini_iff
assert_no_sorry MAKH.Numbered.dyadic_dini_iff
#print axioms MAKH.Numbered.dyadic_dini_iff
#check MAKH.Numbered.dyadic_dini_bounds
assert_no_sorry MAKH.Numbered.dyadic_dini_bounds
#print axioms MAKH.Numbered.dyadic_dini_bounds
#check MAKH.Numbered.no_solution_without_normalization
assert_no_sorry MAKH.Numbered.no_solution_without_normalization
#print axioms MAKH.Numbered.no_solution_without_normalization
#check MAKH.CTW.normalize_equation_two
assert_no_sorry MAKH.CTW.normalize_equation_two
#print axioms MAKH.CTW.normalize_equation_two
#check MAKH.SpectralCutoff.exists_operator
assert_no_sorry MAKH.SpectralCutoff.exists_operator
#print axioms MAKH.SpectralCutoff.exists_operator
#check MAKH.SpectralCutoff.exists_cutoff
assert_no_sorry MAKH.SpectralCutoff.exists_cutoff
#print axioms MAKH.SpectralCutoff.exists_cutoff
#check MAKH.SpectralCutoff.elliptic
assert_no_sorry MAKH.SpectralCutoff.elliptic
#print axioms MAKH.SpectralCutoff.elliptic
#check MAKH.SpectralCutoff.first
assert_no_sorry MAKH.SpectralCutoff.first
#print axioms MAKH.SpectralCutoff.first
#check MAKH.SpectralCutoff.second_trace
assert_no_sorry MAKH.SpectralCutoff.second_trace
#print axioms MAKH.SpectralCutoff.second_trace
#check MAKH.TraceForward.gradient_of_prescribed_trace
assert_no_sorry MAKH.TraceForward.gradient_of_prescribed_trace
#print axioms MAKH.TraceForward.gradient_of_prescribed_trace
#check MAKH.TraceForward.local_forward
assert_no_sorry MAKH.TraceForward.local_forward
#print axioms MAKH.TraceForward.local_forward
#check MAKH.TraceForward.pullback_modulus
assert_no_sorry MAKH.TraceForward.pullback_modulus
#print axioms MAKH.TraceForward.pullback_modulus
#check MAKH.KahlerMass.normalized_volume_exists
assert_no_sorry MAKH.KahlerMass.normalized_volume_exists
#print axioms MAKH.KahlerMass.normalized_volume_exists
#check MAKH.PaperOne.corollary_7_3_geometric_mean
assert_no_sorry MAKH.PaperOne.corollary_7_3_geometric_mean
#print axioms MAKH.PaperOne.corollary_7_3_geometric_mean
