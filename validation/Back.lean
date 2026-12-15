import MAKH
import DiniEndpoint
import Mathlib.Util.AssertNoSorry

/- Proof inventory for Sections 5–8 (Section 7.4 is covered separately).
   Each #check prints the actual quantified hypotheses. The explicit
   assert_no_sorry checks below inspect the dependencies of the principal
   results. This inventory does not infer equivalence to a TeX statement. -/

-- 5.1. Lift, mixed and vertical estimates
#check MAKH.AB.unitary_patch
#check MAKH.AB.intrinsic_basis
#check MAKH.AB.Lift.uniform_patch
#check MAKH.AB.Lift.vanish
#check MAKH.AB.Lift.gap_slope
#check MAKH.AB.Lift.row_cost
#check MAKH.AB.Lift.Patch.trace_bound
#check MAKH.AB.Lift.Patch.tilt_bound
#check MAKH.AB.Lift.Patch.horizontal
#check MAKH.AB.Lift.Patch.fiber
#check MAKH.AB.Lift.Patch.row_eq
#check MAKH.AB.Auxiliary.graph_bounds
#check MAKH.AB.Auxiliary.graph_remainder
#check MAKH.AB.DiagonalGauge.L_time
#check MAKH.AB.DiagonalGauge.lift_time
#check MAKH.AB.DiagonalGauge.lift_end
assert_no_sorry MAKH.AB.DiagonalGauge.lift_end
#check MAKH.AB.uniform_vertical
#check MAKH.AB.uniform_tilt
#check MAKH.AB.mixed_error
assert_no_sorry MAKH.AB.mixed_error
#check MAKH.AB.fixed_radial
#check MAKH.AB.vertical_comparison
assert_no_sorry MAKH.AB.vertical_comparison
#check MAKH.AB.Auxiliary.ComparisonPoint.entries

-- 5.2. Interior maximum
#check MAKH.AB.Auxiliary.comparison_point
assert_no_sorry MAKH.AB.Auxiliary.comparison_point
#check MAKH.AB.Auxiliary.phase_gap
#check MAKH.AB.Auxiliary.interpolate
#check MAKH.AB.interior_peak
#check MAKH.AB.Auxiliary.peak_for_triple
#check MAKH.AB.Auxiliary.cap_touch
#check MAKH.AB.Auxiliary.ComparisonPoint.stationary
#check MAKH.AB.one_sided

-- 5.3. Horizontal estimate
#check MAKH.AB.DiagonalGauge.L_graph
#check MAKH.AB.DiagonalGauge.lift_penalty
#check MAKH.AB.DiagonalGauge.penalty_scalar
#check MAKH.AB.Auxiliary.ComparisonPoint.horizontal_core
#check MAKH.AB.Auxiliary.horizontal_scalar
#check MAKH.AB.Auxiliary.ComparisonPoint.penalty_lift
#check MAKH.AB.Auxiliary.ComparisonPoint.contact_of_graph
assert_no_sorry MAKH.AB.Auxiliary.ComparisonPoint.contact_of_graph
#check MAKH.AB.frame_trace
#check MAKH.AB.horizontal_of_frame

-- 5.4. Mixed variation
#check MAKH.AB.plane_mixed
#check MAKH.AB.at_peak
assert_no_sorry MAKH.AB.at_peak
#check MAKH.AB.direction
#check MAKH.AB.pos_power_le
#check MAKH.AB.exp_le_gap
#check MAKH.AB.weight_sub_le
#check MAKH.AB.Contact.deficit
#check MAKH.AB.Contact.contract
#check MAKH.AB.Choices.contract
#check MAKH.AB.choose_parameters
#check MAKH.AB.Auxiliary.ComparisonPoint.contact
#check MAKH.AB.Auxiliary.JetBound.normalized
#check MAKH.AB.Auxiliary.JetBound.weight_bound

-- 5.5. Summation, first step and limit
#check MAKH.ABDyadic.mu_dini
#check MAKH.ABDyadic.logs_dini
#check MAKH.ABDyadic.family_sum_small
#check MAKH.AB.chain_bound
#check MAKH.AB.no_chain
#check MAKH.AB.first_from_geodesic
#check MAKH.AB.first_gradients
#check MAKH.AB.Auxiliary.first_drop
#check MAKH.AB.Auxiliary.endpoint
#check MAKH.AB.LastStep.finish
#check MAKH.AB.no_refinement
#check MAKH.AB.smooth_hessian_of_comparison
#check MAKH.AB.smooth_comparison
assert_no_sorry MAKH.AB.smooth_comparison
#check MAKH.TwoPoint.dini_c1
#check MAKH.Profile.uniform_smooth_estimate_exact

-- 6.1. Frozen operator
#check MAKH.Frozen.window_of_trace
#check MAKH.Frozen.window_of_sup_trace
#check MAKH.Frozen.extend_exact
#check MAKH.Frozen.extend_lipschitz
#check MAKH.Frozen.extend_elliptic
#check MAKH.Frozen.extend_concave
#check MAKH.Frozen.compact_frame_window
#check MAKH.Frozen.project_trace_bounds
#check MAKH.Frozen.op_exact
#check MAKH.Frozen.op_concave
#check MAKH.Frozen.op_elliptic
assert_no_sorry MAKH.Frozen.op_elliptic
#check MAKH.Frozen.op_variation
#check MAKH.Frozen.uniform_extension
#check MAKH.Frozen.project_lipschitz
#check MAKH.Frozen.affine_coefficient
#check MAKH.Frozen.frozen_defect
assert_no_sorry MAKH.Frozen.frozen_defect

-- 6.2. Quadratic approximation
#check MAKH.Frozen.initial_polynomial
#check MAKH.Frozen.initial_error
#check MAKH.Frozen.unit_problem
#check MAKH.Frozen.boundary_amplitude
#check MAKH.Frozen.compare_solution
#check MAKH.Frozen.frozen_pde
#check MAKH.Frozen.viscosity_ek_full
#check MAKH.Frozen.improve
#check MAKH.Frozen.choose_ratio
#check MAKH.Frozen.update_formula
#check MAKH.Frozen.updated_error
#check MAKH.Frozen.quadratic_step
assert_no_sorry MAKH.Frozen.quadratic_step

-- 6.3. Summation and absorption
#check MAKH.Frozen.errors_sum
#check MAKH.Frozen.polynomial_chain
#check MAKH.Frozen.point_jet
#check MAKH.Frozen.hessian_chain_bound
#check MAKH.Frozen.chain_absorb
assert_no_sorry MAKH.Frozen.chain_absorb
#check MAKH.Frozen.residuals_sum
#check MAKH.Frozen.chain_equicontinuous
#check MAKH.TraceForward.global_forward
assert_no_sorry MAKH.TraceForward.global_forward
#check MAKH.TraceForward.pullback_modulus
#check MAKH.TwoPoint.lemma_4_1_converse
#check MAKH.TwoPoint.hessianSup_le_iff_unit
#check MAKH.PaperOne.theorem_1_3_prescribed_trace
#check MAKH.PaperOne.trace_iff_mixed_power

-- 6.4. Flat torus and trace constraint
#check MAKH.Flat.torus_compact_connected
#check MAKH.Flat.hess_plane
#check MAKH.Flat.ddc_single
#check MAKH.Flat.covariant_hessian
#check MAKH.Flat.gradSize_bound
#check MAKH.Flat.hess_tendsto
#check MAKH.Flat.trace_rank
#check MAKH.Flat.rank_bounds
#check MAKH.Flat.density_at
#check MAKH.Flat.torus_controlled_operator
#check MAKH.Flat.prescribed_trace_operator_iff
assert_no_sorry MAKH.Flat.prescribed_trace_operator_iff
#check MAKH.Flat.trace_endpoint
assert_no_sorry MAKH.Flat.trace_endpoint

-- 7.1. Classical uniqueness
#check MAKH.CTW.frame_line
#check MAKH.CTW.logVariation_iff_trace
#check MAKH.CTW.realWedge_line
#check MAKH.Strong.density_subsolution
#check MAKH.Strong.normalized_unique_of_forms
#check MAKH.Strong.maximum_manifold
#check MAKH.AH.solution_unique
assert_no_sorry MAKH.AH.solution_unique

-- 7.2. Smooth approximation, passage to the limit, sharp exponent
#check MAKH.CTW.smooth_exists
assert_no_sorry MAKH.CTW.smooth_exists
#check MAKH.Mollify.riemannian_smooth_approximation
#check MAKH.Mollify.riemannian_holder_approximation
#check MAKH.Mollify.scaled_dini
#check MAKH.Mollify.scaled_modulus
#check MAKH.AH.solution_ascoli_modulus
#check MAKH.AH.solution_limit
#check MAKH.AH.ordinary_completion
#check MAKH.Frozen.ordinary_of_smooth_trace
#check MAKH.Frozen.ordinary_bound
#check MAKH.PaperOne.ordinary_pullback_modulus
#check MAKH.AB.theorem_A_of_comparison
#check MAKH.AB.theorem_A
assert_no_sorry MAKH.AB.theorem_A
#check MAKH.Chu.normalization
#check MAKH.Sharp.exact_intrinsic_atlas
#check MAKH.Frozen.holder_of_smooth_trace
#check MAKH.AH.solution_ascoli_holder
#check MAKH.PaperOne.theorem_1_1
assert_no_sorry MAKH.PaperOne.theorem_1_1

-- 7.3. Viscosity identification
#check MAKH.AH.testMatrix_mono_at_max
#check MAKH.AH.solution_viscosity
#check MAKH.AH.viscosity_iff_solution_of_exists
#check MAKH.AH.upper_test_posDef
#check MAKH.AH.lower_test_det_iff
#check MAKH.AH.viscosity_iff_matrix
#check MAKH.Strong.visc_density_subsolution
#check MAKH.Strong.visc_barrier_exclusion
#check MAKH.Strong.visc_maximum_at_center
#check MAKH.Strong.visc_strong_maximum
#check MAKH.Strong.visc_normalized_unique
#check MAKH.AH.viscosity_unique
assert_no_sorry MAKH.AH.viscosity_unique

-- 8.1. Deformation at the centre
#check MAKH.ABSharp.center_identity
#check MAKH.ABSharp.model_center
#check MAKH.ABSharp.det_stretched
#check MAKH.ABSharp.det_rescaling
#check MAKH.ABSharp.rescaling_cancel
#check MAKH.ABSharp.chartDiagonal_exists
#check MAKH.ABSharp.center_matrix
#check MAKH.ABSharp.mass_tends
#check MAKH.ABSharp.stretch_tends

-- 8.2. Cutoffs and positivity
#check MAKH.ABSharp.quadratic_jets
#check MAKH.ABSharp.response_frozen
#check MAKH.ABSharp.response_cut_inner
#check MAKH.ABSharp.scaled_jets
#check MAKH.ABSharp.uniform_fields
#check MAKH.ABSharp.normalized_positive
assert_no_sorry MAKH.ABSharp.normalized_positive
#check MAKH.ABSharp.normalized_data

-- 8.3. Uniform modulus
#check MAKH.ABSharp.log_increment_split
#check MAKH.ABSharp.DerivativeBounds.error_diff
#check MAKH.ABSharp.ScaledFields.logs
assert_no_sorry MAKH.ABSharp.ScaledFields.logs
#check MAKH.ABSharp.choose_scales
#check MAKH.ABSharp.UnitFields.extend
#check MAKH.ABSharp.total_weight
#check MAKH.ABSharp.weight_summable
#check MAKH.ABSharp.disjoint_series
#check MAKH.ABSharp.LogIncrements.oscillation
#check MAKH.ABSharp.LogIncrements.bound
#check MAKH.ABSharp.LogIncrements.convergence

-- 8.4. Limits, blow-up and necessity
#check MAKH.ABSharp.Plane.correction_lip
#check MAKH.ABSharp.Plane.uniform_C1
#check MAKH.ABSharp.uniform_of_summable_increments
#check MAKH.ABSharp.stabilized
#check MAKH.ABSharp.second_limit_formula
#check MAKH.ABSharp.divergent_second
#check MAKH.ABSharp.no_classical_of_cutoffs
#check MAKH.ABSharp.no_classical_of_sequence
#check MAKH.ABSharp.trace_hessian_diverge
#check MAKH.ABSharp.ChartErrors.cutoffs
#check MAKH.AB.build_cutoffs
assert_no_sorry MAKH.AB.build_cutoffs
#check MAKH.AB.theorem_B_nonDini
#check MAKH.AB.theorem_B_necessity
#check MAKH.AB.theorem_B
assert_no_sorry MAKH.AB.theorem_B
#check MAKH.ABEffective.eff_scale_min
#check MAKH.ABEffective.riemannian_reduction
assert_no_sorry MAKH.ABEffective.riemannian_reduction
