import Paper

/-!
# Axiom audit for the paper

`lake build PaperAudit` prints the transitive axiom dependencies of the 86
paper declarations. `lake env lean FullKernelAudit.lean` checks the allowed
axiom set throughout the project.
-/

-- §2 Preliminaries
#print axioms SDPFormal.Paper.paper_hess
#print axioms SDPFormal.Paper.paper_sphere_derivatives
#print axioms SDPFormal.Paper.paper_sdp_attainment

-- §4 PSD curvature bound and certificates
#print axioms SDPFormal.Paper.paper_center_projector_psd
#print axioms SDPFormal.Paper.paper_center_schur
#print axioms SDPFormal.Paper.paper_curvature_guarantee
#print axioms SDPFormal.Paper.paper_certificate
#print axioms SDPFormal.Paper.paper_noisy_certificate
#print axioms SDPFormal.Paper.paper_diagonal_shift

-- §3 Low-rank PSD exactness
#print axioms SDPFormal.Paper.paper_nonpositive_multiplier
#print axioms SDPFormal.Paper.paper_positive_multiplier
#print axioms SDPFormal.Paper.paper_null_direction
#print axioms SDPFormal.Paper.paper_dual_slack
#print axioms SDPFormal.Paper.paper_cost_rank_threshold
#print axioms SDPFormal.Paper.paper_rank_escape

-- §5 Finite moment construction and sharpness
#print axioms SDPFormal.Paper.paper_moment_frame
#print axioms SDPFormal.Paper.paper_repeat_frame
#print axioms SDPFormal.Paper.paper_repeat_third
#print axioms SDPFormal.Paper.paper_repeat_fourth
#print axioms SDPFormal.Paper.paper_Qa_psd
#print axioms SDPFormal.Paper.paper_Qa_rank
#print axioms SDPFormal.Paper.paper_Qa_stationary
#print axioms SDPFormal.Paper.paper_Qa_multiplier
#print axioms SDPFormal.Paper.paper_Qa_value
#print axioms SDPFormal.Paper.paper_Qa_sdp
#print axioms SDPFormal.Paper.paper_Qa_unique
#print axioms SDPFormal.Paper.paper_frame_identity
#print axioms SDPFormal.Paper.paper_spectrum
#print axioms SDPFormal.Paper.paper_hessian_blocks
#print axioms SDPFormal.Paper.paper_hessian_charpoly
#print axioms SDPFormal.Paper.paper_dim_C
#print axioms SDPFormal.Paper.paper_dim_R
#print axioms SDPFormal.Paper.paper_dim_A
#print axioms SDPFormal.Paper.paper_Z_orthogonal
#print axioms SDPFormal.Paper.paper_dim_Z
#print axioms SDPFormal.Paper.paper_dim_Z_quotient
#print axioms SDPFormal.Paper.paper_strict_maxima
#print axioms SDPFormal.Paper.paper_frame_nonglobal
#print axioms SDPFormal.Paper.paper_curvature_equality
#print axioms SDPFormal.Paper.paper_coefficient_sharpness
#print axioms SDPFormal.Paper.paper_sharp_witness

-- §6 Arbitrary higher cost rank
#print axioms SDPFormal.Paper.paper_perturbation_margin
#print axioms SDPFormal.Paper.paper_perturbation
#print axioms SDPFormal.Paper.paper_perturbation_strict
#print axioms SDPFormal.Paper.paper_high_rank
#print axioms SDPFormal.Paper.paper_infimum

-- Fixed frame and orbit construction
#print axioms SDPFormal.Paper.paper_high_rank_fixed_family
#print axioms SDPFormal.Paper.paper_fixed_dimension_approximation
#print axioms SDPFormal.Paper.paper_all_ones_rank

-- Main theorems, duality, shift invariance and sharpness
#print axioms SDPFormal.Paper.paper_diagonal_rank_threshold
#print axioms SDPFormal.Paper.paper_diagonal_rank_sharpness
#print axioms SDPFormal.Paper.paper_diagonal_rank_minimum
#print axioms SDPFormal.Paper.paper_diagonal_rank_invariance
#print axioms SDPFormal.Paper.paper_diagonal_rank_bounds
#print axioms SDPFormal.Paper.paper_sdp_range_curvature
#print axioms SDPFormal.Paper.paper_full_hessian_bound
#print axioms SDPFormal.Paper.paper_lower_sdp_attainment
#print axioms SDPFormal.Paper.paper_upper_sdp_duality
#print axioms SDPFormal.Paper.paper_lower_sdp_duality
#print axioms SDPFormal.Paper.paper_lower_lagrangian
#print axioms SDPFormal.Paper.paper_dual_function_feasible
#print axioms SDPFormal.Paper.paper_dual_function_infeasible
#print axioms SDPFormal.Paper.paper_elliptope_strict_feasibility
#print axioms SDPFormal.Paper.paper_upper_sdp_shift
#print axioms SDPFormal.Paper.paper_lower_sdp_shift
#print axioms SDPFormal.Paper.paper_factor_value_shift
#print axioms SDPFormal.Paper.paper_gradient_shift
#print axioms SDPFormal.Paper.paper_hessian_shift
#print axioms SDPFormal.Paper.paper_psd_range_bound
#print axioms SDPFormal.Paper.paper_range_certificate
#print axioms SDPFormal.Paper.paper_range_certificate_shift
#print axioms SDPFormal.Paper.paper_range_certificate_binary
#print axioms SDPFormal.Paper.paper_feasible_lower_certificate
#print axioms SDPFormal.Paper.paper_range_equality
#print axioms SDPFormal.Paper.paper_range_coefficients
#print axioms SDPFormal.Paper.paper_paired_signs
#print axioms SDPFormal.Paper.paper_paired_signs_centered
#print axioms SDPFormal.Paper.paper_paired_signs_orthogonal
#print axioms SDPFormal.Paper.paper_paired_signs_kernel
#print axioms SDPFormal.Paper.paper_paired_lower_value

-- §7 Discussion examples
#print axioms SDPFormal.Paper.paper_gram_distance
#print axioms SDPFormal.Paper.paper_matching_cost_rank
#print axioms SDPFormal.Paper.paper_matching_cost_exactness
#print axioms SDPFormal.Paper.paper_diagonal_rank_scaling
#print axioms SDPFormal.Paper.paper_gap_positive_curvature
#print axioms SDPFormal.Paper.paper_scaling_curvature
