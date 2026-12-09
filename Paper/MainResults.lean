import Audit11.Foundation.RangeCertificates
import Audit11.HighRank.DiagonalRankSharpness
import Audit11.Geometry.RangeSharpness

/-! The two main theorems, their sharpness statements, and their SDP certificates. -/

namespace SDPFormal.Paper

/-- Theorem 1.1(1): exactness at the minimum PSD representative rank. -/
alias paper_diagonal_rank_threshold := Paper11.psdDiagonalRank_exactness

/-- Theorem 1.1(2): the unperturbed projector examples have minimum PSD rank k+1. -/
alias paper_diagonal_rank_sharpness := Paper11.psdDiagonalRank_sharpness

alias paper_diagonal_rank_minimum := Paper11.psdDiagonalRank_attained
alias paper_diagonal_rank_invariance := Paper11.psdDiagonalRank_add_diagonal
alias paper_diagonal_rank_bounds := Paper11.psdDiagonalRank_bounds_of_gap

/-- Theorem 1.2: the SDP range bound for symmetric costs. -/
alias paper_sdp_range_curvature := Paper11.sdp_range_curvature

alias paper_full_hessian_bound := Paper11.tauConcave_iff_full_hessian_bound
alias paper_lower_sdp_attainment := Paper11.valLowerSDP_attained
alias paper_upper_sdp_duality := Paper11.valSDP_isLeast_diagonal_dual
alias paper_lower_sdp_duality := Paper11.valLowerSDP_isGreatest_diagonal_dual
alias paper_lower_lagrangian := Paper11.lowerLagrangian_eq
alias paper_dual_function_feasible := Paper11.lowerLagrangian_min
alias paper_dual_function_infeasible := Paper11.lowerLagrangian_unbounded
alias paper_elliptope_strict_feasibility := Paper11.elliptope_strict_feasibility
alias paper_upper_sdp_shift := SDPFormal.sdp_sub_diagonal
alias paper_lower_sdp_shift := Paper11.valLowerSDP_sub_diagonal
alias paper_factor_value_shift := SDPFormal.fval_sub_diagonal
alias paper_gradient_shift := Paper11.gradQ_sub_diagonal
alias paper_hessian_shift := Paper11.halfRiemHess_sub_diagonal

/-- Corollaries 4.4 and 4.5: multiplicative PSD bound and the range certificates. -/
alias paper_psd_range_bound := Paper11.psd_range_multiplicative
alias paper_range_certificate := Paper11.sdp_range_certificate
alias paper_range_certificate_shift := Paper11.range_certificate_sub_diagonal
alias paper_range_certificate_binary := Paper11.binary_range_certificate
alias paper_feasible_lower_certificate := Paper11.feasible_lower_certificate

/-- Corollary 5.7: paired witnesses and separate sharpness. -/
alias paper_range_equality := Paper11.sdp_range_equality
alias paper_range_coefficients := Paper11.sdp_range_coefficients_sharp
alias paper_paired_signs := Paper11.pairedSigns_isSign
alias paper_paired_signs_centered := Paper11.sum_pairedSigns
alias paper_paired_signs_orthogonal := Paper11.pairedSigns_orthogonal
alias paper_paired_signs_kernel := Paper11.Qa_pairedSigns_mulVec
alias paper_paired_lower_value := Paper11.paired_frame_lower_value

end SDPFormal.Paper
