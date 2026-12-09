import Audit11.HighRank.SharpRanks
import Audit11.HighRank.HighRank

/-! ## §6 Arbitrary higher cost rank -/

namespace SDPFormal.Paper

open SDPFormal.Audit11

/-- Related to §6.1. The full-Hessian maximum on a nonempty unit transverse slice. -/
alias paper_perturbation_margin := SDPFormal.Audit11.exists_exact_transverse_margin

/-- Section 6.1: the upper matrix bound `I - B ⪰ 0` gives the step condition `2 * ε < μ`. -/
alias paper_perturbation := SDPFormal.Audit11.perturbation_preserves_geometry_of_contraction

/-- Section 6.1: the step condition `2 * ε < μ` preserves strict local maximality. -/
alias paper_perturbation_strict := SDPFormal.Audit11.strictMaximum_of_contractive_perturbation

/-- Theorem 6.1 (`thm:highrank`): the five existence conclusions at each admissible `a`. -/
alias paper_high_rank := SDPFormal.Audit11.highrank_full

/-- Theorem 6.2 (`thm:infimum`): the exact infimum over all admissible instances. -/
alias paper_infimum := SDPFormal.Audit11.strictMaximum_ratio_infimum

alias paper_high_rank_fixed_family := SDPFormal.Audit11.highrank_family
alias paper_fixed_dimension_approximation := SDPFormal.Audit11.fixed_frame_ratio_approximation
alias paper_all_ones_rank := SDPFormal.Audit11.allOnes_rank

end SDPFormal.Paper
