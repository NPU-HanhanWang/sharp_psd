import Audit11.Foundation.Rank

/-! ## §3 Low-rank PSD exactness -/

namespace SDPFormal.Paper

open SDPFormal.Audit11

alias paper_nonpositive_multiplier := SDPFormal.Audit11.inactive
alias paper_positive_multiplier := SDPFormal.rank_eq_branch
alias paper_null_direction := SDPFormal.psd_of_null_vector
alias paper_dual_slack := SDPFormal.Audit11.rank_slack

/-- Paper **Theorem 3.5** (`thm:rank`): for PSD `Q` with `rank Q ≤ k`, every second-order
critical point is a global optimizer, `F_Q(Y) = SDP(Q)`. -/
alias paper_cost_rank_threshold := SDPFormal.Audit11.cost_rank_globality
alias paper_rank_escape := SDPFormal.Audit11.rank_escape

end SDPFormal.Paper
