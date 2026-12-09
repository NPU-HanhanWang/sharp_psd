import Audit11.Foundation.PairedMatching
import Audit11.Foundation.PositiveScaling
import Audit11.HighRank.SharpRanks

/-! Section 7: Gram separation, the matching example, and positive scaling. -/

open Finset

namespace SDPFormal.Paper

theorem paper_gram_distance {n k : ℕ} (y : Paper11.Mat n k) (hf : Frame y) (hk : 0 < k) :
    Real.sqrt (∑ i, ∑ j, (gram y i j - allOnes n i j) ^ 2) =
      n * Real.sqrt (1 + 1 / (k : ℝ)) := by
  have hfrob : (∑ i, ∑ j, (gram y i j - allOnes n i j) ^ 2) =
      (n : ℝ) ^ 2 * (1 + 1 / (k : ℝ)) := by
    simp only [allOnes, sub_sq, mul_one, one_pow, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, sum_gram_sq y hf hk, sum_gram_eq_zero y hf,
      mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hfrob, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

alias paper_matching_cost_rank := Paper11.matchingCost_psdDiagonalRank
alias paper_matching_cost_exactness := Paper11.matchingCost_exactness
alias paper_diagonal_rank_scaling := Paper11.psdDiagonalRank_smul
alias paper_gap_positive_curvature := Paper11.psdDiagonalRank_gap_positive_curvature
alias paper_scaling_curvature := Paper11.scale_gap_and_curvature

end SDPFormal.Paper
