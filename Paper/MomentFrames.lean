import Audit11.Geometry.ZQuot
import Audit11.Geometry.FrameRepeat
import Audit11.Geometry.StrictOrbitMaximum
import Audit11.Geometry.SpectrumDimensions

/-! ## §5 Finite moment construction and sharpness -/

namespace SDPFormal.Paper

open SDPFormal.Audit11

/-- Paper **Lemma 5.1** (`lem:frame`): existence of a finite equal-weight list
with `n = k(k+2)2^k` satisfying the first four moment conditions. -/
alias paper_moment_frame := SDPFormal.exists_moment_frames

alias paper_repeat_frame := SDPFormal.Audit11.frameRepeat_frame
alias paper_repeat_third := SDPFormal.Audit11.frameRepeat_third
alias paper_repeat_fourth := SDPFormal.Audit11.frameRepeat_fourth

/-- Paper **Lemma 5.2** (`lem:values`): `Q_a ⪰ 0` of rank `k+1`. -/
alias paper_Qa_psd := SDPFormal.Qa_psd
alias paper_Qa_rank := SDPFormal.Qa_rank

/-- Paper **Lemma 5.2** (`lem:values`): `Y` is stationary with `Q_a Y = Y`. -/
alias paper_Qa_stationary := SDPFormal.Qa_mul
alias paper_Qa_multiplier := SDPFormal.dval_Qa

/-- Paper **Lemma 5.2** (`lem:values`): `F_{Q_a}(Y) = n`. -/
alias paper_Qa_value := SDPFormal.Fval_Qa

/-- Lemma 5.2 (`lem:values`): both optima equal `a n`. -/
theorem paper_Qa_sdp {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y) (a : ℝ)
    (ha : 1 ≤ a) (hk : 0 < k) (hn : 0 < n) :
    Paper11.valSDP (Qa y a) = a * n ∧ Paper11.valCut (Qa y a) = a * n :=
  ⟨sdp_Qa y hfr a ha hk hn, binary_frame y hfr a ha hk hn⟩

/-- Paper **Lemma 5.2** (`lem:values`): `eeᵀ` is the unique optimizer. -/
alias paper_Qa_unique := SDPFormal.sdp_unique

/-- Paper **Lemma 5.3** (`lem:frameid`): the frame identity for the Hessian of
`Q_a` on the tangent space. -/
alias paper_frame_identity := SDPFormal.Audit11.frame_hessian

/-- Proposition 5.4 (`prop:spec`): pairwise orthogonality and the block identities. -/
alias paper_spectrum := SDPFormal.Prop44_complete_spectrum

/-- The spectrum with multiplicities, expressed in the full Hessian normalization. -/
alias paper_hessian_blocks := SDPFormal.momentFrameHessian_apply
alias paper_hessian_charpoly := SDPFormal.momentFrameHessian_charpoly

alias paper_dim_C := SDPFormal.Audit11.finrank_cSub
alias paper_dim_R := SDPFormal.Audit11.finrank_orbitSub
alias paper_dim_A := SDPFormal.Audit11.finrank_tracelessFieldSub

/-- Proposition 5.4: the tangent moment kernel is the orthogonal complement. -/
alias paper_Z_orthogonal := SDPFormal.tangentMoments_zero_iff
alias paper_dim_Z := SDPFormal.finrank_Z

/-- Proposition 5.4 (`prop:spec`): the same count as a quotient dimension. -/
alias paper_dim_Z_quotient := SDPFormal.Audit11.finrank_quot_orbitSpan

/-- Theorem 5.5 (`thm:strict`): strictness, the ratios, and exact curvature. -/
alias paper_strict_maxima := Paper11.moment_frame_sharpness
alias paper_frame_nonglobal := SDPFormal.Qa_nonglobal
alias paper_curvature_equality := SDPFormal.Theorem45_lambda_max

/-- Corollary 5.6 (`cor:sharp`): the uniform coefficient limits and equality witnesses. -/
alias paper_coefficient_sharpness := SDPFormal.Audit11.optimal_coefficients
alias paper_sharp_witness := SDPFormal.Audit11.sharp_witness

end SDPFormal.Paper
