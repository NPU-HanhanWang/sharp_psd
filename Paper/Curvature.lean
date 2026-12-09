import Audit11.Foundation.DiagonalShift
import Audit11.Foundation.Statements

/-! ## §4 PSD curvature bound and certificates -/

namespace SDPFormal.Paper

open SDPFormal.Audit11

/-- Paper **Lemma 4.1** (`lem:center`), first half: the centered projector is
positive semidefinite under the Schur product, `S ∘ S − (1/k) eeᵀ ⪰ 0`. -/
alias paper_center_projector_psd := SDPFormal.centered_projector_psd

/-- Paper **Lemma 4.1** (`lem:center`), second half: the Schur consequence
`⟨Q, X ∘ S ∘ S⟩ ≥ (1/k)⟨Q, X⟩`. -/
alias paper_center_schur := SDPFormal.schur_form

/-- Paper **Theorem 4.2** (`thm:curv`): for PSD `Q`, if `Y` is `τ`-concave then
`F_Q(Y) ≥ (k−1)/k · SDP(Q) − nτ/2`. No stationarity is used. -/
alias paper_curvature_guarantee := SDPFormal.Audit11.curvature_bound

/-- Corollary 4.3 (`cor:cert`): the binary and SDP value bounds for PSD costs. -/
theorem paper_certificate {n k : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hq : Q.PosSemidef)
    {y : Fin n → Fin k → ℝ} (hy : UnitRows y) {τ : ℝ} (ht : 0 ≤ τ)
    (hk : 2 ≤ k) (hc : TauConcave Q y τ) :
    Paper11.valCut Q ≤ Paper11.valSDP Q ∧
    Paper11.valSDP Q ≤ k / ((k : ℝ) - 1) * (Fval Q y + n * τ / 2) :=
  ⟨binary_le_sdp Q, SDPFormal.Audit11.curvature_certificate hq hy ht hk hc⟩

/-- Corollary 4.3: a certified additive error may be added to the estimate. -/
alias paper_noisy_certificate := SDPFormal.corollary23_noisy

/-- Equation `eq:shift`: the value bound after a feasible diagonal shift. -/
alias paper_diagonal_shift := SDPFormal.diagonal_shift_curvature_bound

end SDPFormal.Paper
