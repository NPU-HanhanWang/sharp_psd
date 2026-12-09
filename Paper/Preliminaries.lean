import Audit11.Geometry.RiemHess
import Audit11.Foundation.SphereDerivatives
import Audit11.Foundation.Attainment

/-! ## §2 Preliminaries

The paper measures curvature by the quadratic form `h_Q(Y)[V] = ⟨V,(Q-D)V⟩` of equation
`eq:hform`. Equation `eq:hess2` relates it to the full Riemannian Hessian. -/

namespace SDPFormal.Paper

open SDPFormal.Audit11

/-- Equation `eq:hess2`: the full Hessian quadratic form has twice this normalization. -/
alias paper_hess := SDPFormal.Audit11.hessForm_eq_halfRiemHess

/-- Section 2.2: first and second derivatives along the row great circles. -/
alias paper_sphere_derivatives := Paper11.sphere_objective_derivatives

/-- Section 1.1: the elliptope objective attains its supremum. -/
alias paper_sdp_attainment := Paper11.real_sdp_attained

/-! **Definition 2.1** (`def:critical`) corresponds to `Paper11.stationary` together with
`TauConcave` (`SDPFormal/Foundation/Basic.lean`), which is the form `h_Q(Y)[V] ≤ (τ/2)‖V‖²` of
`eq:tauconc`. The local-maximizer notions correspond to `Paper11.localMaximum`,
`Paper11.strictMaximum`, `Paper11.orbit`, and `SDPFormal.Elliptope`. -/

end SDPFormal.Paper
