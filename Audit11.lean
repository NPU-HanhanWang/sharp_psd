-- Foundation: shared layer, paper statements, certificates and examples
import Audit11.Foundation.Core
import Audit11.Foundation.Statements
import Audit11.Foundation.Rank
import Audit11.Foundation.SingleRow
import Audit11.Foundation.SphereDerivatives
import Audit11.Foundation.DiagonalShift
import Audit11.Foundation.DiagonalRank
import Audit11.Foundation.PairedMatching
import Audit11.Foundation.PositiveScaling
import Audit11.Foundation.RangeCertificates
import Audit11.Foundation.Oracle
import Audit11.Foundation.PaperExamples
import Audit11.Foundation.CertificateOrdering
import Audit11.Foundation.ComplexCertificates
import Audit11.Foundation.DualResidualExample

-- Rounding: circle, Dirichlet and triangle examples
import Audit11.Rounding.Circle
import Audit11.Rounding.Scan
import Audit11.Rounding.Dirichlet
import Audit11.Rounding.Triangle
import Audit11.Rounding.ComplexPhase
import Audit11.Rounding.TrianglePhase

-- Range: range and fourth-moment examples
import Audit11.Range.MinimalRange
import Audit11.Range.Range
import Audit11.Range.FourthMomentCounterexample

-- Cube: cube and Walsh examples
import Audit11.Cube.Walsh
import Audit11.Cube.CubeObjective
import Audit11.Cube.CubeCritical
import Audit11.Cube.CubeGeometry
import Audit11.Cube.WeightedCube
import Audit11.Cube.CubeSectors
import Audit11.Cube.CubeInvariance

-- Geometry: frames, orbit spaces and spectral dimension counts
import Audit11.Geometry.FrameValue
import Audit11.Geometry.FrameHessian
import Audit11.Geometry.Sharp
import Audit11.Geometry.FrameRepeat
import Audit11.Geometry.SkewDim
import Audit11.Geometry.SymDim
import Audit11.Geometry.RiemHess
import Audit11.Geometry.TangDim
import Audit11.Geometry.OrbitDim
import Audit11.Geometry.OrbitSpanDim
import Audit11.Geometry.ZDim
import Audit11.Geometry.ZQuot
import Audit11.Geometry.StrictOrbitMaximum
import Audit11.Geometry.RangeSharpness

-- HighRank: higher-rank perturbations and sharpness
import Audit11.HighRank.OrthoVec
import Audit11.HighRank.Qeps
import Audit11.HighRank.Bessel
import Audit11.HighRank.QepsRank
import Audit11.HighRank.BesselCentered
import Audit11.HighRank.QepsCert
import Audit11.HighRank.QepsSDP
import Audit11.HighRank.SharpRanks
import Audit11.HighRank.HighRank
import Audit11.HighRank.DiagonalRankSharpness

/-!
# Audit11

Aggregate module for additional results and structural axiom checks. Imports
are grouped by the topic directories under [`Audit11/`](Audit11/README.md);
declaration namespaces are unchanged. The manuscript entry point is `Paper`.
-/

#print axioms SDPFormal.Audit11.frameRepeat_frame
#print axioms SDPFormal.Audit11.frameRepeat_third
#print axioms SDPFormal.Audit11.frameRepeat_fourth
#print axioms SDPFormal.Audit11.exists_ortho_complement
#print axioms SDPFormal.Audit11.rankOneSum_quad_eq
#print axioms SDPFormal.Audit11.Qeps_quad_nonneg
#print axioms SDPFormal.Audit11.Qeps_mul
#print axioms SDPFormal.Audit11.dval_Qeps
#print axioms SDPFormal.Audit11.Fval_Qeps
#print axioms SDPFormal.Audit11.bessel
#print axioms SDPFormal.Audit11.Qeps_eq_fac_mul_transpose
#print axioms SDPFormal.Audit11.fac_transpose_mul_fac_Qeps
#print axioms SDPFormal.Audit11.Qeps_rank
#print axioms SDPFormal.Audit11.sum_sq_centered
#print axioms SDPFormal.Audit11.dot_centered
#print axioms SDPFormal.Audit11.bessel_centered
#print axioms SDPFormal.Audit11.gram_quad
#print axioms SDPFormal.Audit11.Qa_quad
#print axioms SDPFormal.Audit11.dualCert_quad
#print axioms SDPFormal.Audit11.Qeps_quad
#print axioms SDPFormal.Audit11.Qeps_cert
#print axioms SDPFormal.Audit11.dot_mulVec_eq_sum
#print axioms SDPFormal.Audit11.dualCertEps_quad
#print axioms SDPFormal.Audit11.dualCertEps_psd
#print axioms SDPFormal.Audit11.Qeps_sdp_le
#print axioms SDPFormal.Audit11.frobSq_Qeps_allOnes
#print axioms SDPFormal.Audit11.Qeps_sdp
#print axioms SDPFormal.Audit11.centering_quad
#print axioms SDPFormal.Audit11.rankOneSum_psd
#print axioms SDPFormal.Audit11.centering_sub_rankOneSum_psd
#print axioms SDPFormal.Audit11.Qeps_unique
#print axioms SDPFormal.Audit11.allOnes_rank
#print axioms SDPFormal.Audit11.Qeps_posSemidef
#print axioms SDPFormal.Audit11.Qa_normal_neg
#print axioms SDPFormal.Audit11.rankOneSum_mul_y
#print axioms SDPFormal.Audit11.sharpRanks_proof
#print axioms SDPFormal.Audit11.skewEquiv
#print axioms SDPFormal.Audit11.card_strictUpper
#print axioms SDPFormal.Audit11.finrank_skew
#print axioms SDPFormal.Audit11.card_upperDiag
#print axioms SDPFormal.Audit11.finrank_sym
#print axioms SDPFormal.Audit11.finrank_traceless
#print axioms SDPFormal.Audit11.sum_mul_tangentProj
#print axioms SDPFormal.Audit11.hessForm_eq_halfRiemHess
#print axioms SDPFormal.Audit11.tangentProj_idem
#print axioms SDPFormal.Audit11.halfRiemHess_tangent
#print axioms SDPFormal.Audit11.finrank_tangent
#print axioms SDPFormal.Audit11.range_tangentMap
#print axioms SDPFormal.Audit11.finrank_orbitSub
#print axioms SDPFormal.Audit11.finrank_tracelessFieldSub
#print axioms SDPFormal.Audit11.eq_zero_of_ipField_self
#print axioms SDPFormal.Audit11.disjoint_of_ipField_ortho
#print axioms SDPFormal.Audit11.ipField_ortho_cSub_orbitSub
#print axioms SDPFormal.Audit11.ipField_ortho_cSub_traceless
#print axioms SDPFormal.Audit11.ipField_ortho_orbitSub_traceless
#print axioms SDPFormal.Audit11.ipField_add_left
#print axioms SDPFormal.Audit11.ipField_ortho_sup_traceless
#print axioms SDPFormal.Audit11.finrank_sup_of_disjoint
#print axioms SDPFormal.Audit11.finrank_orbitSpan
#print axioms SDPFormal.Audit11.sum_y_Proj
#print axioms SDPFormal.Audit11.cField_tangent
#print axioms SDPFormal.Audit11.rField_tangent
#print axioms SDPFormal.Audit11.aField_tangent
#print axioms SDPFormal.Audit11.orbitSpan_le_tangent
#print axioms SDPFormal.Audit11.orbitSpanIn_map
#print axioms SDPFormal.Audit11.finrank_orbitSpanIn
#print axioms SDPFormal.Audit11.finrank_quot_orbitSpan
