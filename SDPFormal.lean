-- Foundation: geometry of the elliptope, tangent fields and geodesics
import SDPFormal.Foundation.Basic
import SDPFormal.Foundation.Identities
import SDPFormal.Foundation.SphereProjector
import SDPFormal.Foundation.TangentField
import SDPFormal.Foundation.Geodesic
import SDPFormal.Foundation.Bridge

-- Curvature: the curvature bound and computable certificates
import SDPFormal.Curvature.CenteredProjector
import SDPFormal.Curvature.HessianSum
import SDPFormal.Curvature.SchurBound
import SDPFormal.Curvature.Theorem22
import SDPFormal.Curvature.BoundCertificate
import SDPFormal.Curvature.SdpValue

-- Rank: the exact cost-rank threshold
import SDPFormal.Rank.RankThreshold
import SDPFormal.Rank.RankEqBranch

-- Frames: finite moment frames and projector costs
import SDPFormal.Frames.FourTwo
import SDPFormal.Frames.Moment4
import SDPFormal.Frames.FourThree
import SDPFormal.Frames.QaPsd
import SDPFormal.Frames.QaRank
import SDPFormal.Frames.FourThreeValue
import SDPFormal.Frames.FourThreeSDP
import SDPFormal.Frames.FourThreeUnique

-- Spectrum: curvature blocks, the spectrum and sharpness
import SDPFormal.Spectrum.PropFourFour
import SDPFormal.Spectrum.PropFourFourGeom
import SDPFormal.Spectrum.Orthogonality
import SDPFormal.Spectrum.PropFourFourComplete
import SDPFormal.Spectrum.QLandscape
import SDPFormal.Spectrum.PropFourFourZ
import SDPFormal.Spectrum.Theorem45Core
import SDPFormal.Spectrum.Theorem45
import SDPFormal.Spectrum.LandscapeNeg
import SDPFormal.Spectrum.MomentMap
import SDPFormal.Spectrum.Theorem45Final
import SDPFormal.Spectrum.Theorem45Complete
import SDPFormal.Spectrum.DimCount

-- Rounding: rounding, Fourier analysis and autocorrelation
import SDPFormal.Rounding.Rounding
import SDPFormal.Rounding.TriangleFourier
import SDPFormal.Rounding.Autocorr
import SDPFormal.Rounding.RoundMain

/-!
# SDPFormal

Aggregate module for the core formalization. Imports are grouped by the topic
directories under [`SDPFormal/`](SDPFormal/README.md); declaration namespaces
are unchanged (`SDPFormal`).
-/
