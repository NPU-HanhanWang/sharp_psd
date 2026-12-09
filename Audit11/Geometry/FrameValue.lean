import Audit11.Foundation.Core
import SDPFormal.Curvature.SdpValue

/-!
Module `Audit11.Geometry.FrameValue`: Values of the moment frame.

See `Audit11/Geometry/README.md` for the group layout.
-/

open Finset
namespace SDPFormal.Audit11
variable {n k : ℕ}

/-- The binary optimum uses sign vectors of length n. -/
theorem binary_frame (y : Fin n → Fin k → ℝ) (hf : Frame y) (a : ℝ) (ha : 1≤a)
    (hk : 0<k) (hn : 0<n) : binary (Qa y a) = a*n := by
  have val := SDPFormal.sdp_Qa y hf a ha hk hn
  apply le_antisymm
  · exact (binary_le_sdp _).trans val.le
  · let q := Qa y a
    let B := {r : ℝ | ∃ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) ∧
      r = ∑ i, ∑ j, x i*q i j*x j}
    have bd : BddAbove B := by
      refine ⟨a*n,?_⟩
      rintro r ⟨x,hx,rfl⟩
      have h := sdp_le y hf a ha hk hn (outer x) (outer_elliptope x hx)
      simpa [frobSq,outer,q,mul_comm,mul_left_comm,mul_assoc] using h
    apply le_csSup bd
    refine ⟨fun _ => 1,fun _ => Or.inl rfl,?_⟩
    have h := frobSq_Qa_allOnes y hf a hn
    simpa [q,frobSq,allOnes] using h.symm

#print axioms binary_frame
end SDPFormal.Audit11
