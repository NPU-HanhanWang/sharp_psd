import SDPFormal

/-!
Module `Audit11.Foundation.Core`: Shared notation and basic facts for the audit layer.

See `Audit11/Foundation/README.md` for the group layout.
-/

open scoped MatrixOrder
open Finset
namespace SDPFormal.Audit11
variable {n k : ℕ}

theorem quad_nonneg {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (v : Fin n → ℝ) : 0 ≤ ∑ i, ∑ j, v i * Q i j * v j := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ).2 v
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h

theorem psd_gram {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) :
    ∃ u : Fin n → Fin n → ℝ, X = gram u := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  refine ⟨fun i j => B j i, ?_⟩
  ext i j
  rw [hB]
  simp [gram, Matrix.mul_apply]

noncomputable def sdp (Q : Matrix (Fin n) (Fin n) ℝ) :=
  sSup {v : ℝ | ∃ X, Elliptope X ∧ v = frobSq Q X}

theorem curvature_certificate {Q : Matrix (Fin n) (Fin n) ℝ} (hq : Q.PosSemidef)
    {y : Fin n → Fin k → ℝ} (hy : UnitRows y) {τ : ℝ} (ht : 0 ≤ τ)
    (hk : 2 ≤ k) (hc : TauConcave Q y τ) :
    sdp Q ≤ k / ((k : ℝ)-1) * (Fval Q y + n*τ/2) := by
  apply csSup_le
  · exact ⟨_, gram y, gram_elliptope y hy, rfl⟩
  · rintro v ⟨X,hX,rfl⟩
    obtain ⟨u,rfl⟩ := psd_gram hX.1
    have hu : UnitRows u := by
      intro i
      simpa [gram, pow_two] using hX.2 i
    exact bound_certificate Q (quad_nonneg hq) y hy τ ht hk hc u hu

theorem curvature_bound {Q : Matrix (Fin n) (Fin n) ℝ} (hq : Q.PosSemidef)
    {y : Fin n → Fin k → ℝ} (hy : UnitRows y) {τ : ℝ} (ht : 0 ≤ τ)
    (hk : 2 ≤ k) (hc : TauConcave Q y τ) :
    ((k:ℝ)-1)/k * sdp Q - n*τ/2 ≤ Fval Q y := by
  have h := curvature_certificate hq hy ht hk hc
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0:ℝ) < k-1 := by linarith
  have hpos' : (0:ℝ) < k := by linarith
  field_simp [hpos.ne', hpos'.ne'] at h ⊢
  nlinarith

noncomputable def binary (Q : Matrix (Fin n) (Fin n) ℝ) :=
  sSup {r : ℝ | ∃ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) ∧
    r = ∑ i, ∑ j, x i * Q i j * x j}

theorem feasible_bounded (Q : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove {v : ℝ | ∃ X, Elliptope X ∧ v = frobSq Q X} := by
  refine ⟨∑ i, ∑ j, |Q i j|, ?_⟩
  rintro v ⟨X,hX,rfl⟩
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hu := elliptope_entry_le_one hX i j
  have lower : -1 ≤ X i j := by
    obtain ⟨u,he⟩ := psd_gram hX.1
    have normI := hX.2 i
    have normJ := hX.2 j
    rw [he] at normI normJ ⊢
    have hh : 0 ≤ ∑ p, (u i p + u j p)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at hh
    simp only [pow_two] at hh
    simp only [gram] at normI normJ ⊢
    nlinarith
  calc Q i j * X i j ≤ |Q i j * X i j| := le_abs_self _
       _ ≤ |Q i j| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨lower,hu⟩)

theorem binary_le_sdp (Q : Matrix (Fin n) (Fin n) ℝ) : binary Q ≤ sdp Q := by
  apply csSup_le
  · exact ⟨_, fun _ => 1, fun _ => Or.inl rfl, rfl⟩
  · rintro v ⟨x,hx,rfl⟩
    let u : Fin n → Fin 1 → ℝ := fun i _ => x i
    have hu : UnitRows u := by
      intro i
      rcases hx i with h|h <;> simp [u,h]
    apply le_csSup (feasible_bounded Q)
    refine ⟨gram u,gram_elliptope u hu,?_⟩
    simp [gram, frobSq,u,Fin.sum_univ_one,mul_left_comm,mul_assoc]

#print axioms binary_le_sdp

theorem dual_error {Q : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → Fin k → ℝ}
    (hy : UnitRows y) (η : ℝ)
    (hs : (Matrix.diagonal (fun i => dval Q y i + η) - Q).PosSemidef) :
    Fval Q y ≤ sdp Q ∧ sdp Q ≤ Fval Q y + n*η := by
  constructor
  · exact le_csSup (feasible_bounded Q) ⟨gram y,gram_elliptope y hy,rfl⟩
  · apply csSup_le
    · exact ⟨_,gram y,gram_elliptope y hy,rfl⟩
    · rintro v ⟨X,hX,rfl⟩
      obtain ⟨u,rfl⟩ := psd_gram hX.1
      have hu : UnitRows u := by
        intro i
        simpa [gram,pow_two] using hX.2 i
      have h := weak_duality Q (fun i => dval Q y i + η) (quad_nonneg hs) u hu
      simpa [Finset.sum_add_distrib,trace_D_eq_F,Fval,gram,frobSq] using h

#print axioms dual_error
end SDPFormal.Audit11

#print axioms SDPFormal.Audit11.curvature_bound
#print axioms SDPFormal.Audit11.curvature_certificate
#check SDPFormal.centered_projector_psd
#print axioms SDPFormal.centered_projector_psd
#check SDPFormal.schur_form
#print axioms SDPFormal.schur_form
#check SDPFormal.sharp_bound
#print axioms SDPFormal.sharp_bound
#check SDPFormal.bound_certificate
#print axioms SDPFormal.bound_certificate
#check SDPFormal.cost_rank_threshold_rank_eq
#print axioms SDPFormal.cost_rank_threshold_rank_eq
#check SDPFormal.cost_rank_threshold_rank_lt
#print axioms SDPFormal.cost_rank_threshold_rank_lt
#check SDPFormal.exists_moment_frames
#print axioms SDPFormal.exists_moment_frames
#check SDPFormal.Frame_of_moment
#print axioms SDPFormal.Frame_of_moment
#check SDPFormal.Qa_psd
#print axioms SDPFormal.Qa_psd
#check SDPFormal.Qa_rank
#print axioms SDPFormal.Qa_rank
#check SDPFormal.Qa_mul
#print axioms SDPFormal.Qa_mul
#check SDPFormal.dval_Qa
#print axioms SDPFormal.dval_Qa
#check SDPFormal.Fval_Qa
#print axioms SDPFormal.Fval_Qa
#check SDPFormal.sdp_le
#print axioms SDPFormal.sdp_le
#check SDPFormal.opt_le
#print axioms SDPFormal.opt_le
#check SDPFormal.opt_attained
#print axioms SDPFormal.opt_attained
#check SDPFormal.sdp_attained
#print axioms SDPFormal.sdp_attained
#check SDPFormal.sdp_unique
#print axioms SDPFormal.sdp_unique
#check SDPFormal.Lop_Pb
#print axioms SDPFormal.Lop_Pb
#check SDPFormal.Lop_skew
#print axioms SDPFormal.Lop_skew
#check SDPFormal.Lop_PAy_of_fourth
#print axioms SDPFormal.Lop_PAy_of_fourth
#check SDPFormal.Lop_Z
#print axioms SDPFormal.Lop_Z
#check SDPFormal.Lop_quad_W
#print axioms SDPFormal.Lop_quad_W
#check SDPFormal.Theorem45_geodesic
#print axioms SDPFormal.Theorem45_geodesic
#check SDPFormal.Lop_nonpos_tangent
#print axioms SDPFormal.Lop_nonpos_tangent
#check SDPFormal.lemma_5_1
#print axioms SDPFormal.lemma_5_1
#check SDPFormal.corollary_5_2
#print axioms SDPFormal.corollary_5_2
#check SDPFormal.Fval_Qa_normal
#print axioms SDPFormal.Fval_Qa_normal
#check SDPFormal.dval_ge_diag
#print axioms SDPFormal.dval_ge_diag
#check SDPFormal.weak_duality
#print axioms SDPFormal.weak_duality

