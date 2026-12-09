import SDPFormal.Spectrum.Theorem45Complete
import SDPFormal.Spectrum.Theorem45Core
import SDPFormal.Frames.QaRank

/-!
Module `Audit11.Geometry.Sharp`: Sharpness results.

See `Audit11/Geometry/README.md` for the group layout.
-/

open Finset
namespace SDPFormal.Audit11
variable {n k : ℕ}

theorem frame_hessian {y : Fin n → Fin k → ℝ} (hf : Frame y) (a : ℝ)
    (hn : 0<n) (hk : 0<k) {V : Fin n → Fin k → ℝ} (ht : IsTangent y V) :
    hessForm (Qa y a) y V = ipField V (Lop y V a) := by
  have hval := trace_D_eq_F (Qa y a) V
  change (∑ i, ∑ p, V i p * ∑ j, Qa y a i j * V j p) = Fval (Qa y a) V at hval
  rw [hessForm,hval,Fval_Qa_eq,sum_yU_sq,ipField_Lop_expand]
  simp only [dval_Qa y hf a hk hn,one_mul]
  have proj (i : Fin n) (b : Fin k → ℝ) :
      ipVec (V i) (fun p => ∑ q, Proj y i p q*b q) = ipVec (V i) b :=
    ip_Proj_eq y V ht i b
  simp only [proj,sum_ipVec_vbar,sum_ipVec_Mmom,div_eq_mul_inv]
  ring

theorem sharp_witness (k : ℕ) (hk : 2 ≤ k) (τ : ℝ) (hτ : 0≤τ) :
    ∃ (n : ℕ) (q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ),
      0<n ∧ q.PosSemidef ∧ q.rank=k+1 ∧ UnitRows y ∧ 0<SDPFormal.sdp q ∧
      TauConcave q y τ ∧ Fval q y = ((k:ℝ)-1)/k * SDPFormal.sdp q - n*τ/2 := by
  obtain ⟨n,y,hn,hy,h1,h2,h3,h4⟩ := exists_moment_frames k hk
  have hn' : 0<n := by rw [hn]; positivity
  have hk' : 0<k := by omega
  have hf := Frame_of_moment y hy h1 h2
  let a := tauCost k τ
  have ha : 0<a := tauCost_pos hk τ hτ
  have symmQ : (Qa y a).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,Qa,gram]
    congr 2
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  have psd : (Qa y a).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨symmQ,fun v => ?_⟩
    simpa [dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc] using Qa_psd y a ha hn' v
  refine ⟨n,Qa y a,y,hn',psd,Qa_rank y hf a ha hn' hk',hy,?_,?_,?_⟩
  · rw [sdp_Qa y hf a (tauCost_ge_one hk τ hτ) hk' hn']
    positivity
  · intro V ht
    rw [frame_hessian hf a hn' hk' ht]
    simpa [ipField,ipVec,pow_two,a] using Theorem45_rayleigh y hf h3 h4 hn' hk τ hτ V ht
  · exact Theorem45_value_equality y hf h3 h4 hn' hk τ hτ

#print axioms frame_hessian
#print axioms sharp_witness
#print axioms SDPFormal.Theorem45_lambda_max
#print axioms SDPFormal.Theorem45_strict_neg
#print axioms SDPFormal.Prop44_complete_spectrum
/-- Necessary bounds on any two uniform coefficients, tested at τ=0 and τ=1. -/
theorem optimal_coefficients (k : ℕ) (hk : 2 ≤ k) (c b : ℝ)
    (uniform : ∀ (n : ℕ) (q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ)
      (τ : ℝ), 0 < n → q.PosSemidef → UnitRows y → 0 ≤ τ → TauConcave q y τ →
      c * SDPFormal.sdp q - b*n*τ ≤ Fval q y) :
    c ≤ ((k:ℝ)-1)/k ∧ (c = ((k:ℝ)-1)/k → 1/2 ≤ b) := by
  constructor
  · obtain ⟨n,q,y,hn,hq,_,hy,hpos,hc,he⟩ := sharp_witness k hk 0 (by norm_num)
    have h := uniform n q y 0 hn hq hy (by norm_num) hc
    rw [he] at h
    simp only [mul_zero,zero_div,sub_zero] at h
    exact le_of_mul_le_mul_right h hpos
  · intro hcoef
    obtain ⟨n,q,y,hn,hq,_,hy,_,hc,he⟩ := sharp_witness k hk 1 (by norm_num)
    have h := uniform n q y 1 hn hq hy (by norm_num) hc
    rw [he,← hcoef] at h
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    by_contra! hsmall
    nlinarith [mul_pos (sub_pos.mpr hsmall) hn']

#print axioms optimal_coefficients
end SDPFormal.Audit11
