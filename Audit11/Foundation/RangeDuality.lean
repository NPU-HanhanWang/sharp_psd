import Audit11.Foundation.Attainment
import Audit11.Foundation.DiagonalShift
import Audit11.Foundation.SphereDerivatives

/-! Elliptope endpoints and an attained minimizing SDP dual certificate.

The certificate proof factors an attained maximizer of the negated cost
and appends a zero column. The existing Hessian null-direction test
then certifies positive semidefiniteness of the diagonal slack.
-/

open Finset SDPFormal
noncomputable section

namespace Paper11

variable {n k : ℕ}

/-- The minimum of the linear objective over the elliptope. -/
def valLowerSDP (q : Mat n n) : ℝ := -valSDP (-q)

theorem frobSq_neg_cost (q x : Mat n n) : frobSq (-q) x = -frobSq q x := by
  simp [frobSq, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem frobSq_le_valSDP (q x : Mat n n) (hx : Elliptope x) :
    frobSq q x ≤ valSDP q :=
  le_csSup (SDPFormal.Audit11.feasible_bounded q) ⟨x, hx, rfl⟩

theorem valLowerSDP_le_frobSq (q x : Mat n n) (hx : Elliptope x) :
    valLowerSDP q ≤ frobSq q x := by
  have h := frobSq_le_valSDP (-q) x hx
  rw [frobSq_neg_cost] at h
  exact neg_le.mp h

theorem valLowerSDP_attained (q : Mat n n) :
    ∃ x : Mat n n, Elliptope x ∧ frobSq q x = valLowerSDP q := by
  obtain ⟨x, hx, hv⟩ := real_sdp_attained (-q)
  refine ⟨x, hx, ?_⟩
  rw [frobSq_neg_cost] at hv
  simp only [valLowerSDP, ← hv, neg_neg]

theorem sum_dval_eq_Fval (q : Mat n n) (y : Mat n k) :
    (∑ i, dval q y i) = Fval q y := by
  simp only [dval, QYrow, Fval, gram, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => by ring

/-- An optimal diagonal certificate for the maximization SDP. -/
theorem valSDP_diagonal_certificate (q : Mat n n) (hq : q.IsHermitian) :
    ∃ d : Fin n → ℝ, (Matrix.diagonal d - q).PosSemidef ∧ (∑ i, d i) = valSDP q := by
  classical
  obtain ⟨x, hx, hxval⟩ := real_sdp_attained q
  obtain ⟨u, hu⟩ := SDPFormal.Audit11.psd_gram hx.1
  let y : Mat n (n + 1) := fun i => Fin.cons 0 (u i)
  have hgram : gram y = x := by
    rw [hu]
    ext i j
    simp [gram, y, Fin.sum_univ_succ]
  have hy : UnitRows y := fun i => by
    have hi := hx.2 i
    rw [← hgram] at hi
    simpa [gram, pow_two] using hi
  have hf : Fval q y = valSDP q := by
    change frobSq q (gram y) = _
    rw [hgram, hxval]
  have hmax : localMaximum q y :=
    ⟨hy, 1, one_pos, fun z hz _ => hf ▸ frobSq_le_valSDP q (gram z) (gram_elliptope z hz)⟩
  have hsym (i j : Fin n) : q i j = q j i := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun hq j) i
  have hconc := (localMaximum_secondOrder q hsym y hmax).2
  let z : Fin (n + 1) → ℝ := Fin.cons 1 (fun _ => 0)
  have hzne : z ≠ 0 := by
    intro hz
    have h := congrFun hz 0
    simp [z] at h
  have hyz (i : Fin n) : ∑ p, y i p * z p = 0 := by
    simp [y, z, Fin.sum_univ_succ]
  refine ⟨dval q y, ?_, (sum_dval_eq_Fval q y).trans hf⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · exact (Matrix.isHermitian_diagonal_of_self_adjoint _
      (show IsSelfAdjoint (dval q y) from funext fun _ => star_trivial _)).sub hq
  · intro v
    have h := psd_of_null_vector q y hconc z hzne hyz v
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, Matrix.sub_apply]
    simpa only [mul_assoc] using h

/-- An optimal diagonal certificate for the minimization SDP. -/
theorem valLowerSDP_diagonal_certificate (q : Mat n n) (hq : q.IsHermitian) :
    ∃ b : Fin n → ℝ, (q - Matrix.diagonal b).PosSemidef ∧ (∑ i, b i) = valLowerSDP q := by
  obtain ⟨d, hd, he⟩ := valSDP_diagonal_certificate (-q) hq.neg
  refine ⟨-d, ?_, ?_⟩
  · change (q - Matrix.diagonal (fun i => -d i)).PosSemidef
    rw [← Matrix.diagonal_neg, sub_neg_eq_add, add_comm, ← sub_neg_eq_add]
    exact hd
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib, he, valLowerSDP]

theorem feasible_lower_certificate (q : Mat n n) (b : Fin n → ℝ)
    (hb : (q - Matrix.diagonal b).PosSemidef) : (∑ i, b i) ≤ valLowerSDP q := by
  obtain ⟨x, hx, heq⟩ := valLowerSDP_attained q
  have hp : 0 ≤ frobSq (q - Matrix.diagonal b) x := posSemidef_frob_nonneg hb hx.1
  rw [frobSq_sub_diagonal q x b hx.2, heq] at hp
  exact sub_nonneg.mp hp

/-- Strong duality, with an attained maximum in the diagonal dual. -/
theorem valLowerSDP_isGreatest_diagonal_dual (q : Mat n n) (hq : q.IsHermitian) :
    IsGreatest {r : ℝ | ∃ b : Fin n → ℝ, (q - Matrix.diagonal b).PosSemidef ∧
      r = ∑ i, b i} (valLowerSDP q) := by
  obtain ⟨b, hb, he⟩ := valLowerSDP_diagonal_certificate q hq
  refine ⟨⟨b, hb, he.symm⟩, ?_⟩
  rintro r ⟨d, hd, rfl⟩
  exact feasible_lower_certificate q d hd

/-- Diagonal-shift invariant curvature bound, with the manuscript's normalization. -/
theorem sdp_range_curvature (q : Mat n n) (hq : q.IsHermitian) (y : Mat n k)
    (hy : UnitRows y) {τ : ℝ} (ht : 0 ≤ τ) (hk : 2 ≤ k) (hc : TauConcave q y τ) :
    valSDP q - Fval q y ≤ (valSDP q - valLowerSDP q) / (k : ℝ) + n * τ / 2 := by
  obtain ⟨b, hb, he⟩ := valLowerSDP_diagonal_certificate q hq
  have h := diagonal_shift_curvature_bound q b hb y hy τ ht hk hc
  change ((k : ℝ) - 1) / k * valSDP q + (∑ i, b i) / k - n * τ / 2 ≤ Fval q y at h
  rw [he] at h
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hsplit : ((k : ℝ) - 1) / k * valSDP q =
      valSDP q - valSDP q / k := by field_simp
  rw [hsplit] at h
  rw [sub_div]
  linarith

theorem sdp_range_certificate (q : Mat n n) (hq : q.IsHermitian) (y : Mat n k)
    (hy : UnitRows y) {τ ell : ℝ} (ht : 0 ≤ τ) (hk : 2 ≤ k) (hc : TauConcave q y τ)
    (hell : ell ≤ valLowerSDP q) :
    Fval q y ≤ valSDP q ∧
      valSDP q ≤ ((k : ℝ) * Fval q y - ell + (k : ℝ) * n * τ / 2) / ((k : ℝ) - 1) := by
  refine ⟨frobSq_le_valSDP q (gram y) (gram_elliptope y hy), ?_⟩
  have hkpos : (0 : ℝ) < k := by positivity
  have hk1 : 0 < (k : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast (show 1 < k by omega))
  apply (le_div_iff₀ hk1).2
  have h := mul_le_mul_of_nonneg_right (sdp_range_curvature q hq y hy ht hk hc) hkpos.le
  rw [add_mul, div_mul_cancel₀ _ hkpos.ne'] at h
  nlinarith

end Paper11
