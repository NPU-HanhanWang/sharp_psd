import Audit11.Foundation.RangeDuality
import Audit11.Geometry.RiemHess
import Audit11.Foundation.Oracle

/-! The elliptope Lagrangian, strict feasibility and invariance of the range certificate. -/

open Finset SDPFormal
noncomputable section

namespace Paper11

variable {n k : ℕ}

def lowerLagrangian (q : Mat n n) (b : Fin n → ℝ) (x : Mat n n) : ℝ :=
  frobSq q x + ∑ i, b i * (1 - x i i)

theorem lowerLagrangian_eq (q x : Mat n n) (b : Fin n → ℝ) :
    lowerLagrangian q b x = (∑ i, b i) + frobSq (q - Matrix.diagonal b) x := by
  classical
  simp [lowerLagrangian, frobSq, Matrix.sub_apply, Matrix.diagonal_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib]
  ring

theorem lowerLagrangian_min (q : Mat n n) (b : Fin n → ℝ)
    (hb : (q - Matrix.diagonal b).PosSemidef) :
    IsLeast {r : ℝ | ∃ x : Mat n n, x.PosSemidef ∧ r = lowerLagrangian q b x}
      (∑ i, b i) := by
  refine ⟨⟨0, Matrix.PosSemidef.zero, by rw [lowerLagrangian_eq]; simp [frobSq]⟩, ?_⟩
  rintro v ⟨x, hx, rfl⟩
  rw [lowerLagrangian_eq]
  exact le_add_of_nonneg_right (posSemidef_frob_nonneg hb hx)

theorem lowerLagrangian_unbounded (q : Mat n n) (hq : q.IsHermitian) (b : Fin n → ℝ)
    (hb : ¬ (q - Matrix.diagonal b).PosSemidef) :
    ∀ r : ℝ, ∃ x : Mat n n, x.PosSemidef ∧ lowerLagrangian q b x < r := by
  have hsym : (q - Matrix.diagonal b).IsHermitian :=
    hq.sub (Matrix.isHermitian_diagonal_of_self_adjoint _
      (show IsSelfAdjoint b from funext fun _ => star_trivial _))
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hb
  have hv := not_forall.mp (fun hc => hb ⟨hsym, hc⟩)
  obtain ⟨v, hv⟩ := hv
  have hneg : frobSq (q - Matrix.diagonal b) (outer v) < 0 := by
    apply lt_of_not_ge
    intro hh
    apply hv
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    rw [frobSq_outer] at hh
    convert hh using 3
    ring
  have houter : (outer v).PosSemidef := by
    change (Matrix.vecMulVec v v).PosSemidef
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v
  intro r
  set c := frobSq (q - Matrix.diagonal b) (outer v)
  let t := max 0 (((∑ i, b i) - r) / (-c)) + 1
  have ht : 0 ≤ t := by
    have := le_max_left (0 : ℝ) (((∑ i, b i) - r) / (-c))
    dsimp [t]
    linarith
  refine ⟨t • outer v, houter.smul ht, ?_⟩
  rw [lowerLagrangian_eq]
  have hmul : frobSq (q - Matrix.diagonal b) (t • outer v) = t * c := by
    simp only [c, frobSq, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hmul]
  have hc : 0 < -c := by linarith
  have ht' : ((∑ i, b i) - r) / (-c) < t :=
    (le_max_right 0 _).trans_lt (lt_add_one _)
  have hh := (div_lt_iff₀ hc).mp ht'
  linarith

theorem elliptope_strict_feasibility (q : Mat n n) (hq : q.IsHermitian) :
    (1 : Mat n n).PosDef ∧ Elliptope (1 : Mat n n) ∧
      (∃ b : Fin n → ℝ, (q - Matrix.diagonal b).PosDef) ∧
      (∃ d : Fin n → ℝ, (Matrix.diagonal d - q).PosDef) := by
  classical
  obtain ⟨b, hb, _⟩ := valLowerSDP_diagonal_certificate q hq
  obtain ⟨d, hd, _⟩ := valSDP_diagonal_certificate q hq
  have hi : (1 : Mat n n).PosDef := Matrix.PosDef.one
  refine ⟨hi, ⟨hi.posSemidef, by simp⟩, ⟨b - 1, ?_⟩, ⟨d + 1, ?_⟩⟩
  · have he : q - Matrix.diagonal (b - 1) = 1 + (q - Matrix.diagonal b) := by
      ext i j
      by_cases h : i = j
      · simp [Matrix.diagonal_apply, Matrix.one_apply, h]
        ring
      · simp [Matrix.diagonal_apply, Matrix.one_apply, h]
    exact he ▸ hi.add_posSemidef hb
  · have he : Matrix.diagonal (d + 1) - q = 1 + (Matrix.diagonal d - q) := by
      ext i j
      by_cases h : i = j
      · simp [Matrix.diagonal_apply, Matrix.one_apply, h]
        ring
      · simp [Matrix.diagonal_apply, Matrix.one_apply, h]
    exact he ▸ hi.add_posSemidef hd

theorem valSDP_isLeast_diagonal_dual (q : Mat n n) (hq : q.IsHermitian) :
    IsLeast {r : ℝ | ∃ d : Fin n → ℝ, (Matrix.diagonal d - q).PosSemidef ∧
      r = ∑ i, d i} (valSDP q) := by
  obtain ⟨d, hd, he⟩ := valSDP_diagonal_certificate q hq
  refine ⟨⟨d, hd, he.symm⟩, ?_⟩
  rintro r ⟨b, hb, rfl⟩
  obtain ⟨x, hx, hv⟩ := real_sdp_attained q
  have hh : (-q - Matrix.diagonal (-b)).PosSemidef := by
    change (-q - Matrix.diagonal (fun i => -b i)).PosSemidef
    rwa [← Matrix.diagonal_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  have hp : 0 ≤ frobSq (-q - Matrix.diagonal (-b)) x := posSemidef_frob_nonneg hh hx.1
  rw [frobSq_sub_diagonal (-q) x (-b) hx.2, frobSq_neg_cost, hv] at hp
  simp only [Pi.neg_apply, Finset.sum_neg_distrib] at hp
  linarith

theorem valLowerSDP_sub_diagonal (q : Mat n n) (b : Fin n → ℝ) :
    valLowerSDP (q - Matrix.diagonal b) = valLowerSDP q - ∑ i, b i := by
  have hneg : -(q - Matrix.diagonal b) = -q - Matrix.diagonal (-b) := by
    change -(q - Matrix.diagonal b) = -q - Matrix.diagonal (fun i => -b i)
    rw [← Matrix.diagonal_neg]
    abel
  unfold valLowerSDP
  rw [hneg]
  change -SDPFormal.sdp (-q - Matrix.diagonal (-b)) = -SDPFormal.sdp (-q) - ∑ i, b i
  rw [sdp_sub_diagonal]
  simp only [Pi.neg_apply, Finset.sum_neg_distrib]
  ring

theorem gradQ_sub_diagonal (q : Mat n n) (b : Fin n → ℝ) (y : Mat n k) (hy : UnitRows y) :
    gradQ (q - Matrix.diagonal b) y = gradQ q y := by
  ext i p
  simp only [gradQ, gradient_residual_sub_diagonal q b y hy]

theorem halfRiemHess_sub_diagonal (q : Mat n n) (b : Fin n → ℝ) (y v : Mat n k)
    (hy : UnitRows y) :
    SDPFormal.Audit11.halfRiemHess (q - Matrix.diagonal b) y v =
      SDPFormal.Audit11.halfRiemHess q y v := by
  unfold SDPFormal.Audit11.halfRiemHess
  congr 1
  funext i p
  change QYrow (q - Matrix.diagonal b) v i p - dval (q - Matrix.diagonal b) y i * v i p =
    QYrow q v i p - dval q y i * v i p
  rw [qyrow_sub_diagonal q b v i p, dval_sub_diagonal q b y hy i]
  ring

theorem tauConcave_iff_full_hessian_bound (q : Mat n n) (y : Mat n k) (τ : ℝ) :
    TauConcave q y τ ↔ ∀ v : Mat n k, IsTangent y v →
      2 * (∑ i, ∑ p, v i p * SDPFormal.Audit11.halfRiemHess q y v i p) ≤
        τ * ∑ i, ∑ p, (v i p) ^ 2 := by
  constructor <;> intro h v hv
  · rw [← SDPFormal.Audit11.hessForm_eq_halfRiemHess q y v hv]
    nlinarith [h v hv]
  · have hh := h v hv
    rw [← SDPFormal.Audit11.hessForm_eq_halfRiemHess q y v hv] at hh
    nlinarith

theorem psd_range_multiplicative (q : Mat n n) (hq : q.PosSemidef) (y : Mat n k)
    (hy : UnitRows y) {τ : ℝ} (ht : 0 ≤ τ) (hk : 2 ≤ k) (hc : TauConcave q y τ) :
    let bound := ((k : ℝ) - 1) / k * valSDP q - n * τ / 2
    bound ≤ bound + valLowerSDP q / (k : ℝ) ∧ bound + valLowerSDP q / (k : ℝ) ≤ Fval q y := by
  dsimp
  obtain ⟨x, hx, hval⟩ := valLowerSDP_attained q
  have hl : 0 ≤ valLowerSDP q := hval ▸ posSemidef_frob_nonneg hq hx.1
  refine ⟨le_add_of_nonneg_right (div_nonneg hl (by positivity)), ?_⟩
  obtain ⟨b, hb, he⟩ := valLowerSDP_diagonal_certificate q hq.isHermitian
  have h := diagonal_shift_curvature_bound q b hb y hy τ ht hk hc
  change ((k : ℝ) - 1) / k * valSDP q + (∑ i, b i) / k - n * τ / 2 ≤ Fval q y at h
  rw [he] at h
  convert h using 1
  ring

theorem range_certificate_sub_diagonal (q : Mat n n) (b : Fin n → ℝ) (y : Mat n k)
    (hy : UnitRows y) (τ ell : ℝ) (hk : 2 ≤ k) :
    ((k : ℝ) * Fval (q - Matrix.diagonal b) y - (ell - ∑ i, b i) +
        (k : ℝ) * n * τ / 2) / ((k : ℝ) - 1) =
      ((k : ℝ) * Fval q y - ell + (k : ℝ) * n * τ / 2) / ((k : ℝ) - 1) - ∑ i, b i := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr
    (ne_of_gt (by exact_mod_cast (show 1 < k by omega)))
  rw [fval_sub_diagonal q b y hy]
  field_simp
  ring

theorem binary_range_certificate (q : Mat n n) (hq : q.IsHermitian) (y : Mat n k)
    (hy : UnitRows y) {τ ell : ℝ} (ht : 0 ≤ τ) (hk : 2 ≤ k) (hc : TauConcave q y τ)
    (hell : ell ≤ valLowerSDP q) :
    valCut q ≤ ((k : ℝ) * Fval q y - ell + (k : ℝ) * n * τ / 2) / ((k : ℝ) - 1) :=
  (SDPFormal.Audit11.binary_le_sdp q).trans (sdp_range_certificate q hq y hy ht hk hc hell).2

end Paper11
