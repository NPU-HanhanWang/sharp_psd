import Audit11.Foundation.DiagonalRank
import Audit11.Foundation.Oracle

/-! Positive scaling of the cost and the positive-curvature alternative. -/

open Finset SDPFormal
noncomputable section

namespace Paper11

variable {n k : ℕ}

theorem psdDiagonalRank_smul (q : Mat n n) (t : ℝ) (ht : 0 < t) :
    psdDiagonalRank (t • q) = psdDiagonalRank q := by
  have hscale (q' : Mat n n) (d : Fin n → ℝ) (s : ℝ) :
      s • (q' + Matrix.diagonal d) = s • q' + Matrix.diagonal (s • d) := by
    rw [smul_add, Matrix.diagonal_smul]
  have hset : psdDiagonalRanks (t • q) = psdDiagonalRanks q := by
    ext r
    constructor
    · rintro ⟨d, hd, hr⟩
      have he : t⁻¹ • (t • q + Matrix.diagonal d) = q + Matrix.diagonal (t⁻¹ • d) := by
        rw [hscale, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      have hp := hd.smul (inv_nonneg.mpr ht.le)
      have hh := Matrix.rank_smul_of_mem_nonZeroDivisors (t • q + Matrix.diagonal d)
        (mem_nonZeroDivisors_iff_ne_zero.mpr (inv_ne_zero ht.ne'))
      rw [he] at hp hh
      exact ⟨t⁻¹ • d, hp, hh.trans hr⟩
    · rintro ⟨d, hd, hr⟩
      have hp := hd.smul ht.le
      have hh := Matrix.rank_smul_of_mem_nonZeroDivisors (q + Matrix.diagonal d)
        (mem_nonZeroDivisors_iff_ne_zero.mpr ht.ne')
      rw [hscale] at hp hh
      exact ⟨t • d, hp, hh.trans hr⟩
  simp only [psdDiagonalRank, hset]

theorem frobSq_smul_cost (t : ℝ) (q x : Mat n n) :
    frobSq (t • q) x = t * frobSq q x := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem valSDP_smul (q : Mat n n) (t : ℝ) (ht : 0 ≤ t) :
    valSDP (t • q) = t * valSDP q := by
  obtain ⟨x, hx, h⟩ := real_sdp_attained q
  obtain ⟨z, hz, hh⟩ := real_sdp_attained (t • q)
  apply le_antisymm
  · rw [← hh, frobSq_smul_cost]
    exact mul_le_mul_of_nonneg_left (frobSq_le_valSDP q z hz) ht
  · rw [← h, ← frobSq_smul_cost]
    exact frobSq_le_valSDP (t • q) x hx

private theorem qyrow_smul (t : ℝ) (q : Mat n n) (y : Mat n k) (i : Fin n) (p : Fin k) :
    QYrow (t • q) y i p = t * QYrow q y i p := by
  simp only [QYrow, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem dval_smul (t : ℝ) (q : Mat n n) (y : Mat n k) (i : Fin n) :
    dval (t • q) y i = t * dval q y i := by
  simp only [dval, qyrow_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem hessForm_smul (t : ℝ) (q : Mat n n) (y v : Mat n k) :
    hessForm (t • q) y v = t * hessForm q y v := by
  change (∑ i, ∑ p, v i p * QYrow (t • q) v i p) -
    (∑ i, dval (t • q) y i * ∑ p, (v i p) ^ 2) =
    t * ((∑ i, ∑ p, v i p * QYrow q v i p) - (∑ i, dval q y i * ∑ p, (v i p) ^ 2))
  simp only [qyrow_smul, dval_smul, mul_sub, mul_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring

theorem stationary_smul (q : Mat n n) (y : Mat n k) (hs : stationary q y) (t : ℝ) :
    stationary (t • q) y := by
  intro i p
  rw [qyrow_smul, dval_smul, hs i p, mul_assoc]

theorem psdDiagonalRank_gap_positive_curvature (n k : ℕ) (hn : 0 < n) (hk : 2 ≤ k)
    (q : Mat n n) (hq : q.IsHermitian) (hr : psdDiagonalRank q ≤ k)
    (y : Mat n k) (hy : UnitRows y) (hs : stationary q y) (hgap : Fval q y < valSDP q) :
    ∃ v : Mat n k, IsTangent y v ∧ 0 < hessForm q y v := by
  by_contra! h
  have hc : TauConcave q y 0 := fun v hv => by simpa using h v hv
  exact hgap.ne (psdDiagonalRank_exactness n k hn hk q hq hr y hy hs hc)

theorem scale_gap_and_curvature (q : Mat n n) (y v : Mat n k)
    (hs : stationary q y) (hgap : Fval q y < valSDP q) (hp : 0 < hessForm q y v)
    (η : ℝ) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ psdDiagonalRank (t • q) = psdDiagonalRank q ∧
      stationary (t • q) y ∧ Fval (t • q) y < valSDP (t • q) ∧
      0 < 2 * hessForm (t • q) y v ∧ 2 * hessForm (t • q) y v < η := by
  let t := η / (4 * hessForm q y v)
  have ht : 0 < t := div_pos hη (mul_pos (by norm_num) hp)
  refine ⟨t, ht, psdDiagonalRank_smul q t ht, stationary_smul q y hs t, ?_, ?_, ?_⟩
  · change frobSq (t • q) (gram y) < valSDP (t • q)
    rw [frobSq_smul_cost, valSDP_smul q t ht.le]
    exact mul_lt_mul_of_pos_left hgap ht
  · rw [hessForm_smul]
    positivity
  · rw [hessForm_smul]
    dsimp [t]
    have hp' : hessForm q y v ≠ 0 := hp.ne'
    field_simp
    nlinarith [mul_pos hη (sq_pos_of_ne_zero hp')]

end Paper11
