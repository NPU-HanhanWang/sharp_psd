import Audit11.Foundation.DiagonalRank
import Audit11.HighRank.SharpRanks

/-! The sharpness part of the diagonal-invariant cost-rank threshold. -/

open SDPFormal SDPFormal.Audit11
noncomputable section

namespace Paper11

/-- Theorem 1.1(2): the prescribed examples have minimum PSD representative rank exactly k+1. -/
theorem psdDiagonalRank_sharpness (k : ℕ) (hk : 2 ≤ k) (a : ℝ)
    (ha : 1 < a) (ha' : a < (k : ℝ) / ((k : ℝ) - 1)) :
    ∃ (n : ℕ) (y : Mat n k), Frame y ∧ ThirdMoment y ∧ FourthMoment y ∧
      let q := Qa y a
      k + 1 ≤ n ∧ q.PosSemidef ∧ q.rank = k + 1 ∧ psdDiagonalRank q = k + 1 ∧
      strictMaximum q y ∧ (∃ z : Mat n k, UnitRows z ∧ Fval q y < Fval q z) ∧
      Fval q y = n ∧ valSDP q = a * n ∧ Fval q y < valSDP q := by
  obtain ⟨n, y, hn, hy, hmean, htight, h3, h4⟩ := exists_moment_frames k hk
  have hk0 : 0 < k := by omega
  have hn0 : 0 < n := by rw [hn]; positivity
  have hf : Frame y := ⟨hy, hmean, fun p q => by
    rw [htight p q]
    by_cases h : p = q <;> simp [h]⟩
  let q := Qa y a
  have hq : q.PosSemidef := Qa_matrix_psd hf hn0 (by linarith)
  have hr : q.rank = k + 1 := Qa_rank y hf a (by linarith) hn0 hk0
  have hn' : k + 1 ≤ n := by simpa only [hr, Fintype.card_fin] using q.rank_le_card_width
  have hv : Fval q y = n := Fval_Qa y hf a hk0 hn0
  have hu : valSDP q = a * n := sdp_Qa y hf a ha.le hk0 hn0
  have hm : strictMaximum q y := moment_frame_strict_maximum y hf h3 h4 hn0 hk a ha ha'
  have hng := Qa_nonglobal y hf a hn0 hk0 ha
  obtain ⟨z, hz, hlt⟩ := hng
  have hgap := hlt.trans_le (frobSq_le_valSDP q (gram z) (gram_elliptope z hz))
  have hsym (i j : Fin n) : q i j = q j i := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun hq.isHermitian j) i
  obtain ⟨hs, hc⟩ := localMaximum_secondOrder q hsym y hm.1
  obtain ⟨hl, hh⟩ := psdDiagonalRank_bounds_of_gap n k hn0 hk q hq y hy hs hc hgap
  exact ⟨n, y, hf, h3, h4, hn', hq, hr, le_antisymm (hh.trans_eq hr) hl,
    hm, ⟨z, hz, hlt⟩, hv, hu, hgap⟩

end Paper11
