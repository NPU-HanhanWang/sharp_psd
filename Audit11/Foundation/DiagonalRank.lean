import Audit11.Foundation.RangeDuality
import Audit11.Foundation.Rank

/-! Minimum rank of a PSD diagonal representative and exactness at that width. -/

open Finset SDPFormal
noncomputable section

namespace Paper11

variable {n k : ℕ}

/-- The ranks of the PSD matrices obtained by adding a diagonal. -/
def psdDiagonalRanks (q : Mat n n) : Set ℕ :=
  {r | ∃ d : Fin n → ℝ, (q + Matrix.diagonal d).PosSemidef ∧
    (q + Matrix.diagonal d).rank = r}

/-- The manuscript's diagonal-invariant PSD cost rank. -/
def psdDiagonalRank (q : Mat n n) : ℕ := sInf (psdDiagonalRanks q)

theorem psdDiagonalRank_attained (q : Mat n n) (hq : q.IsHermitian) :
    ∃ d : Fin n → ℝ, (q + Matrix.diagonal d).PosSemidef ∧
      (q + Matrix.diagonal d).rank = psdDiagonalRank q := by
  obtain ⟨b, hb, _⟩ := valLowerSDP_diagonal_certificate q hq
  have hd : (q + Matrix.diagonal (-b)).PosSemidef := by
    change (q + Matrix.diagonal (fun i => -b i)).PosSemidef
    rwa [← Matrix.diagonal_neg, ← sub_eq_add_neg]
  change psdDiagonalRank q ∈ psdDiagonalRanks q
  exact Nat.sInf_mem (show (psdDiagonalRanks q).Nonempty from ⟨_, -b, hd, rfl⟩)

theorem psdDiagonalRank_le (q : Mat n n) (d : Fin n → ℝ)
    (h : (q + Matrix.diagonal d).PosSemidef) :
    psdDiagonalRank q ≤ (q + Matrix.diagonal d).rank :=
  Nat.sInf_le ⟨d, h, rfl⟩

theorem psdDiagonalRank_add_diagonal (q : Mat n n) (b : Fin n → ℝ) :
    psdDiagonalRank (q + Matrix.diagonal b) = psdDiagonalRank q := by
  have h (d : Fin n → ℝ) :
      (q + Matrix.diagonal b) + Matrix.diagonal d = q + Matrix.diagonal (b + d) := by
    rw [add_assoc]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]
  have hs : psdDiagonalRanks (q + Matrix.diagonal b) = psdDiagonalRanks q := by
    ext r
    constructor
    · rintro ⟨d, hd, hr⟩
      rw [h d] at hd hr
      exact ⟨b + d, hd, hr⟩
    · rintro ⟨d, hd, hr⟩
      refine ⟨d - b, ?_, ?_⟩ <;>
        rw [h, add_comm b, sub_add_cancel] <;> assumption
  unfold psdDiagonalRank
  rw [hs]

/-- The sufficient part of Theorem 1.1. -/
theorem psdDiagonalRank_exactness (n k : ℕ) (hn : 0 < n) (hk : 2 ≤ k)
    (q : Mat n n) (hq : q.IsHermitian) (hr : psdDiagonalRank q ≤ k)
    (y : Mat n k) (hy : UnitRows y) (hs : stationary q y) (hc : TauConcave q y 0) :
    Fval q y = valSDP q := by
  obtain ⟨d, hd, hdr⟩ := psdDiagonalRank_attained q hq
  have hshift : q - Matrix.diagonal (-d) = q + Matrix.diagonal d := by
    change q - Matrix.diagonal (fun i => -d i) = q + Matrix.diagonal d
    rw [← Matrix.diagonal_neg, sub_neg_eq_add]
  rw [← hshift] at hd hdr
  have hs' : stationary (q - Matrix.diagonal (-d)) y := by
    intro i p
    apply sub_eq_zero.mp
    rw [gradient_residual_sub_diagonal q (-d) y hy i p]
    exact sub_eq_zero.mpr (hs i p)
  have hc' : TauConcave (q - Matrix.diagonal (-d)) y 0 := by
    intro V hV
    rw [hessForm_sub_diagonal q (-d) y V hy]
    exact hc V hV
  have h := SDPFormal.Audit11.cost_rank_globality n k hn hk
    (q - Matrix.diagonal (-d)) y hd (hdr.trans_le hr) hy hs' hc'
  change Fval (q - Matrix.diagonal (-d)) y = SDPFormal.sdp (q - Matrix.diagonal (-d)) at h
  rw [fval_sub_diagonal q (-d) y hy, sdp_sub_diagonal] at h
  exact sub_left_inj.mp h

theorem psdDiagonalRank_bounds_of_gap (n k : ℕ) (hn : 0 < n) (hk : 2 ≤ k)
    (q : Mat n n) (hq : q.PosSemidef) (y : Mat n k) (hy : UnitRows y)
    (hs : stationary q y) (hc : TauConcave q y 0) (hgap : Fval q y < valSDP q) :
    k + 1 ≤ psdDiagonalRank q ∧ psdDiagonalRank q ≤ q.rank := by
  have hhigh : k < psdDiagonalRank q := by
    apply lt_of_not_ge
    intro hl
    exact hgap.ne (psdDiagonalRank_exactness n k hn hk q hq.isHermitian hl y hy hs hc)
  have hzero : (q + Matrix.diagonal (0 : Fin n → ℝ)).PosSemidef := by simpa using hq
  exact ⟨by omega, by simpa using psdDiagonalRank_le q 0 hzero⟩

end Paper11
