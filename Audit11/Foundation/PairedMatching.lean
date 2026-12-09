import Audit11.Foundation.DiagonalRank
import Audit11.Foundation.SingleRow

/-! The matching example in Section 7.2: cost-specific exactness above the uniform cutoff. -/

open Finset SDPFormal
noncomputable section

namespace Paper11

variable {m k : ℕ}

def matchingPartner (i : Fin (m * 2)) : Fin (m * 2) :=
  let p : Fin m × Fin 2 := finProdFinEquiv.symm i
  finProdFinEquiv (p.1, if p.2 = 0 then 1 else 0)

@[simp] theorem matchingPartner_zero (j : Fin m) :
    matchingPartner (finProdFinEquiv (j, (0 : Fin 2))) = finProdFinEquiv (j, (1 : Fin 2)) := by
  simp [matchingPartner]

@[simp] theorem matchingPartner_one (j : Fin m) :
    matchingPartner (finProdFinEquiv (j, (1 : Fin 2))) = finProdFinEquiv (j, (0 : Fin 2)) := by
  simp [matchingPartner]

theorem matchingPartner_ne (i : Fin (m * 2)) : matchingPartner i ≠ i := by
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  fin_cases b <;> simp

theorem matchingPartner_involutive : Function.Involutive (@matchingPartner m) := by
  intro i
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  fin_cases b <;> simp

/-- Block diagonal, with zero diagonal and unit off-diagonal in each two-row block. -/
def matchingCost (m : ℕ) : Mat (m * 2) (m * 2) :=
  fun i j => if j = matchingPartner i then 1 else 0

theorem matchingCost_hermitian (m : ℕ) : (matchingCost m).IsHermitian := by
  ext i j
  have h : i = matchingPartner j ↔ j = matchingPartner i := by
    constructor <;> intro he <;> rw [he, matchingPartner_involutive]
  simp [matchingCost, h]

private theorem matchingCost_submatrix (d : Fin (m * 2) → ℝ) :
    (matchingCost m + Matrix.diagonal d).submatrix
      (fun j : Fin m => finProdFinEquiv (j, (0 : Fin 2)))
      (fun j : Fin m => finProdFinEquiv (j, (1 : Fin 2))) = 1 := by
  ext i j
  simp [matchingCost, Matrix.diagonal_apply, Matrix.one_apply, eq_comm]

private def matchingFactor (m : ℕ) : Mat (m * 2) m :=
  fun i p => if p = (finProdFinEquiv.symm i : Fin m × Fin 2).1 then 1 else 0

private theorem matchingFactor_unit (m : ℕ) : UnitRows (matchingFactor m) := by
  intro i
  simp [matchingFactor, ite_pow]

private theorem matchingCost_add_one (m : ℕ) :
    matchingCost m + (1 : Mat (m * 2) (m * 2)) = gram (matchingFactor m) := by
  ext i j
  obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective j
  fin_cases b <;> fin_cases c <;>
    simp [matchingCost, Matrix.one_apply, gram, matchingFactor, ite_mul, eq_comm]

theorem matchingCost_psdDiagonalRank (m : ℕ) : psdDiagonalRank (matchingCost m) = m := by
  obtain ⟨d, _, hd⟩ := psdDiagonalRank_attained _ (matchingCost_hermitian m)
  apply le_antisymm
  · have h := (gram_elliptope _ (matchingFactor_unit m)).1
    rw [← matchingCost_add_one, ← Matrix.diagonal_one (n := Fin (m * 2)) (α := ℝ)] at h
    refine (psdDiagonalRank_le _ 1 h).trans ?_
    change (matchingCost m + Matrix.diagonal (fun _ => (1 : ℝ))).rank ≤ m
    rw [Matrix.diagonal_one, matchingCost_add_one]
    change ((matchingFactor m) * (matchingFactor m).transpose).rank ≤ m
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using (matchingFactor m).rank_le_card_width)
  · have h := Matrix.rank_submatrix_le (matchingCost m + Matrix.diagonal d)
      (fun j : Fin m => finProdFinEquiv (j, (0 : Fin 2)))
      (fun j : Fin m => finProdFinEquiv (j, (1 : Fin 2)))
    rw [matchingCost_submatrix, hd] at h
    simpa using h

private theorem matchingCost_pairing (x : Mat (m * 2) (m * 2)) :
    frobSq (matchingCost m) x = ∑ i, x i (matchingPartner i) := by
  simp [frobSq, matchingCost, ite_mul]

theorem matchingCost_exactness (hk : 2 ≤ k) (y : Mat (m * 2) k)
    (hy : UnitRows y) (hs : stationary (matchingCost m) y) (hc : TauConcave (matchingCost m) y 0) :
    Fval (matchingCost m) y = valSDP (matchingCost m) := by
  have hrow (i : Fin (m * 2)) (p : Fin k) :
      QYrow (matchingCost m) y i p = y (matchingPartner i) p := by
    simp [QYrow, matchingCost, ite_mul]
  have hd (i : Fin (m * 2)) : 0 ≤ dval (matchingCost m) y i := by
    have h := SDPFormal.Audit11.single_row (matchingCost m) y hy hk 0 hc i
    simpa [matchingCost, (matchingPartner_ne i).symm] using h
  have hpair (i : Fin (m * 2)) : y (matchingPartner i) = y i := by
    have hentry (p : Fin k) : y (matchingPartner i) p = dval (matchingCost m) y i * y i p :=
      (hrow i p).symm.trans (hs i p)
    have hsquare : (dval (matchingCost m) y i) ^ 2 = 1 := by
      have h := hy (matchingPartner i)
      simp only [hentry, mul_pow, ← Finset.mul_sum, hy i, mul_one] at h
      exact h
    have hone : dval (matchingCost m) y i = 1 := by nlinarith [hd i]
    exact funext fun p => by rw [hentry, hone, one_mul]
  apply le_antisymm
  · exact frobSq_le_valSDP _ (gram y) (gram_elliptope y hy)
  · obtain ⟨x, hx, hval⟩ := real_sdp_attained (matchingCost m)
    rw [← hval]
    change frobSq (matchingCost m) x ≤ frobSq (matchingCost m) (gram y)
    simp only [matchingCost_pairing]
    apply Finset.sum_le_sum
    intro i _
    have he : gram y i (matchingPartner i) = 1 := by
      simpa only [gram, hpair i, pow_two] using hy i
    rw [he]
    exact elliptope_entry_le_one hx i (matchingPartner i)

end Paper11
