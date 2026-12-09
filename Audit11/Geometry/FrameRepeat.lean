/-
Remark 5.2 of the paper: repeating the finite moment-frame list preserves all frame and
moment conditions, and scales `n` by the repetition count.

This is used twice downstream:
 * to obtain frames with `n ≥ k + c` for arbitrary `c` (Theorem 6.2);
 * to produce *explicit* orthonormal vectors in the orthogonal complement of
   `span {e, col Y}`, by doubling rows (`Audit11/HighRank/OrthoVec.lean`).
-/
import Audit11.Geometry.FrameValue

/-!
Module `Audit11.Geometry.FrameRepeat`: Remark 5.2, row repetition preserves the frame.

See `Audit11/Geometry/README.md` for the group layout.
-/

open Finset

noncomputable section

namespace SDPFormal.Audit11

/-- Repeat every row of `y` exactly `m` times: the row index `Fin (m * n)` is identified with
`Fin m × Fin n` via `finProdFinEquiv`, and the entry only depends on the second component. -/
noncomputable def frameRepeat {n k : ℕ} (y : Fin n → Fin k → ℝ) (m : ℕ) :
    Fin (m * n) → Fin k → ℝ :=
  fun i p => y (finProdFinEquiv.symm i).2 p

@[simp]
lemma frameRepeat_apply {n k : ℕ} (y : Fin n → Fin k → ℝ) (m : ℕ) (a : Fin m) (j : Fin n)
    (p : Fin k) : frameRepeat y m (finProdFinEquiv (a, j)) p = y j p := by
  simp [frameRepeat]

/-- Sums over the repeated list equal `m` times sums over the original list. -/
lemma sum_frameRepeat {n : ℕ} (m : ℕ) (f : Fin n → ℝ) :
    ∑ i : Fin (m * n), f ((finProdFinEquiv.symm i).2) = (m : ℝ) * ∑ j, f j := by
  rw [Fintype.sum_equiv finProdFinEquiv.symm (fun i : Fin (m * n) =>
      f ((finProdFinEquiv.symm i).2)) (fun p : Fin m × Fin n => f p.2) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem frameRepeat_unitRows {n k : ℕ} {y : Fin n → Fin k → ℝ} (hy : UnitRows y) (m : ℕ) :
    UnitRows (frameRepeat y m) := by
  intro i
  exact hy ((finProdFinEquiv.symm i).2)

theorem frameRepeat_meanzero {n k : ℕ} {y : Fin n → Fin k → ℝ} (hy : Frame y) (m : ℕ) :
    ∀ p, ∑ i : Fin (m * n), frameRepeat y m i p = 0 := by
  intro p
  have h : ∑ i : Fin (m * n), frameRepeat y m i p = (m : ℝ) * ∑ j, y j p :=
    sum_frameRepeat m (fun j => y j p)
  rw [h, hy.meanzero p, mul_zero]

theorem frameRepeat_tight {n k : ℕ} {y : Fin n → Fin k → ℝ} (hy : Frame y) (m : ℕ) :
    ∀ p q : Fin k, ∑ i : Fin (m * n), frameRepeat y m i p * frameRepeat y m i q
      = if p = q then ((m * n : ℕ) : ℝ) / (k : ℝ) else 0 := by
  intro p q
  have h : ∑ i : Fin (m * n), frameRepeat y m i p * frameRepeat y m i q
      = (m : ℝ) * ∑ j, y j p * y j q :=
    sum_frameRepeat m (fun j => y j p * y j q)
  rw [h, hy.tight p q]
  by_cases hpq : p = q
  · subst hpq
    simp only [if_pos rfl]
    push_cast
    field_simp
  · simp only [if_neg hpq, mul_zero]

theorem frameRepeat_frame {n k : ℕ} {y : Fin n → Fin k → ℝ} (hy : Frame y) (m : ℕ) :
    Frame (frameRepeat y m) :=
  ⟨frameRepeat_unitRows hy.unit m, frameRepeat_meanzero hy m, frameRepeat_tight hy m⟩

theorem frameRepeat_third {n k : ℕ} {y : Fin n → Fin k → ℝ} (h3 : ThirdMoment y) (m : ℕ) :
    ThirdMoment (frameRepeat y m) := by
  intro p q l
  have h : ∑ i : Fin (m * n),
        frameRepeat y m i p * frameRepeat y m i q * frameRepeat y m i l
      = (m : ℝ) * ∑ j, y j p * y j q * y j l :=
    sum_frameRepeat m (fun j => y j p * y j q * y j l)
  rw [h, h3 p q l, mul_zero]

theorem frameRepeat_fourth {n k : ℕ} {y : Fin n → Fin k → ℝ} (h4 : FourthMoment y) (m : ℕ) :
    FourthMoment (frameRepeat y m) := by
  intro p q l mm
  have h : ∑ i : Fin (m * n),
        frameRepeat y m i p * frameRepeat y m i q * frameRepeat y m i l
          * frameRepeat y m i mm
      = (m : ℝ) * ∑ j, y j p * y j q * y j l * y j mm :=
    sum_frameRepeat m (fun j => y j p * y j q * y j l * y j mm)
  rw [h, h4 p q l mm, ← mul_assoc]
  congr 1
  push_cast
  field_simp

end SDPFormal.Audit11
