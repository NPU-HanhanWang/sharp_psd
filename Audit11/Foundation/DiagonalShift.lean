import Audit11.Foundation.Core

/-!
Module `Audit11.Foundation.DiagonalShift`: PSD-preserving diagonal shift bound.

See `Audit11/Foundation/README.md` for the group layout.
-/

open Finset
namespace SDPFormal

variable {n k : ℕ}

theorem frobSq_sub_diagonal (Q X : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (hX : ∀ i, X i i = 1) :
    frobSq (Q - Matrix.diagonal b) X = frobSq Q X - ∑ i, b i := by
  classical
  simp [frobSq, Matrix.sub_apply, Matrix.diagonal_apply, sub_mul, Finset.sum_sub_distrib, hX]

theorem fval_sub_diagonal (Q : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (y : Fin n → Fin k → ℝ) (hy : UnitRows y) :
    Fval (Q - Matrix.diagonal b) y = Fval Q y - ∑ i, b i :=
  frobSq_sub_diagonal Q (gram y) b (gram_elliptope y hy).2

theorem qyrow_sub_diagonal (Q : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (y : Fin n → Fin k → ℝ) (i : Fin n) (p : Fin k) :
    QYrow (Q - Matrix.diagonal b) y i p = QYrow Q y i p - b i * y i p := by
  classical
  simp [QYrow, Matrix.sub_apply, Matrix.diagonal_apply, sub_mul, Finset.sum_sub_distrib]

theorem dval_sub_diagonal (Q : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (y : Fin n → Fin k → ℝ) (hy : UnitRows y) (i : Fin n) :
    dval (Q - Matrix.diagonal b) y i = dval Q y i - b i := by
  unfold dval
  simp only [qyrow_sub_diagonal, mul_sub, Finset.sum_sub_distrib]
  have hterm (p : Fin k) : y i p * (b i * y i p) = b i * (y i p) ^ 2 := by ring
  simp only [hterm, ← Finset.mul_sum, hy i, mul_one]

theorem gradient_residual_sub_diagonal (Q : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (y : Fin n → Fin k → ℝ) (hy : UnitRows y) (i : Fin n) (p : Fin k) :
    QYrow (Q - Matrix.diagonal b) y i p - dval (Q - Matrix.diagonal b) y i * y i p =
      QYrow Q y i p - dval Q y i * y i p := by
  rw [qyrow_sub_diagonal, dval_sub_diagonal Q b y hy]
  ring

theorem hessForm_sub_diagonal (Q : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (y V : Fin n → Fin k → ℝ) (hy : UnitRows y) :
    hessForm (Q - Matrix.diagonal b) y V = hessForm Q y V := by
  change (∑ i, ∑ p, V i p * QYrow (Q - Matrix.diagonal b) V i p) -
    (∑ i, dval (Q - Matrix.diagonal b) y i * ∑ p, (V i p)^2) = _
  simp only [hessForm, qyrow_sub_diagonal, dval_sub_diagonal Q b y hy,
    mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hterm (i : Fin n) (p : Fin k) : V i p * (b i * V i p) = b i * (V i p) ^ 2 := by ring
  simp only [hterm, ← Finset.mul_sum]
  unfold QYrow
  ring

theorem sdp_sub_diagonal (Q : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    sdp (Q - Matrix.diagonal b) = sdp Q - ∑ i, b i := by
  let A := Q - Matrix.diagonal b
  have hA := Audit11.feasible_bounded A
  have hQ := Audit11.feasible_bounded Q
  have hab : ∀ X, Elliptope X → frobSq A X = frobSq Q X - ∑ i, b i :=
    fun X hX => frobSq_sub_diagonal Q X b hX.2
  have hle (C : Matrix (Fin n) (Fin n) ℝ) (hb : BddAbove {r | ∃ X, Elliptope X ∧ r = frobSq C X})
      (X : Matrix (Fin n) (Fin n) ℝ) (hX : Elliptope X) : frobSq C X ≤ sdp C :=
    le_csSup hb ⟨X, hX, rfl⟩
  have hnonempty (C : Matrix (Fin n) (Fin n) ℝ) :
      {r | ∃ X, Elliptope X ∧ r = frobSq C X}.Nonempty :=
    ⟨_, allOnes n, allOnes_elliptope n, rfl⟩
  apply le_antisymm
  · apply csSup_le (hnonempty A)
    rintro r ⟨X, hX, rfl⟩
    rw [hab X hX]
    exact sub_le_sub_right (hle Q hQ X hX) _
  · apply sub_le_iff_le_add.mpr
    apply csSup_le (hnonempty Q)
    rintro r ⟨X, hX, rfl⟩
    have h := hle A hA X hX
    rw [hab X hX] at h
    linarith

theorem diagonal_shift_curvature_bound (Q : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (hA : (Q - Matrix.diagonal b).PosSemidef)
    (y : Fin n → Fin k → ℝ) (hy : UnitRows y) (τ : ℝ) (hτ : 0 ≤ τ)
    (hk : 2 ≤ k) (hc : TauConcave Q y τ) :
    ((k : ℝ) - 1) / k * sdp Q + (∑ i, b i) / k - n * τ / 2 ≤ Fval Q y := by
  have hcA : TauConcave (Q - Matrix.diagonal b) y τ := by
    intro V hV
    rw [hessForm_sub_diagonal Q b y V hy]
    exact hc V hV
  have h := curvature_bound _ hA y hy τ hτ hk hcA
  rw [fval_sub_diagonal Q b y hy, sdp_sub_diagonal] at h
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  apply (le_of_mul_le_mul_right _ hkR)
  apply (mul_le_mul_iff_left₀ hkR).2 at h
  field_simp at h ⊢
  nlinarith

end SDPFormal
