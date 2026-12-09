import Audit11.Foundation.Statements

/-!
Module `Audit11.Rounding.ComplexPhase`: Complex-phase construction.

See `Audit11/Rounding/README.md` for the group layout.
-/

open Finset
open scoped ComplexOrder
namespace Paper11
noncomputable section
variable {n k : ℕ}

def phaseDirection (y : CM n k) : CM n k := Complex.I • y

theorem complex_trace_multiplier (q : CM n n) (y : CM n k) : (∑ i, dC q y i) = FC q y := by
  unfold FC dC
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_assoc,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact mul_comm _ _

theorem phase_unit_rows (y : CM n k) (hy : unitC y) : unitC (phaseDirection y) := by
  intro i
  simpa [phaseDirection,Complex.normSq_mul] using hy i

theorem phase_is_tangent (y : CM n k) :
    ∀ i, (∑ j, phaseDirection y i j * star (y i j)).re = 0 := by
  intro i
  simp only [phaseDirection,Matrix.smul_apply,smul_eq_mul,Complex.re_sum]
  apply Finset.sum_eq_zero
  intro j _
  simp [mul_assoc,Complex.mul_conj,Complex.mul_re]

theorem phase_value (q : CM n n) (y : CM n k) :
    FC q (phaseDirection y) = FC q y := by
  unfold FC phaseDirection
  have starI : star Complex.I = -Complex.I := Complex.conj_I
  simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    starI,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

theorem phase_rayleigh_zero (q : CM n n) (y : CM n k) (hy : unitC y) :
    2*(FC q (phaseDirection y)-∑ i, dC q y i * ∑ j, Complex.normSq (phaseDirection y i j))=0 := by
  have hu (i : Fin n) : (∑ j, Complex.normSq (phaseDirection y i j))=1 := phase_unit_rows y hy i
  simp [hu,phase_value,complex_trace_multiplier]

theorem complex_tolerance_nonnegative (hn : 0<n) (q : CM n n) (y : CM n k) (hy : unitC y)
    (τ : ℝ) (hc : concaveC q y τ) : 0≤τ := by
  have h := hc (phaseDirection y) (phase_is_tangent y)
  have hu (i : Fin n) : (∑ j, Complex.normSq (phaseDirection y i j))=1 := phase_unit_rows y hy i
  rw [phase_rayleigh_zero q y hy] at h
  simp only [hu,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  exact nonneg_of_mul_nonneg_left h (by exact_mod_cast hn)

#print axioms phase_rayleigh_zero
#print axioms complex_tolerance_nonnegative
end
end Paper11
