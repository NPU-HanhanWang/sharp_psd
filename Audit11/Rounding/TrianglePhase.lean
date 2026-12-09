import Audit11.Rounding.Circle
import Audit11.Rounding.Triangle

/-!
Module `Audit11.Rounding.TrianglePhase`: Triangle phase example.

See `Audit11/Rounding/README.md` for the group layout.
-/

open Finset SDPFormal MeasureTheory
noncomputable section

namespace Paper11.Triangle

def angles : Fin 3 → ℝ := ![0, 2*Real.pi/3, -2*Real.pi/3]

private def avg (a b : ℝ) :=
  (1/(2*Real.pi)) * ∫ φ in (0:ℝ)..(2*Real.pi), sgncos (a-φ) * sgncos (b-φ)

private theorem avg_short (a b : ℝ) (h : |a-b| ≤ Real.pi) :
    avg a b = 1 - 2*|a-b|/Real.pi := by
  unfold avg
  rw [SDPFormal.Audit11.pair_all]
  exact fourier_eq_triangle (a-b) h

private theorem avg_add_period (a b : ℝ) : avg a (b + 2*Real.pi) = avg a b := by
  have h (φ : ℝ) : sgncos (b + 2*Real.pi - φ) = sgncos (b-φ) := by
    rw [show b+2*Real.pi-φ = (b-φ)+2*Real.pi by ring]
    simp [sgncos, Real.cos_add_two_pi]
  simp only [avg, h]

private theorem avg_symm (a b : ℝ) : avg a b = avg b a := by
  simp only [avg, mul_comm (sgncos (a - _)) (sgncos (b - _))]

private theorem avg_diag (a : ℝ) : avg a a = 1 := by
  rw [avg_short a a (by simp [Real.pi_pos.le])]
  simp

private theorem avg_at_2pi3 (a b : ℝ) (h : |a-b| = 2*Real.pi/3) : avg a b = -1/3 := by
  rw [avg_short a b (by rw [h]; linarith [Real.pi_pos]), h]
  field_simp [Real.pi_ne_zero]
  norm_num

set_option maxHeartbeats 600000 in
private theorem avg_offdiag (i j : Fin 3) (hij : i ≠ j) :
    avg (angles i) (angles j) = -1/3 := by
  have hp := Real.pi_pos
  have hp' : 0 ≤ 2*Real.pi/3 := by linarith
  have h01 : avg (angles 0) (angles 1) = -1/3 := by
    apply avg_at_2pi3
    simp [angles, abs_of_nonneg hp']
  have h02 : avg (angles 0) (angles 2) = -1/3 := by
    apply avg_at_2pi3
    norm_num [angles]
    rw [show -(2 * Real.pi) / 3 = -(2 * Real.pi / 3) by ring, abs_neg, abs_of_nonneg hp']
  have h12 : avg (angles 1) (angles 2) = -1/3 := by
    rw [← avg_add_period (angles 1) (angles 2)]
    apply avg_at_2pi3
    norm_num [angles]
    rw [show 2*Real.pi/3 - (-(2*Real.pi)/3 + 2*Real.pi) = -(2*Real.pi/3) by ring,
      abs_neg, abs_of_nonneg hp']
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h01
  · exact h02
  · exact (avg_symm (angles 1) (angles 0)).trans h01
  · exact (hij rfl).elim
  · exact h12
  · exact (avg_symm (angles 2) (angles 0)).trans h02
  · exact (avg_symm (angles 2) (angles 1)).trans h12
  · exact (hij rfl).elim

theorem triangle_angles : circleRow angles = Y := by
  ext i p
  have hsin : Real.sin (2*Real.pi/3) = Real.sqrt 3/2 := by
    rw [show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos : Real.cos (2*Real.pi/3) = -(1/2) := by
    rw [show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  fin_cases i <;> fin_cases p <;> simp [circleRow, angles, Y, hsin, hcos, neg_div]

/-- Uniform phase yields the same expectation for every quadratic payoff as the three
equally weighted cuts. For three signs these payoffs and the constant span all
functions on cuts modulo the global sign. -/
theorem hyperplane_mixture (q : M) :
    (1/(2*Real.pi)) * ∫ φ in (0:ℝ)..(2*Real.pi), cutVal q angles φ =
      (signVal q ![-1,1,1] + signVal q ![1,-1,1] + signVal q ![1,1,-1]) / 3 := by
  rw [cutVal_integral_eq]
  simp only [Finset.mul_sum]
  have hentry (i j : Fin 3) :
      (1 / (2 * Real.pi)) * (q i j * ∫ φ in (0:ℝ)..(2 * Real.pi),
        sgncos (angles i - φ) * sgncos (angles j - φ)) =
      q i j * (if i=j then 1 else -1/3) := by
    rw [mul_left_comm]
    change q i j * avg (angles i) (angles j) = _
    by_cases h : i=j
    · subst j
      simp [avg_diag]
    · simp [h, avg_offdiag i j h]
  simp only [hentry, signVal, Fin.sum_univ_three]
  norm_num
  ring

end Paper11.Triangle
