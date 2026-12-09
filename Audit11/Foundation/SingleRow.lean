import SDPFormal.Rank.RankThreshold

/-!
Module `Audit11.Foundation.SingleRow`: Single-row matrix example.

See `Audit11/Foundation/README.md` for the group layout.
-/
open Finset
namespace SDPFormal.Audit11
variable {n k : ℕ}

/-- Single-row tangent test for the full real Hessian, at arbitrary tolerance. -/
theorem single_row (Q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ)
    (hy : UnitRows y) (hk : 2 ≤ k) (τ : ℝ) (hconc : TauConcave Q y τ) (i : Fin n) :
    Q i i - τ/2 ≤ dval Q y i := by
  classical
  obtain ⟨a, ha⟩ := exists_sq_lt_one (fun p => y i p) (hy i) hk
  set w : Fin k → ℝ := fun p => (if p = a then (1 : ℝ) else 0) - y i a * y i p with hw
  have hwa : w a = 1 - (y i a) ^ 2 := by simp only [hw]; simp; ring
  have hwapos : 0 < w a := by rw [hwa]; linarith
  have horth : ∑ p, y i p * w p = 0 := by
    have hpt : ∀ p, y i p * w p
        = y i p * (if p = a then (1 : ℝ) else 0) - y i a * (y i p) ^ 2 := by
      intro p; simp only [hw]; ring
    simp only [hpt, Finset.sum_sub_distrib]
    have h1 : ∑ p, y i p * (if p = a then (1 : ℝ) else 0) = y i a := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [if_neg hb]
      · intro haa; exact absurd (Finset.mem_univ a) haa
    have h2 : ∑ p, y i a * (y i p) ^ 2 = y i a := by
      rw [← Finset.mul_sum, hy i, mul_one]
    rw [h1, h2, sub_self]
  set V : Fin n → Fin k → ℝ := fun i' p => if i' = i then w p else 0 with hV
  have hVi : ∀ p, V i p = w p := by intro p; simp [hV]
  have hVne : ∀ b p, b ≠ i → V b p = 0 := by intro b p hb; simp [hV, hb]
  have hVtan : IsTangent y V := by
    intro i'
    by_cases hi' : i' = i
    · rw [hi']
      rw [show (∑ p, y i p * V i p) = ∑ p, y i p * w p from
            Finset.sum_congr rfl fun p _ => by rw [hVi p]]
      exact horth
    · have hpt : ∀ p, y i' p * V i' p = 0 := by
        intro p; rw [hVne i' p hi', mul_zero]
      simp only [hpt, Finset.sum_const_zero]
  have hSpos : 0 < ∑ p, (w p) ^ 2 := by
    apply Finset.sum_pos'
    · intro p _; positivity
    · exact ⟨a, Finset.mem_univ a, pow_pos hwapos 2⟩
  have hinnerj : ∀ i' p, ∑ j, Q i' j * V j p = Q i' i * w p := by
    intro i' p
    rw [Finset.sum_eq_single i]
    · rw [hVi p]
    · intro b _ hb; rw [hVne b p hb, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hterm1 : ∑ i', ∑ p, V i' p * (∑ j, Q i' j * V j p)
      = Q i i * ∑ p, (w p) ^ 2 := by
    simp only [hinnerj]
    rw [Finset.sum_eq_single i]
    · have hp : ∀ p, V i p * (Q i i * w p) = Q i i * (w p) ^ 2 := by
        intro p; rw [hVi p]; ring
      simp only [hp, ← Finset.mul_sum]
    · intro b _ hb
      have hp : ∀ p, V b p * (Q b i * w p) = 0 := by
        intro p; rw [hVne b p hb, zero_mul]
      simp only [hp, Finset.sum_const_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hterm2 : ∑ i', dval Q y i' * ∑ p, (V i' p) ^ 2
      = dval Q y i * ∑ p, (w p) ^ 2 := by
    rw [Finset.sum_eq_single i]
    · have hp : ∀ p, (V i p) ^ 2 = (w p) ^ 2 := by
        intro p; rw [hVi p]
      simp only [hp]
    · intro b _ hb
      have hp : ∀ p, (V b p) ^ 2 = 0 := by
        intro p; rw [hVne b p hb]; ring
      simp only [hp, Finset.sum_const_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hhess : hessForm Q y V = (Q i i - dval Q y i) * ∑ p, (w p) ^ 2 := by
    simp only [hessForm]; rw [hterm1, hterm2]; ring
  have size : (∑ b, ∑ p, (V b p)^2) = ∑ p, (w p)^2 := by
    simp [hV]
  have hle := hconc V hVtan
  rw [hhess, size] at hle
  exact sub_nonpos.mp (by
    by_contra! h
    nlinarith [mul_pos h hSpos])

#print axioms single_row
end SDPFormal.Audit11
