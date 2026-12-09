/-
The perturbed cost `Q_ε = Q_a + ε · Σ_{l<m} u_l u_lᵀ` of paper Section 6, with the structural
facts that do not depend on the rank count or on the SDP value:

 * positive semidefiniteness (quadratic-form form, matching the project's conventions);
 * `Q_ε · Y = Y`, hence the multiplier is `D = I` and `F_{Q_ε}(Y) = n`;
 * symmetry of the perturbation.

These are prerequisites for the rank count and for the SDP value of `Q_ε`.
-/
import Audit11.HighRank.OrthoVec
import Audit11.HighRank.HighRank

/-!
Module `Audit11.HighRank.Qeps`: Perturbed cost Q_ε.

See `Audit11/HighRank/README.md` for the group layout.
-/

open Finset

noncomputable section

namespace SDPFormal.Audit11

/-- The perturbed cost of Theorem 6.2. -/
noncomputable def Qeps {n k m : ℕ} (y : Fin n → Fin k → ℝ) (a ε : ℝ)
    (u : Fin m → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => Qa y a i j + ε * rankOneSum u i j

@[simp]
lemma Qeps_apply {n k m : ℕ} (y : Fin n → Fin k → ℝ) (a ε : ℝ) (u : Fin m → Fin n → ℝ)
    (i j : Fin n) : Qeps y a ε u i j = Qa y a i j + ε * rankOneSum u i j := rfl

lemma rankOneSum_symm {n m : ℕ} (u : Fin m → Fin n → ℝ) (i j : Fin n) :
    rankOneSum u i j = rankOneSum u j i := by
  simp only [rankOneSum]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma Qeps_symm {n k m : ℕ} {y : Fin n → Fin k → ℝ} (hfr : Frame y) (a ε : ℝ)
    (u : Fin m → Fin n → ℝ) (i j : Fin n) : Qeps y a ε u i j = Qeps y a ε u j i := by
  simp only [Qeps, Qa, gram, rankOneSum]
  have h1 : ∀ p : Fin k, y i p * y j p = y j p * y i p := fun p => by ring
  have h2 : ∀ l : Fin m, u l i * u l j = u l j * u l i := fun l => by ring
  simp only [h1, h2]

/-- The quadratic form of the perturbation is a sum of squares. -/
lemma rankOneSum_quad_eq {n m : ℕ} (u : Fin m → Fin n → ℝ) (v : Fin n → ℝ) :
    (∑ i, ∑ j, v i * rankOneSum u i j * v j) = ∑ l, (∑ i, u l i * v i) ^ 2 := by
  have h1 : ∀ i j, v i * rankOneSum u i j * v j
      = ∑ l, (u l i * v i) * (u l j * v j) := by
    intro i j
    simp only [rankOneSum]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  calc (∑ i, ∑ j, v i * rankOneSum u i j * v j)
      = ∑ i, ∑ j, ∑ l, (u l i * v i) * (u l j * v j) := by simp only [h1]
    _ = ∑ i, ∑ l, ∑ j, (u l i * v i) * (u l j * v j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ j, (u l i * v i) * (u l j * v j) := Finset.sum_comm
    _ = ∑ l, (∑ i, u l i * v i) ^ 2 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [pow_two, ← Fintype.sum_mul_sum (fun i : Fin n => u l i * v i)
          (fun j : Fin n => u l j * v j)]

lemma rankOneSum_quad_nonneg {n m : ℕ} (u : Fin m → Fin n → ℝ) (v : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * rankOneSum u i j * v j := by
  rw [rankOneSum_quad_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem Qeps_quad_nonneg {n k m : ℕ} (y : Fin n → Fin k → ℝ) (a ε : ℝ) (ha : 0 < a)
    (hε : 0 ≤ ε) (hn : 0 < n) (u : Fin m → Fin n → ℝ) (v : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * Qeps y a ε u i j * v j := by
  have hsplit : ∀ i j : Fin n, v i * Qeps y a ε u i j * v j
      = v i * Qa y a i j * v j + ε * (v i * rankOneSum u i j * v j) := by
    intro i j; simp only [Qeps]; ring
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := Qa_psd y a ha hn v
  have h2 := rankOneSum_quad_nonneg u v
  nlinarith [mul_nonneg hε h2]

/-- The perturbation annihilates `Y`, so the multiplier and the value are unchanged. -/
theorem Qeps_mul {n k m : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y) (a ε : ℝ)
    (hk : 0 < k) (hn : 0 < n) (u : Fin m → Fin n → ℝ)
    (huy : ∀ l p, ∑ i, u l i * y i p = 0) (i : Fin n) (q : Fin k) :
    ∑ j, Qeps y a ε u i j * y j q = y i q := by
  have hsplit : ∀ j : Fin n, Qeps y a ε u i j * y j q
      = Qa y a i j * y j q + ε * (rankOneSum u i j * y j q) := by
    intro j; simp only [Qeps]; ring
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hB : ∑ j, rankOneSum u i j * y j q = 0 := by
    have hexp : ∀ j, rankOneSum u i j * y j q = ∑ l, u l i * (u l j * y j q) := by
      intro j
      simp only [rankOneSum]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [hexp]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun l _ => by rw [← Finset.mul_sum, huy l q, mul_zero]
  rw [hB, mul_zero, add_zero, Qa_mul y hfr a hk hn i q]

theorem dval_Qeps {n k m : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y) (a ε : ℝ)
    (hk : 0 < k) (hn : 0 < n) (u : Fin m → Fin n → ℝ)
    (huy : ∀ l p, ∑ i, u l i * y i p = 0) (i : Fin n) : dval (Qeps y a ε u) y i = 1 := by
  have hrow : ∀ p : Fin k, QYrow (Qeps y a ε u) y i p = y i p := by
    intro p
    simp only [QYrow]
    exact Qeps_mul y hfr a ε hk hn u huy i p
  have h : dval (Qeps y a ε u) y i = ∑ p, (y i p) ^ 2 := by
    simp only [dval, hrow, sq]
  rw [h]
  exact hfr.unit i

theorem Fval_Qeps {n k m : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y) (a ε : ℝ)
    (hk : 0 < k) (hn : 0 < n) (u : Fin m → Fin n → ℝ)
    (huy : ∀ l p, ∑ i, u l i * y i p = 0) : Fval (Qeps y a ε u) y = (n : ℝ) := by
  have h : Fval (Qeps y a ε u) y = ∑ i, dval (Qeps y a ε u) y i :=
    (trace_D_eq_F (Qeps y a ε u) y).symm
  rw [h]
  simp only [dval_Qeps y hfr a ε hk hn u huy]
  simp

end SDPFormal.Audit11
