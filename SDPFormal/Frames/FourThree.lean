/-
**Lemma 4.3**（Values and the global SDP optimizer），矩阵部分。

设 `Y` 是满足矩条件的有限框架：
  (i)  单位行：`∑_p yᵢp² = 1`
  (ii) 中心化：`∑ᵢ yᵢp = 0`
  (iii) 紧框架：`∑ᵢ yᵢp yᵢq = (n/k)δ_pq`
令 `Q_a = (a/n)eeᵀ + (k/n)S`，`S = YYᵀ`。则
  1. `Q_a Y = Y`（故 Y 是驻点）
  2. `dᵢ = 1`，即 `D = I`
-/
import SDPFormal.Foundation.Basic
import SDPFormal.Foundation.Identities
import SDPFormal.Curvature.SchurBound

/-!
Module `SDPFormal.Frames.FourThree`: Matrix part of Lemma 4.3.

See `SDPFormal/Frames/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

/-- 有限框架的矩条件（论文式 (3)(4) 的二阶部分）。 -/
structure Frame (y : Fin n → Fin k → ℝ) : Prop where
  unit : ∀ i, ∑ p, (y i p) ^ 2 = 1
  meanzero : ∀ p, ∑ i, y i p = 0
  tight : ∀ p q, ∑ i, y i p * y i q = if p = q then (n : ℝ) / k else 0

/-- `Q_a = (a/n)eeᵀ + (k/n)S`。 -/
noncomputable def Qa (y : Fin n → Fin k → ℝ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => a / (n : ℝ) + (k : ℝ) / (n : ℝ) * gram y i j

/-- 辅助：`∑_p f p * (if p = q then c else 0) = f q * c`。 -/
theorem sum_ite_mul_right {f : Fin k → ℝ} (c : ℝ) (q : Fin k) :
    ∑ p, f p * (if p = q then c else 0) = f q * c := by
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hq
    exact absurd (Finset.mem_univ q) hq

/-- `∑ᵢⱼ Sᵢⱼ = 0`（由中心化条件）。 -/
theorem sum_gram_eq_zero (y : Fin n → Fin k → ℝ) (hfr : Frame y) :
    ∑ i, ∑ j, gram y i j = 0 := by
  have hpt : ∀ i j : Fin n, gram y i j = ∑ p, y i p * y j p := fun i j => rfl
  simp only [hpt]
  rw [show (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin k, y i p * y j p)
        = ∑ i, ∑ p, ∑ j, y i p * y j p from
      Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ => ?_
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.mul_sum, hfr.meanzero p, mul_zero]

/-- **`Q_a Y = Y`**：`∑_j (Q_a)ᵢⱼ yⱼq = yᵢq`。 -/
theorem Qa_mul (y : Fin n → Fin k → ℝ) (hfr : Frame y) (a : ℝ)
    (hk : 0 < k) (hn : 0 < n) (i : Fin n) (q : Fin k) :
    ∑ j, Qa y a i j * y j q = y i q := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hpt : ∀ j : Fin n, Qa y a i j * y j q
      = a / (n : ℝ) * y j q + (k : ℝ) / (n : ℝ) * (gram y i j * y j q) := by
    intro j; simp only [Qa]; ring
  simp only [hpt, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hfr.meanzero q, mul_zero, zero_add]
  have hcore : ∑ j, gram y i j * y j q = (n : ℝ) / k * y i q := by
    have hpt2 : ∀ j : Fin n, gram y i j * y j q
        = ∑ p, y i p * (y j p * y j q) := by
      intro j
      rw [show gram y i j = ∑ p, y i p * y j p from rfl, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [hpt2]
    rw [Finset.sum_comm]
    have h3 : ∀ p : Fin k, ∑ j : Fin n, y i p * (y j p * y j q)
        = y i p * (if p = q then (n : ℝ) / k else 0) := by
      intro p
      rw [← Finset.mul_sum]
      congr 1
      exact hfr.tight p q
    simp only [h3]
    rw [sum_ite_mul_right]
    ring
  rw [hcore]
  have hcancel : (k : ℝ) / n * ((n : ℝ) / k) = 1 := by
    field_simp
  rw [← mul_assoc, hcancel, one_mul]

/-- **`dᵢ = 1`**（从而 `D = I`）。 -/
theorem dval_Qa (y : Fin n → Fin k → ℝ) (hfr : Frame y) (a : ℝ)
    (hk : 0 < k) (hn : 0 < n) (i : Fin n) :
    dval (Qa y a) y i = 1 := by
  have hstep : ∀ p : Fin k, y i p * (QYrow (Qa y a) y i p) = (y i p) ^ 2 := by
    intro p
    simp only [QYrow]
    rw [Qa_mul y hfr a hk hn i p]
    ring
  unfold dval
  exact (Finset.sum_congr rfl fun p _ => hstep p).trans (hfr.unit i)

end SDPFormal
