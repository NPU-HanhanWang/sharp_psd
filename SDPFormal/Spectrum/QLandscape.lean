/-
`Q_a` 的几何结构：`S = YYᵀ` 满足 `S² = (n/k)S`，故 `Q_1 = (1/n)J + (k/n)S` 是正交投影。

这些恒等式是 Theorem 4.5 的"缺陷分解"的基础：
  `F_{Q_a}(U) = n + ((a−1)/n)‖ΣᵢUᵢ‖² − ‖U − Q_1U‖²`。
-/
import SDPFormal.Foundation.Basic
import SDPFormal.Frames.FourThree

/-!
Module `SDPFormal.Spectrum.QLandscape`: Geometry of Q_a and its orthogonal projector decomposition.

See `SDPFormal/Spectrum/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

/-- 一条 δ 求值的通用小引理：`∑ q, f q * (if p = q then c else 0) = f p * c`。 -/
private theorem sum_delta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι) (f : ι → ℝ) (c : ℝ) :
    ∑ q, f q * (if p = q then c else 0) = f p * c := by
  have h : ∀ q : ι, f q * (if p = q then c else 0) = if p = q then f q * c else 0 := by
    intro q; by_cases hq : p = q <;> simp [hq]
  simp only [h]
  rw [Finset.sum_ite_eq]
  simp

/-- `S² = (n/k)·S`：由紧框架条件直接得到。 -/
theorem gram_sq (y : Fin n → Fin k → ℝ) (hfr : Frame y) (i j : Fin n) :
    ∑ l, gram y i l * gram y l j = (n : ℝ) / (k : ℝ) * gram y i j := by
  classical
  -- 展开成四重和
  have hexp : ∑ l, gram y i l * gram y l j
      = ∑ p, ∑ q, (y i p * y j q) * (∑ l, y l p * y l q) := by
    have hpt : ∀ l : Fin n, gram y i l * gram y l j
        = ∑ p, ∑ q, (y i p * y j q) * (y l p * y l q) := by
      intro l
      simp only [gram]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    simp only [hpt]
    -- ∑ l ∑ p ∑ q → ∑ p ∑ q ∑ l
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
  rw [hexp]
  -- 代入紧框架
  have hsub : ∀ p q : Fin k, (y i p * y j q) * (∑ l, y l p * y l q)
      = (y i p * y j q) * (if p = q then (n : ℝ) / (k : ℝ) else 0) := by
    intro p q; rw [hfr.tight p q]
  simp only [hsub]
  -- δ 收缩
  have hdiag : ∀ p : Fin k,
      (∑ q : Fin k, (y i p * y j q) * (if p = q then (n : ℝ) / (k : ℝ) else 0))
      = (n : ℝ) / (k : ℝ) * (y i p * y j p) := by
    intro p
    have h1 : (∑ q : Fin k, (y i p * y j q) * (if p = q then (n : ℝ) / (k : ℝ) else 0))
        = (y i p * y j p) * ((n : ℝ) / (k : ℝ)) :=
      sum_delta p (fun q => y i p * y j q) ((n : ℝ) / (k : ℝ))
    rw [h1]; ring
  simp only [hdiag]
  rw [← Finset.mul_sum]
  rfl

/-- `∑ⱼ Sᵢⱼ = 0`（每行的和为零）。 -/
theorem gram_mul_one (y : Fin n → Fin k → ℝ) (hfr : Frame y) (i : Fin n) :
    ∑ j, gram y i j * 1 = 0 := by
  classical
  simp only [gram, mul_one]
  rw [Finset.sum_comm]
  have h3 : ∀ p : Fin k, (∑ j : Fin n, y i p * y j p) = 0 := by
    intro p
    rw [← Finset.mul_sum, hfr.meanzero p, mul_zero]
  simp only [h3, Finset.sum_const_zero]

/-- `∑ᵢ (S ⬝ᵥ v)ᵢ = 0`：`range S` 中向量之和为零。 -/
theorem gram_sum_zero (y : Fin n → Fin k → ℝ) (hfr : Frame y) (v : Fin n → ℝ) :
    ∑ i, (∑ j, gram y i j * v j) = 0 := by
  classical
  rw [Finset.sum_comm]
  have h : ∀ j : Fin n, (∑ i, gram y i j) = 0 := by
    intro j
    simp only [gram]
    rw [Finset.sum_comm]
    have h3 : ∀ p : Fin k, (∑ i : Fin n, y i p * y j p) = 0 := by
      intro p
      rw [← Finset.sum_mul, hfr.meanzero p, zero_mul]
    simp only [h3, Finset.sum_const_zero]
  have h2 : ∀ j : Fin n, (∑ i : Fin n, gram y i j * v j) = 0 := by
    intro j
    rw [← Finset.sum_mul, h j, zero_mul]
  simp only [h2, Finset.sum_const_zero]

end SDPFormal
