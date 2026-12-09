/-
**Lemma 4.3 的 PSD 断言**：`Q_a` 半正定。

论文：`Q_a = (a/n)eeᵀ + (k/n)S` 是 PSD（且秩 `k+1`）。
本文件证明 PSD 部分。

关键：二次型是两个平方和
  `vᵀQ_a v = (a/n)(∑ᵢvᵢ)² + (k/n)∑_p (∑ᵢ vᵢ yᵢp)²`
-/
import SDPFormal.Foundation.Basic
import SDPFormal.Frames.FourThree

/-!
Module `SDPFormal.Frames.QaPsd`: Positive semidefiniteness of Q_a.

See `SDPFormal/Frames/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

/-- `vᵀ S v = ∑_p (∑ᵢ vᵢ yᵢp)²`，其中 `S = YYᵀ`。 -/
theorem quad_gram_eq (y : Fin n → Fin k → ℝ) (v : Fin n → ℝ) :
    ∑ i, ∑ j, v i * gram y i j * v j = ∑ p, (∑ i, v i * y i p) ^ 2 := by
  classical
  have hpt : ∀ i j : Fin n, v i * gram y i j * v j
      = ∑ p, (v i * y i p) * (y j p * v j) := by
    intro i j
    simp only [gram]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  simp only [hpt]
  rw [sum_swap3 (α := Fin n) (β := Fin n) (γ := Fin k)
    (F := fun i j p => (v i * y i p) * (y j p * v j))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **`Q_a` 半正定**（`a > 0`，`n > 0`）。 -/
theorem Qa_psd (y : Fin n → Fin k → ℝ) (a : ℝ) (ha : 0 < a) (hn : 0 < n) :
    ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * Qa y a i j * v j := by
  classical
  intro v
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hpt : ∀ i j : Fin n, v i * Qa y a i j * v j
      = a / (n : ℝ) * (v i * v j) + (k : ℝ) / (n : ℝ) * (v i * gram y i j * v j) := by
    intro i j
    simp only [Qa]; ring
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [quad_gram_eq]
  rw [← Finset.sum_mul]
  have h2 : (0 : ℝ) ≤ (∑ i, v i) * (∑ i, v i) := mul_self_nonneg _
  have h3 : (0 : ℝ) ≤ ∑ p : Fin k, (∑ i, v i * y i p) ^ 2 :=
    Finset.sum_nonneg fun p _ => sq_nonneg _
  have h4 : (0 : ℝ) ≤ a / (n : ℝ) := div_nonneg (le_of_lt ha) (le_of_lt hn')
  have h5 : (0 : ℝ) ≤ (k : ℝ) / (n : ℝ) := div_nonneg hk' (le_of_lt hn')
  have hA : (0 : ℝ) ≤ a / (n : ℝ) * ((∑ i, v i) * (∑ i, v i)) := mul_nonneg h4 h2
  have hB : (0 : ℝ) ≤ (k : ℝ) / (n : ℝ) * (∑ p : Fin k, (∑ i, v i * y i p) ^ 2) :=
    mul_nonneg h5 h3
  nlinarith [hA, hB]

end SDPFormal
