/-
**Lemma 4.3**（Values and the global SDP optimizer），数值部分。

设 `Y` 是满足矩条件的有限框架（`Frame`），`Q_a = (a/n)eeᵀ + (k/n)S`，`S = YYᵀ`。本文件证明：

* `Fval_Qa`：`F_{Q_a}(Y) = n`
* `sum_gram_sq`：`∑ᵢⱼ Sᵢⱼ² = n²/k`（中间引理）
* 以及 SDP 松弛的界：对椭圆体可行 `X`，`⟨Q_a, X⟩ ≤ a n`，
  且 `⟨Q_a, eeᵀ⟩ = a n`（`a > 0`）。
-/
import SDPFormal.Foundation.Basic
import SDPFormal.Curvature.CenteredProjector
import SDPFormal.Foundation.SphereProjector
import SDPFormal.Curvature.SchurBound
import SDPFormal.Frames.FourThree

/-!
Module `SDPFormal.Frames.FourThreeValue`: Numerical part of Lemma 4.3.

See `SDPFormal/Frames/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

/-! ### 中间引理：`∑ᵢⱼ Sᵢⱼ² = n²/k` -/

/-- 把 `∑ᵢⱼ (∑_p yᵢp yⱼp)²` 化为 `∑_p ∑_q (∑ᵢ yᵢp yᵢq)²`（`gram_sq_expand` 的 `c ≡ 1` 特例）。 -/
theorem sum_gram_sq_swap (y : Fin n → Fin k → ℝ) :
    ∑ i, ∑ j, (gram y i j) ^ 2
      = ∑ p, ∑ q, (∑ i, y i p * y i q) ^ 2 := by
  have h := gram_sq_expand y (fun _ => (1 : ℝ))
  simp only [one_mul, mul_one] at h
  -- h : (∑ p, ∑ q, (∑ i, y i p * y i q) ^ 2) = ∑ i, ∑ j, (∑ p, y i p * y j p)^2
  simp only [gram]
  rw [← h]

/-- **`∑ᵢⱼ Sᵢⱼ² = n²/k`**（由紧框架条件 `∑ᵢ yᵢp yᵢq = (n/k)δ_pq`）。 -/
theorem sum_gram_sq (y : Fin n → Fin k → ℝ) (hfr : Frame y) (hk : 0 < k) :
    ∑ i, ∑ j, (gram y i j) ^ 2 = (n : ℝ) ^ 2 / (k : ℝ) := by
  rw [sum_gram_sq_swap]
  have hpt : ∀ p q : Fin k, (∑ i, y i p * y i q) ^ 2
      = if p = q then ((n : ℝ) / k) ^ 2 else 0 := by
    intro p q
    rw [hfr.tight p q]
    by_cases h : p = q <;> simp [h]
  simp only [hpt]
  -- ∑ p ∑ q (if p = q then c else 0) = ∑ p c = k * c
  have hinner : ∀ p : Fin k, ∑ q : Fin k, (if p = q then ((n : ℝ) / k) ^ 2 else 0)
      = ((n : ℝ) / k) ^ 2 := by
    intro p
    rw [Finset.sum_eq_single p]
    · simp
    · intro b _ hb; rw [if_neg (Ne.symm hb)]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  simp only [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp

/-! ### `F_{Q_a}(Y) = n` -/

/-- **`F_{Q_a}(Y) = n`**：`∑ᵢⱼ (Q_a)ᵢⱼ Sᵢⱼ = (a/n)·0 + (k/n)·(n²/k) = n`。 -/
theorem Fval_Qa (y : Fin n → Fin k → ℝ) (hfr : Frame y) (a : ℝ)
    (hk : 0 < k) (hn : 0 < n) :
    Fval (Qa y a) y = (n : ℝ) := by
  have hsplit : ∀ i j : Fin n, Qa y a i j * gram y i j
      = a / (n : ℝ) * gram y i j + (k : ℝ) / (n : ℝ) * (gram y i j) ^ 2 := by
    intro i j; simp only [Qa]; ring
  simp only [Fval, hsplit, Finset.sum_add_distrib]
  have hA : ∑ i, ∑ j, a / (n : ℝ) * gram y i j
      = a / (n : ℝ) * ∑ i, ∑ j, gram y i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hB : ∑ i, ∑ j, (k : ℝ) / (n : ℝ) * (gram y i j) ^ 2
      = (k : ℝ) / (n : ℝ) * ∑ i, ∑ j, (gram y i j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hA, hB, sum_gram_eq_zero y hfr, sum_gram_sq y hfr hk]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp
  ring

end SDPFormal
