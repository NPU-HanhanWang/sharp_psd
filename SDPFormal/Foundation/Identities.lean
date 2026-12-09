/-
论文中反复引用的两个恒等式，均已完整证明。

* `trace_D_eq_F`：`tr D = F_Q(Y)`。这是 §3 对偶证书论证的起点
  （"At a stationary point, ... and tr D = F_Q(Y)"）。
* `arith_coeff`：`(k−2) + 1/k = (k−1)²/k`。这是 Theorem 2.2 证明中
  合并系数用的那一步（"use k−2+1/k = (k−1)²/k"）。
-/
import SDPFormal.Foundation.Basic

/-!
Module `SDPFormal.Foundation.Identities`: Two recurring matrix identities used throughout the paper.

See `SDPFormal/Foundation/README.md` for the group layout.
-/

open Finset

namespace SDPFormal

variable {n k : ℕ}

/-- `tr D = F_Q(Y)`，即 `∑ᵢ dᵢ = ∑ᵢⱼ Qᵢⱼ Sᵢⱼ`。
注意：此恒等式对任意 `Y` 成立，不需要驻点条件。 -/
theorem trace_D_eq_F (Q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ) :
    ∑ i, dval Q y i = ∑ i, ∑ j, Q i j * gram y i j := by
  classical
  have h1 : ∀ i : Fin n, ∑ p, y i p * (∑ j, Q i j * y j p)
      = ∑ j, ∑ p, Q i j * (y i p * y j p) := by
    intro i
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [dval, QYrow, h1, gram]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

/-- 系数恒等式 `(k−2) + 1/k = (k−1)²/k`（`k ≥ 1`，实数意义下）。 -/
theorem arith_coeff (k : ℕ) (hk : 0 < k) :
    ((k : ℝ) - 2) + (k : ℝ)⁻¹ = ((k : ℝ) - 1) ^ 2 / k := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp
  ring

end SDPFormal
