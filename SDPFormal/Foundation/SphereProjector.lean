/-
投影算子 `P_i = I − y_i y_iᵀ` 的基本恒等式。

这些是 Theorem 2.2 证明中式 (5)(6) 的代数前提：
  ∑_{ℓ,p} ‖V^{ℓp}‖²_F = n(k−1)               ← 需要 ∑_p (1 − y_ip²) = k−1
  ∑_{ℓ,p} (v_i^{ℓp})ᵀ v_j^{ℓp} = X_ij(k−2+S_ij²)   ← 需要 tr(P_iP_j) = k−2+S_ij²
-/
import SDPFormal.Foundation.Basic

/-!
Module `SDPFormal.Foundation.SphereProjector`: Basic identities for the projector P_i = I - y_i y_iᵀ.

See `SDPFormal/Foundation/README.md` for the group layout.
-/

open Finset

namespace SDPFormal

variable {n k : ℕ}

/-- `P_i` 的 `(p,q)` 元：`Pᵢ = I − yᵢyᵢᵀ`。 -/
noncomputable def Proj (y : Fin n → Fin k → ℝ) (i : Fin n) (p q : Fin k) : ℝ :=
  (if p = q then (1 : ℝ) else 0) - y i p * y i q

/-! ### Kronecker δ 的求和辅助引理 -/

/-- `∑_q δ_pq · f q = f p`。 -/
theorem sum_ite_mul {f : Fin k → ℝ} (p : Fin k) :
    ∑ q, (if p = q then (1 : ℝ) else 0) * f q = f p := by
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb
    have h : ¬ (p = b) := fun hh => hb hh.symm
    simp [h]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

/-- `∑_q δ_pq = 1`。 -/
theorem sum_ite_self (p : Fin k) :
    ∑ q : Fin k, (if p = q then (1 : ℝ) else 0) = 1 := by
  simpa using sum_ite_mul (f := fun _ => (1 : ℝ)) p

/-- `∑_q δ_pq · δ_pq = 1`。 -/
theorem sum_ite_sq (p : Fin k) :
    ∑ q : Fin k, (if p = q then (1 : ℝ) else 0) * (if p = q then (1 : ℝ) else 0) = 1 := by
  simpa using sum_ite_mul (f := fun q => (if p = q then (1 : ℝ) else 0)) p

/-! ### 主引理 -/

/-- **`P_i` 第 `p` 行范数平方**：`∑_q (P_i)²_pq = 1 − y_ip²`。

几何含义：`P_i e_p` 的范数平方。 -/
theorem Proj_row_norm (y : Fin n → Fin k → ℝ) (hy : UnitRows y) (i : Fin n) (p : Fin k) :
    ∑ q, (Proj y i p q) ^ 2 = 1 - (y i p) ^ 2 := by
  classical
  have hpt : ∀ q : Fin k, (Proj y i p q) ^ 2
      = (if p = q then (1 : ℝ) else 0) * (if p = q then (1 : ℝ) else 0)
        - (if p = q then (1 : ℝ) else 0) * (y i p * y i q)
        - (y i p * y i q) * (if p = q then (1 : ℝ) else 0)
        + (y i p) ^ 2 * (y i q) ^ 2 := by
    intro q
    by_cases h : p = q
    · subst h
      simp only [Proj, if_pos rfl]
      ring
    · simp only [Proj, if_neg h]
      ring
  have h3 : ∑ q : Fin k, (y i p * y i q) * (if p = q then (1 : ℝ) else 0) = y i p * y i p := by
    rw [show (∑ q : Fin k, (y i p * y i q) * (if p = q then (1 : ℝ) else 0))
          = ∑ q : Fin k, (if p = q then (1 : ℝ) else 0) * (y i p * y i q) from
        Finset.sum_congr rfl fun q _ => by ring]
    exact sum_ite_mul p
  have h4 : ∑ q : Fin k, (y i p) ^ 2 * (y i q) ^ 2 = (y i p) ^ 2 := by
    rw [← Finset.mul_sum, hy i, mul_one]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_ite_sq, sum_ite_mul (f := fun q => y i p * y i q), h3, h4]
  ring

/-- **`tr(P_i P_j) = k − 2 + S_ij²`**，其中 `S_ij = y_i ⬝ y_j`。
这是论文证明中式 (6) 的核心计算。 -/
theorem Proj_trace_mul (y : Fin n → Fin k → ℝ) (hy : UnitRows y) (i j : Fin n) :
    ∑ p, ∑ q, Proj y i p q * Proj y j p q
      = (k : ℝ) - 2 + (∑ l, y i l * y j l) ^ 2 := by
  classical
  have hpt : ∀ p q : Fin k, Proj y i p q * Proj y j p q
      = (if p = q then (1 : ℝ) else 0) * (if p = q then (1 : ℝ) else 0)
        - (if p = q then (1 : ℝ) else 0) * (y j p * y j q)
        - (y i p * y i q) * (if p = q then (1 : ℝ) else 0)
        + (y i p * y i q) * (y j p * y j q) := by
    intro p q
    by_cases h : p = q
    · subst h
      simp only [Proj, if_pos rfl]
      ring
    · simp only [Proj, if_neg h]
      ring
  -- 四个双重求和
  have h1 : ∑ p : Fin k, ∑ q : Fin k,
      (if p = q then (1 : ℝ) else 0) * (if p = q then (1 : ℝ) else 0) = (k : ℝ) := by
    simp only [sum_ite_sq]
    simp
  have h2 : ∑ p : Fin k, ∑ q : Fin k,
      (if p = q then (1 : ℝ) else 0) * (y j p * y j q) = 1 := by
    simp only [sum_ite_mul]
    rw [show (∑ p : Fin k, y j p * y j p) = ∑ p : Fin k, (y j p) ^ 2 from
      Finset.sum_congr rfl fun p _ => by ring, hy j]
  have h3 : ∑ p : Fin k, ∑ q : Fin k,
      (y i p * y i q) * (if p = q then (1 : ℝ) else 0) = 1 := by
    rw [show (∑ p : Fin k, ∑ q : Fin k, (y i p * y i q) * (if p = q then (1 : ℝ) else 0))
          = ∑ p : Fin k, ∑ q : Fin k,
              (if p = q then (1 : ℝ) else 0) * (y i p * y i q) from
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring]
    simp only [sum_ite_mul]
    rw [show (∑ p : Fin k, y i p * y i p) = ∑ p : Fin k, (y i p) ^ 2 from
      Finset.sum_congr rfl fun p _ => by ring, hy i]
  have h4 : ∑ p : Fin k, ∑ q : Fin k, (y i p * y i q) * (y j p * y j q)
      = (∑ l, y i l * y j l) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3, h4]
  ring

/-- `∑_p (1 − y_ip²) = k − 1`：式 (5) 的常数部分。 -/
theorem sum_row_norm (y : Fin n → Fin k → ℝ) (hy : UnitRows y) (i : Fin n) :
    ∑ p, (1 - (y i p) ^ 2) = (k : ℝ) - 1 := by
  rw [Finset.sum_sub_distrib, hy i]
  simp

end SDPFormal
