/-
Theorem 2.2 证明的核心构造：`mk` 个切向量 `V^{ℓp}`。

对椭圆体可行矩阵 `X = UUᵀ`（`u` 单位行，`m` 列），定义
  `v_i^{ℓp} = u_{iℓ} · P_i e_p`,  `P_i = I − y_i y_iᵀ`,

并验证论文式 (5) 与式 (6)：
  ∑_{ℓ,p} ‖V^{ℓp}‖²_F = n(k−1)                    … (5)
  ∑_{ℓ,p} (v_i^{ℓp})ᵀ v_j^{ℓp} = X_ij (k−2+S_ij²)   … (6)

这两式是主定理中"对 ℓ,p 求和"那一步的全部代数内容。
-/
import SDPFormal.Foundation.Basic
import SDPFormal.Foundation.SphereProjector

/-!
Module `SDPFormal.Foundation.TangentField`: Construction of the tangent-vector families V^{ℓp}.

See `SDPFormal/Foundation/README.md` for the group layout.
-/

open Finset

namespace SDPFormal

variable {n k m : ℕ}

/-- 切向量 `V^{ℓp}`：第 `i` 行是 `u_{iℓ} · (P_i e_p)`。 -/
noncomputable def Vfield (y : Fin n → Fin k → ℝ) (u : Fin n → Fin m → ℝ)
    (l : Fin m) (p : Fin k) : Fin n → Fin k → ℝ :=
  fun i q => u i l * Proj y i p q

/-! ### 切性 -/

/-- `V^{ℓp}` 确实属于切空间 `T_Y M_k`（论文中 `y_iᵀ v_i^{ℓp} = 0`）。 -/
theorem Vfield_tangent (y : Fin n → Fin k → ℝ) (hy : UnitRows y)
    (u : Fin n → Fin m → ℝ) (l : Fin m) (p : Fin k) :
    IsTangent y (Vfield y u l p) := by
  intro i
  simp only [Vfield]
  have h : ∑ q : Fin k, y i q * Proj y i p q = 0 := by
    have hpt : ∀ q : Fin k, y i q * Proj y i p q
        = y i q * (if p = q then (1 : ℝ) else 0) - y i p * (y i q) ^ 2 := by
      intro q
      by_cases hq : p = q
      · subst hq; simp only [Proj, if_pos rfl]; ring
      · simp only [Proj, if_neg hq]; ring
    simp only [hpt, Finset.sum_sub_distrib]
    rw [show (∑ x : Fin k, y i x * (if p = x then (1 : ℝ) else 0))
          = ∑ x : Fin k, (if p = x then (1 : ℝ) else 0) * y i x from
        Finset.sum_congr rfl fun x _ => by ring]
    rw [sum_ite_mul (f := fun q => y i q)]
    rw [← Finset.mul_sum, hy i, mul_one, sub_self]
  rw [show (∑ q : Fin k, y i q * (u i l * Proj y i p q))
        = ∑ q : Fin k, u i l * (y i q * Proj y i p q) from
      Finset.sum_congr rfl fun q _ => by ring]
  rw [← Finset.mul_sum, h, mul_zero]

/-! ### 式 (5)：范数平方 -/

/-- `‖v_i^{ℓp}‖² = u_{iℓ}² (1 − y_{ip}²)`。 -/
theorem Vfield_norm_sq (y : Fin n → Fin k → ℝ) (hy : UnitRows y)
    (u : Fin n → Fin m → ℝ) (l : Fin m) (p : Fin k) (i : Fin n) :
    ∑ q, (Vfield y u l p i q) ^ 2 = (u i l) ^ 2 * (1 - (y i p) ^ 2) := by
  simp only [Vfield]
  have hpt : ∀ q : Fin k, (u i l * Proj y i p q) ^ 2
      = (u i l) ^ 2 * (Proj y i p q) ^ 2 := by
    intro q; ring
  simp only [hpt, ← Finset.mul_sum, Proj_row_norm y hy i p]

/-- 固定 `i`：`∑_{ℓ,p} ‖v_i^{ℓp}‖² = k − 1`。 -/
theorem sum_Vfield_norm (y : Fin n → Fin k → ℝ) (hy : UnitRows y)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i, ∑ l, (u i l) ^ 2 = 1) (i : Fin n) :
    ∑ l, ∑ p, ∑ q, (Vfield y u l p i q) ^ 2 = (k : ℝ) - 1 := by
  have hin : ∀ l : Fin m, ∑ p : Fin k, ∑ q, (Vfield y u l p i q) ^ 2
      = (u i l) ^ 2 * ((k : ℝ) - 1) := by
    intro l
    simp only [Vfield_norm_sq y hy u l _ i]
    rw [← Finset.mul_sum, sum_row_norm y hy i]
  simp only [hin, ← Finset.sum_mul, hu i, one_mul]

/-- **式 (5)**：`∑_{ℓ,p} ‖V^{ℓp}‖²_F = n(k−1)`。 -/
theorem sum_all_Vfield_norm (y : Fin n → Fin k → ℝ) (hy : UnitRows y)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i, ∑ l, (u i l) ^ 2 = 1) :
    ∑ i, ∑ l, ∑ p, ∑ q, (Vfield y u l p i q) ^ 2 = (n : ℝ) * ((k : ℝ) - 1) := by
  simp only [sum_Vfield_norm y hy u hu]
  simp
  ring

/-! ### 式 (6)：行间内积 -/

/-- 逐点版本：`∑_q (P_i)_{pq}(P_j)_{pq} = 1 − y_{ip}² − y_{jp}² + y_{ip}y_{jp}S_ij`。 -/
theorem Proj_row_inner (y : Fin n → Fin k → ℝ) (hy : UnitRows y)
    (i j : Fin n) (p : Fin k) :
    ∑ q, Proj y i p q * Proj y j p q
      = 1 - (y i p) ^ 2 - (y j p) ^ 2
        + y i p * y j p * (∑ r, y i r * y j r) := by
  classical
  have hpt : ∀ q : Fin k, Proj y i p q * Proj y j p q
      = (if p = q then (1 : ℝ) else 0) * (if p = q then (1 : ℝ) else 0)
        - (y j p * y j q) * (if p = q then (1 : ℝ) else 0)
        - (y i p * y i q) * (if p = q then (1 : ℝ) else 0)
        + (y i p * y i q) * (y j p * y j q) := by
    intro q
    by_cases h : p = q
    · subst h; simp only [Proj, if_pos rfl]; ring
    · simp only [Proj, if_neg h]; ring
  -- 中间两项
  have h2 : ∑ q : Fin k, (y j p * y j q) * (if p = q then (1 : ℝ) else 0) = y j p * y j p := by
    rw [show (∑ q : Fin k, (y j p * y j q) * (if p = q then (1 : ℝ) else 0))
          = ∑ q : Fin k, (if p = q then (1 : ℝ) else 0) * (y j p * y j q) from
        Finset.sum_congr rfl fun q _ => by ring]
    exact sum_ite_mul p
  have h3 : ∑ q : Fin k, (y i p * y i q) * (if p = q then (1 : ℝ) else 0) = y i p * y i p := by
    rw [show (∑ q : Fin k, (y i p * y i q) * (if p = q then (1 : ℝ) else 0))
          = ∑ q : Fin k, (if p = q then (1 : ℝ) else 0) * (y i p * y i q) from
        Finset.sum_congr rfl fun q _ => by ring]
    exact sum_ite_mul p
  have h4 : ∑ q : Fin k, (y i p * y i q) * (y j p * y j q)
      = y i p * y j p * (∑ r, y i r * y j r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_ite_sq, h2, h3, h4]
  ring

/-- `∑_q v_i^{ℓp} · v_j^{ℓp}` 的值。 -/
theorem Vfield_inner (y : Fin n → Fin k → ℝ) (hy : UnitRows y)
    (u : Fin n → Fin m → ℝ) (l : Fin m) (p : Fin k) (i j : Fin n) :
    ∑ q, Vfield y u l p i q * Vfield y u l p j q
      = u i l * u j l *
        (1 - (y i p) ^ 2 - (y j p) ^ 2 + y i p * y j p * (∑ r, y i r * y j r)) := by
  simp only [Vfield]
  have hpt : ∀ q : Fin k, (u i l * Proj y i p q) * (u j l * Proj y j p q)
      = u i l * u j l * (Proj y i p q * Proj y j p q) := by
    intro q; ring
  simp only [hpt, ← Finset.mul_sum, Proj_row_inner y hy i j p]

/-- **式 (6)**：`∑_{ℓ,p} (v_i^{ℓp})ᵀ v_j^{ℓp} = X_ij (k−2+S_ij²)`，
其中 `X_ij = ∑_ℓ u_{iℓ}u_{jℓ}`。 -/
theorem sum_Vfield_inner (y : Fin n → Fin k → ℝ) (hy : UnitRows y)
    (u : Fin n → Fin m → ℝ) (i j : Fin n) :
    ∑ l, ∑ p, ∑ q, Vfield y u l p i q * Vfield y u l p j q
      = (∑ l, u i l * u j l) * ((k : ℝ) - 2 + (∑ r, y i r * y j r) ^ 2) := by
  have hin : ∀ l : Fin m, ∑ p : Fin k, ∑ q, Vfield y u l p i q * Vfield y u l p j q
      = u i l * u j l * ((k : ℝ) - 2 + (∑ r, y i r * y j r) ^ 2) := by
    intro l
    simp only [Vfield_inner y hy u l _ i j]
    -- ∑_p [c · (1 − yip² − yjp² + yip yjp S)] = c · (k − 2 + S²)
    rw [← Finset.mul_sum]
    congr 1
    have e1 : ∑ p : Fin k, (1 : ℝ) = (k : ℝ) := by simp
    have e2 : ∑ p : Fin k, (y i p) ^ 2 = 1 := hy i
    have e3 : ∑ p : Fin k, (y j p) ^ 2 = 1 := hy j
    have e4 : ∑ p : Fin k, y i p * y j p * (∑ r, y i r * y j r)
        = (∑ r, y i r * y j r) ^ 2 := by
      rw [sq]
      rw [← Finset.sum_mul]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, e1, e2, e3, e4]
    ring
  simp only [hin]
  rw [← Finset.sum_mul]

end SDPFormal
