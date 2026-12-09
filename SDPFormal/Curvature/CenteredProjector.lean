/-
Lemma 2.1（Centered projectors）的形式化。

论文原文：对 Y ∈ M_k 有 S∘S − (1/k) eeᵀ ⪰ 0；从而对 Q, X ⪰ 0
有 ⟨Q, X∘S∘S⟩ ≥ (1/k)⟨Q,X⟩。

本文件给出等价的二次形式表述：
  对任意 c : ℝⁿ，(1/k)(∑ cᵢ)² ≤ ∑ᵢⱼ cᵢcⱼ Sᵢⱼ²。

证明（与论文同构，但避开 δ 符号的展开）：
  (a) ∑ᵢⱼ cᵢcⱼ Sᵢⱼ² = ∑_pq A_pq²，其中 A_pq = ∑ᵢ cᵢ y_ip y_iq
      （即 A = ∑ᵢ cᵢ yᵢyᵢᵀ，右端是 Frobenius 范数平方）
  (b) ∑_p A_pp = ∑ᵢ cᵢ                     （单位行条件）
  (c) (∑_p A_pp)² ≤ k ∑_p A_pp² ≤ k ∑_pq A_pq²  （Cauchy–Schwarz + 舍去非负项）
-/
import SDPFormal.Foundation.Basic

/-!
Module `SDPFormal.Curvature.CenteredProjector`: Centering projectors of Lemma 2.1.

See `SDPFormal/Curvature/README.md` for the group layout.
-/

open Finset

namespace SDPFormal

variable {n k : ℕ}

/-! ### 四重求和换序 -/

/-- 四重求和的换序：`∑a ∑b ∑g ∑d = ∑g ∑d ∑a ∑b`。
分四步完成，每步只交换一层。 -/
theorem sum_swap4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ g, ∑ d, F a b g d) = ∑ g, ∑ d, ∑ a, ∑ b, F a b g d := by
  calc ∑ a, ∑ b, ∑ g, ∑ d, F a b g d
      = ∑ a, ∑ g, ∑ b, ∑ d, F a b g d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ g, ∑ a, ∑ b, ∑ d, F a b g d := Finset.sum_comm
    _ = ∑ g, ∑ a, ∑ d, ∑ b, F a b g d :=
        Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ g, ∑ d, ∑ a, ∑ b, F a b g d :=
        Finset.sum_congr rfl fun g _ => Finset.sum_comm

/-! ### 平方展开恒等式 -/

/-- `∑_pq (∑ᵢ cᵢ y_ip y_iq)² = ∑ᵢⱼ cᵢcⱼ Sᵢⱼ²`。 -/
theorem gram_sq_expand (y : Fin n → Fin k → ℝ) (c : Fin n → ℝ) :
    (∑ p : Fin k, ∑ q : Fin k, (∑ i : Fin n, c i * (y i p * y i q)) ^ 2)
      = ∑ i : Fin n, ∑ j : Fin n, c i * c j * (∑ p : Fin k, y i p * y j p) ^ 2 := by
  classical
  have h1 : ∀ p q : Fin k,
      (∑ i : Fin n, c i * (y i p * y i q)) ^ 2
        = ∑ i, ∑ j, (c i * (y i p * y i q)) * (c j * (y j p * y j q)) := by
    intro p q
    rw [sq, Finset.sum_mul_sum]
  have h2 : ∀ i j : Fin n,
      c i * c j * (∑ p : Fin k, y i p * y j p) ^ 2
        = ∑ p, ∑ q, (c i * (y i p * y i q)) * (c j * (y j p * y j q)) := by
    intro i j
    rw [sq, Finset.sum_mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  simp only [h1, h2]
  exact sum_swap4 (α := Fin k) (β := Fin k) (γ := Fin n) (δ := Fin n)
    fun p q i j => (c i * (y i p * y i q)) * (c j * (y j p * y j q))

/-! ### Lemma 2.1 -/

/-- **Lemma 2.1（居中投影算子），二次形式形式。**

对单位行的 `y`（即 `Y ∈ M_k`）与任意 `c : ℝⁿ`：
`(1/k)(∑ᵢ cᵢ)² ≤ ∑ᵢⱼ cᵢcⱼ Sᵢⱼ²`，其中 `Sᵢⱼ = yᵢ ⬝ yⱼ`。

等价地 `S∘S − (1/k)eeᵀ ⪰ 0`。 -/
theorem centered_projector_psd (y : Fin n → Fin k → ℝ) (hy : UnitRows y) (hk : 0 < k)
    (c : Fin n → ℝ) :
    (k : ℝ)⁻¹ * (∑ i, c i) ^ 2 ≤ ∑ i, ∑ j, c i * c j * (∑ p, y i p * y j p) ^ 2 := by
  classical
  -- A_pq = ∑ᵢ cᵢ y_ip y_iq
  set A : Fin k → Fin k → ℝ := fun p q => ∑ i, c i * (y i p * y i q) with hA
  -- (b) 迹：∑_p A_pp = ∑ᵢ cᵢ
  have htr : ∑ p, A p p = ∑ i, c i := by
    have hunfold : ∑ p, A p p = ∑ p, ∑ i, c i * (y i p * y i p) := rfl
    rw [hunfold, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    have hsq : (∑ p, y i p * y i p) = ∑ p, (y i p) ^ 2 := by
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [hsq, hy i, mul_one]
  -- (c1) Cauchy–Schwarz
  have hCS : (∑ p, A p p) ^ 2 ≤ (k : ℝ) * ∑ p, (A p p) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin k)))
      (f := fun p => A p p) (g := fun _ => (1 : ℝ))
    simpa [mul_comm] using h
  -- (c2) 舍去非负的非对角项
  have hle : ∑ p, (A p p) ^ 2 ≤ ∑ p, ∑ q, (A p q) ^ 2 := by
    refine Finset.sum_le_sum fun p _ => ?_
    exact Finset.single_le_sum (f := fun q => (A p q) ^ 2) (fun q _ => sq_nonneg _)
      (Finset.mem_univ p)
  calc (k : ℝ)⁻¹ * (∑ i, c i) ^ 2
      = (k : ℝ)⁻¹ * (∑ p, A p p) ^ 2 := by rw [htr]
    _ ≤ (k : ℝ)⁻¹ * ((k : ℝ) * ∑ p, (A p p) ^ 2) := by
          refine mul_le_mul_of_nonneg_left hCS ?_
          positivity
    _ = ∑ p, (A p p) ^ 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), one_mul]
    _ ≤ ∑ p, ∑ q, (A p q) ^ 2 := hle
    _ = ∑ i, ∑ j, c i * c j * (∑ p, y i p * y j p) ^ 2 := by
          rw [← gram_sq_expand y c, hA]

end SDPFormal
