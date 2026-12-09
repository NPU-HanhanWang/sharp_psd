/-
Lemma 2.1 的 Schur 积形式（主定理的第 2 个缺口）。

需要证：对 `Q ⪰ 0`（二次形式口径）与椭圆体可行 `X = UUᵀ`，
  ⟨Q, X∘S∘S⟩ ≥ (1/k)⟨Q,X⟩.

关键：把 `Mᵢⱼ := Sᵢⱼ² − 1/k` 写成 Gram 矩阵
  `Mᵢⱼ = ∑_{p,q} Bᵢ(p,q)Bⱼ(p,q)`,  `Bᵢ(p,q) = y_ip y_iq − δ_pq/k`,
其中 `Bᵢ` 就是论文中把 `yᵢyᵢᵀ` 中心化到 `yᵢyᵢᵀ − I/k` 的矩阵。于是
  `∑ᵢⱼ Qᵢⱼ cᵢcⱼ Mᵢⱼ = ∑_{p,q} vᵀQv`,  `vᵢ = cᵢ Bᵢ(p,q)`,
每一项由 Q 的 PSD 直接非负 —— 不需要 mathlib 缺失的 "PSD 内积非负" 引理。
-/
import SDPFormal.Foundation.Basic
import SDPFormal.Curvature.CenteredProjector
import SDPFormal.Foundation.SphereProjector
import SDPFormal.Curvature.HessianSum

/-!
Module `SDPFormal.Curvature.SchurBound`: Schur-product form of Lemma 2.1.

See `SDPFormal/Curvature/README.md` for the group layout.
-/

open Finset

namespace SDPFormal

variable {n k m : ℕ}

/-- 中心化矩阵 `Bᵢ = yᵢyᵢᵀ − I/k` 的 `(p,q)` 元。 -/
noncomputable def Bmat (y : Fin n → Fin k → ℝ) (i : Fin n) (p q : Fin k) : ℝ :=
  y i p * y i q - (if p = q then (k : ℝ)⁻¹ else 0)

/-- 带系数的 δ 求和：`∑_q (if p = q then c else 0) * f q = c * f p`。 -/
theorem sum_ite_mul' {f : Fin k → ℝ} (c : ℝ) (p : Fin k) :
    ∑ q, (if p = q then c else 0) * f q = c * f p := by
  rw [show (∑ q : Fin k, (if p = q then c else 0) * f q)
        = ∑ q : Fin k, c * ((if p = q then (1 : ℝ) else 0) * f q) from
      Finset.sum_congr rfl fun q _ => by by_cases h : p = q <;> simp [h]]
  rw [← Finset.mul_sum, sum_ite_mul]

/-- **Gram 分解**：`Sᵢⱼ² − 1/k = ∑_{p,q} Bᵢ(p,q)Bⱼ(p,q)`。
即 `S∘S − (1/k)eeᵀ` 是中心化投影算子族 `{yᵢyᵢᵀ − I/k}` 的 Gram 矩阵。 -/
theorem gram_shift_eq (y : Fin n → Fin k → ℝ) (hy : UnitRows y) (hk : 0 < k)
    (i j : Fin n) :
    (∑ r, y i r * y j r) ^ 2 - (k : ℝ)⁻¹
      = ∑ p, ∑ q, Bmat y i p q * Bmat y j p q := by
  classical
  have hpt : ∀ p q : Fin k, Bmat y i p q * Bmat y j p q
      = (y i p * y i q) * (y j p * y j q)
        - (if p = q then (k : ℝ)⁻¹ else 0) * (y j p * y j q)
        - (y i p * y i q) * (if p = q then (k : ℝ)⁻¹ else 0)
        + (if p = q then (k : ℝ)⁻¹ else 0) * (if p = q then (k : ℝ)⁻¹ else 0) := by
    intro p q
    simp only [Bmat]
    ring
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  -- 四项
  have h1 : ∑ p : Fin k, ∑ q : Fin k, (y i p * y i q) * (y j p * y j q)
      = (∑ r, y i r * y j r) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  have h2 : ∑ p : Fin k, ∑ q : Fin k,
      (if p = q then (k : ℝ)⁻¹ else 0) * (y j p * y j q) = (k : ℝ)⁻¹ := by
    simp only [sum_ite_mul']
    rw [← Finset.mul_sum]
    rw [show (∑ p : Fin k, y j p * y j p) = ∑ p : Fin k, (y j p) ^ 2 from
      Finset.sum_congr rfl fun p _ => by ring, hy j, mul_one]
  have h3 : ∑ p : Fin k, ∑ q : Fin k,
      (y i p * y i q) * (if p = q then (k : ℝ)⁻¹ else 0) = (k : ℝ)⁻¹ := by
    rw [show (∑ p : Fin k, ∑ q : Fin k,
          (y i p * y i q) * (if p = q then (k : ℝ)⁻¹ else 0))
        = ∑ p : Fin k, ∑ q : Fin k,
            (if p = q then (k : ℝ)⁻¹ else 0) * (y i p * y i q) from
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring]
    simp only [sum_ite_mul']
    rw [← Finset.mul_sum]
    rw [show (∑ p : Fin k, y i p * y i p) = ∑ p : Fin k, (y i p) ^ 2 from
      Finset.sum_congr rfl fun p _ => by ring, hy i, mul_one]
  have h4 : ∑ p : Fin k, ∑ q : Fin k,
      (if p = q then (k : ℝ)⁻¹ else 0) * (if p = q then (k : ℝ)⁻¹ else 0)
        = (k : ℝ)⁻¹ := by
    have hd : ∀ p q : Fin k,
        (if p = q then (k : ℝ)⁻¹ else 0) * (if p = q then (k : ℝ)⁻¹ else 0)
          = ((k : ℝ)⁻¹ * (k : ℝ)⁻¹)
            * ((if p = q then (1 : ℝ) else 0) * (if p = q then (1 : ℝ) else 0)) := by
      intro p q
      by_cases h : p = q <;> simp [h]
    simp only [hd, ← Finset.mul_sum]
    simp only [sum_ite_sq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [nsmul_eq_mul]
    field_simp
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3, h4]
  ring

/-- **Schur 核**：对任意向量 `c`，`∑ᵢⱼ Qᵢⱼcᵢcⱼ(Sᵢⱼ²−1/k) ≥ 0`。 -/
theorem schur_kernel (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * Q i j * v j)
    (y : Fin n → Fin k → ℝ) (hy : UnitRows y) (hk : 0 < k) (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, Q i j * (c i * c j) * ((∑ r, y i r * y j r) ^ 2 - (k : ℝ)⁻¹) := by
  classical
  have hM : ∀ i j : Fin n, (∑ r, y i r * y j r) ^ 2 - (k : ℝ)⁻¹
      = ∑ p, ∑ q, Bmat y i p q * Bmat y j p q := fun i j => gram_shift_eq y hy hk i j
  simp only [hM]
  have hexp : ∀ i j : Fin n,
      Q i j * (c i * c j) * (∑ p, ∑ q, Bmat y i p q * Bmat y j p q)
        = ∑ p, ∑ q, Q i j * (c i * c j) * (Bmat y i p q * Bmat y j p q) := by
    intro i j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
  simp only [hexp]
  rw [sum_swap4 (α := Fin n) (β := Fin n) (γ := Fin k) (δ := Fin k)
    (F := fun i j p q => Q i j * (c i * c j) * (Bmat y i p q * Bmat y j p q))]
  refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_
  rw [show (∑ i, ∑ j, Q i j * (c i * c j) * (Bmat y i p q * Bmat y j p q))
        = ∑ i, ∑ j, (c i * Bmat y i p q) * Q i j * (c j * Bmat y j p q) from
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring]
  exact hQ (fun i => c i * Bmat y i p q)

/-- 三重求和换序：`∑a ∑b ∑c = ∑b ∑c ∑a`。 -/
theorem sum_swap3' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → ℝ) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ b, ∑ c, ∑ a, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ a, ∑ c, F a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, F a b c :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- **Lemma 2.1（Schur 积形式）**：`⟨Q, X∘S∘S⟩ ≥ (1/k)⟨Q,X⟩`，
其中 `Xᵢⱼ = ∑_ℓ uᵢℓuⱼℓ`。 -/
theorem schur_form (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * Q i j * v j)
    (y : Fin n → Fin k → ℝ) (hy : UnitRows y) (hk : 0 < k)
    (u : Fin n → Fin m → ℝ) :
    (k : ℝ)⁻¹ * (∑ i, ∑ j, Q i j * (∑ l, u i l * u j l))
      ≤ ∑ i, ∑ j, Q i j * (∑ l, u i l * u j l) * (∑ r, y i r * y j r) ^ 2 := by
  classical
  -- 每一列给出一个非负量
  have hcol : ∀ l : Fin m,
      0 ≤ ∑ i, ∑ j, Q i j * (u i l * u j l) * ((∑ r, y i r * y j r) ^ 2 - (k : ℝ)⁻¹) :=
    fun l => schur_kernel Q hQ y hy hk (fun i => u i l)
  -- 对 ℓ 求和
  have hsum : 0 ≤ ∑ l, ∑ i, ∑ j,
      Q i j * (u i l * u j l) * ((∑ r, y i r * y j r) ^ 2 - (k : ℝ)⁻¹) :=
    Finset.sum_nonneg fun l _ => hcol l
  -- 换序：∑_ℓ ∑ᵢ ∑ⱼ = ∑ᵢ ∑ⱼ ∑_ℓ
  rw [sum_swap3' (α := Fin m) (β := Fin n) (γ := Fin n)
    (F := fun l i j => Q i j * (u i l * u j l)
      * ((∑ r, y i r * y j r) ^ 2 - (k : ℝ)⁻¹))] at hsum
  -- 把 ∑_ℓ 收进 Xᵢⱼ
  have hsplit : ∑ i, ∑ j, ∑ l,
      Q i j * (u i l * u j l) * ((∑ r, y i r * y j r) ^ 2 - (k : ℝ)⁻¹)
      = (∑ i, ∑ j, Q i j * (∑ l, u i l * u j l) * (∑ r, y i r * y j r) ^ 2)
        - (k : ℝ)⁻¹ * (∑ i, ∑ j, Q i j * (∑ l, u i l * u j l)) := by
    have hpt : ∀ i j : Fin n, ∑ l : Fin m,
        Q i j * (u i l * u j l) * ((∑ r, y i r * y j r) ^ 2 - (k : ℝ)⁻¹)
        = Q i j * (∑ l, u i l * u j l) * (∑ r, y i r * y j r) ^ 2
          - (k : ℝ)⁻¹ * (Q i j * ∑ l, u i l * u j l) := by
      intro i j
      rw [show (∑ l : Fin m,
            Q i j * (u i l * u j l) * ((∑ r, y i r * y j r) ^ 2 - (k : ℝ)⁻¹))
          = ∑ l, ((Q i j * (∑ r, y i r * y j r) ^ 2) * (u i l * u j l)
                  - (Q i j * (k : ℝ)⁻¹) * (u i l * u j l)) from
        Finset.sum_congr rfl fun l _ => by ring]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    simp only [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit] at hsum
  linarith

end SDPFormal
