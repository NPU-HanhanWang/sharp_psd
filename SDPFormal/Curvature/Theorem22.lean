/-
**Theorem 2.2**（Sharp approximate-curvature guarantee）。

论文原文：
  Let Q ⪰ 0, k ≥ 2, and τ ≥ 0. Every τ-concave point Y ∈ M_k satisfies
    F_Q(Y) ≥ ((k−1)/k)·SDP(Q) − nτ/2.

`SDP(Q)` 是紧集上的极大值，这里采用等价的逐点形式：对每个椭圆体可行点
`Xᵢⱼ = ∑_ℓ uᵢℓuⱼℓ` 成立（对 X 取上确界即得原定理）。

证明结构（与论文一致）：
1. 对每个切向量 `V^{ℓp}` 用 τ-凹性，再对 (ℓ,p) 求和；
2. 用式 (5) 把右端化为 n(k−1)τ/2；
3. 用 `sum_hessForm` 把左端化为显式值；
4. 用 Lemma 2.1 的 Schur 形式（`schur_form`）合并；
5. 用 `(k−2)+1/k = (k−1)²/k` 整理，除以 k−1。
-/
import SDPFormal.Foundation.Basic
import SDPFormal.Foundation.Identities
import SDPFormal.Foundation.TangentField
import SDPFormal.Curvature.HessianSum
import SDPFormal.Curvature.SchurBound

/-!
Module `SDPFormal.Curvature.Theorem22`: Theorem 2.2, the sharp approximate-curvature guarantee.

See `SDPFormal/Curvature/README.md` for the group layout.
-/

open Finset

namespace SDPFormal

variable {n k m : ℕ}

/-- **Theorem 2.2**：`τ`-凹点的主不等式（逐点形式）。 -/
theorem sharp_bound (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * Q i j * v j)
    (y : Fin n → Fin k → ℝ) (hy : UnitRows y)
    (τ : ℝ) (hk : 2 ≤ k) (hτ : 0 ≤ τ) (hconc : TauConcave Q y τ)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i, ∑ l, (u i l) ^ 2 = 1) :
    ((k : ℝ) - 1) / k * (∑ i, ∑ j, Q i j * ∑ l, u i l * u j l)
      - (n : ℝ) * τ / 2 ≤ Fval Q y := by
  classical
  have hk0 : 0 < k := by omega
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  -- 记号
  set Sx : ℝ := ∑ i, ∑ j, Q i j * (∑ l, u i l * u j l) with hSx
  set Ssig : ℝ := ∑ i, ∑ j, Q i j * (∑ l, u i l * u j l)
    * (∑ r, y i r * y j r) ^ 2 with hSsig
  -- 步骤 1-2：曲率界逐点成立，求和后右端为 n(k−1)τ/2
  have hle : ∑ l, ∑ p, hessForm Q y (Vfield y u l p)
      ≤ τ / 2 * ((n : ℝ) * ((k : ℝ) - 1)) := by
    have hp : ∀ l p, hessForm Q y (Vfield y u l p)
        ≤ τ / 2 * ∑ i, ∑ q, (Vfield y u l p i q) ^ 2 := by
      intro l p
      exact hconc _ (Vfield_tangent y hy u l p)
    calc ∑ l, ∑ p, hessForm Q y (Vfield y u l p)
        ≤ ∑ l, ∑ p, τ / 2 * ∑ i, ∑ q, (Vfield y u l p i q) ^ 2 :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun p _ => hp l p
      _ = τ / 2 * ∑ l, ∑ p, ∑ i, ∑ q, (Vfield y u l p i q) ^ 2 := by
          simp only [← Finset.mul_sum]
      _ = τ / 2 * ∑ i, ∑ l, ∑ p, ∑ q, (Vfield y u l p i q) ^ 2 := by
          rw [show (∑ l : Fin m, ∑ p : Fin k, ∑ i : Fin n, ∑ q : Fin k,
                (Vfield y u l p i q) ^ 2)
              = ∑ l, ∑ i, ∑ p, ∑ q, (Vfield y u l p i q) ^ 2 from
                Finset.sum_congr rfl fun l _ => Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = τ / 2 * ((n : ℝ) * ((k : ℝ) - 1)) := by
          rw [sum_all_Vfield_norm y hy u hu]
  -- 步骤 3：左端化为显式值
  rw [sum_hessForm Q y hy u hu] at hle
  -- 拆开 (k−2)+S²
  have hsplit : ∀ i j : Fin n,
      Q i j * (∑ l, u i l * u j l) * ((k : ℝ) - 2 + (∑ r, y i r * y j r) ^ 2)
        = ((k : ℝ) - 2) * (Q i j * (∑ l, u i l * u j l))
          + Q i j * (∑ l, u i l * u j l) * (∑ r, y i r * y j r) ^ 2 := by
    intro i j; ring
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum] at hle
  -- 步骤 4：Schur 形式
  have hschur : (k : ℝ)⁻¹ * Sx ≤ Ssig := by
    rw [hSx, hSsig]
    exact schur_form Q hQ y hy hk0 u
  -- 步骤 5：合并
  have hmain : ((k : ℝ) - 2 + (k : ℝ)⁻¹) * Sx - ((k : ℝ) - 1) * Fval Q y
      ≤ τ / 2 * ((n : ℝ) * ((k : ℝ) - 1)) := by
    nlinarith [hle, hschur]
  rw [arith_coeff k hk0] at hmain
  have hk1ne : ((k : ℝ) - 1) ≠ 0 := ne_of_gt hk1
  rw [hSx] at hmain ⊢
  field_simp at hmain ⊢
  nlinarith [hmain, hk1]

end SDPFormal
