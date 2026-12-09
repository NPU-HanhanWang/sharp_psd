/-
**Theorem 3.1**（Exact cost-rank threshold）。

论文原文：
  Let Q ⪰ 0 with rank(Q) ≤ k. Every second-order critical point Y ∈ M_k
  satisfies F_Q(Y) = SDP(Q).

由于 `SDP(Q)` 是紧集上的极大值，本文件采用逐点形式：
对每个椭圆体可行点 `X_{ij} = ∑_ℓ u_{iℓ}u_{jℓ}`（`u` 单位行），
证明 `⟨Q,X⟩ ≤ F_Q(Y)`。

证明分步（与论文一致）：
1. 假设 `Q_{ii} > 0`（回避删除零对角的步骤，见报告）；
2. 行 `i` 上的切向变分 ⟹ `d_i ≥ Q_{ii} > 0`，故 `D ≻ 0`；
3. `rank(Y) < k`：零空间向量 `z` 构造 `V = x zᵀ` ⟹ `D − Q ⪰ 0`；
4. `rank(Y) = k`：`B = D^{-1/2}QD^{-1/2}` 在 k 维空间上为恒等 ⟹ `B ⪯ I`；
5. 弱对偶：`⟨Q,X⟩ ≤ ⟨D,X⟩ = tr D = F_Q(Y)`。

## 本文件的完成情况
* **第 2 步**：`dval_ge_diag`（`Q_{ii} ≤ d_i`）与 `dval_pos`（`d_i > 0`）——**已证**。
* **第 3 步**：`psd_of_null_vector`（存在非零 `Yz=0` ⟹ `D − Q ⪰ 0`）——**已证**。
* **第 5 步**：`weak_duality`（弱对偶）——**已证**。
* **组装**：`cost_rank_threshold_of_psd`（给定 `D − Q ⪰ 0` 得 `⟨Q,X⟩ ≤ F_Q(Y)`）——**已证**。
* **`rank(Y) < k` 的完整定理**：`cost_rank_threshold_rank_lt`——**已证**
  （由第 3 步 + 组装，全程无条件、无占位符）。
* **第 4 步（`rank(Y) = k`）**：**未形式化**。它需要
  「`rank ≤ k` + 在 k 维子空间上 `B = id` ⟹ `B ⪯ I`」这一维数论证
  （`LinearMap.range`/`ker`、`finrank`、对称算子的 `range = (ker)⊥`、
  以及 `Y` 满列秩 ⟹ `YᵀDY` 可逆等）。数学上该步成立，
  但所需的子空间/秩基础设施量较大，本文件如实标注为缺口，
  未用占位符、也未把主结论改弱冒充完成。详见最终报告。
-/
import SDPFormal.Foundation.Basic
import SDPFormal.Foundation.Identities

/-!
Module `SDPFormal.Rank.RankThreshold`: Theorem 3.1, the exact cost-rank threshold.

See `SDPFormal/Rank/README.md` for the group layout.
-/

open Finset

namespace SDPFormal

variable {n k m : ℕ}

/-! ### 第 5 步：弱对偶 -/

/-- **弱对偶（逐点形式）**。

若 `D − Q` 在二次形式意义下半正定（`∀ v, 0 ≤ vᵀ(D−Q)v`），
则对任意椭圆体可行点 `X_{ij} = ∑_ℓ u_{iℓ}u_{jℓ}`（`u` 单位行），
有 `⟨Q,X⟩ ≤ ∑ᵢ dᵢ`。

这是纯求和操作，不含任何线性代数。 -/
theorem weak_duality (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hDQ : ∀ v : Fin n → ℝ,
      0 ≤ ∑ i, ∑ j, v i * (Matrix.diagonal d i j - Q i j) * v j)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i, ∑ l, (u i l) ^ 2 = 1) :
    ∑ i, ∑ j, Q i j * (∑ l, u i l * u j l) ≤ ∑ i, d i := by
  classical
  -- 记 X_{ij} = ∑_ℓ u_{iℓ} u_{jℓ}
  -- (A) ⟨D, X⟩ = ∑ᵢ dᵢ
  have hD : ∑ i, ∑ j, Matrix.diagonal d i j * (∑ l, u i l * u j l) = ∑ i, d i := by
    have hinner : ∀ i : Fin n,
        ∑ j, Matrix.diagonal d i j * (∑ l, u i l * u j l)
          = d i * (∑ l, u i l * u i l) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp [Matrix.diagonal]
      · intro b _ hb
        have h : Matrix.diagonal d i b = 0 := by
          simp [Matrix.diagonal, Ne.symm hb]
        rw [h, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [hinner]
    have hone : ∀ i : Fin n, (∑ l, u i l * u i l) = 1 := by
      intro i
      rw [show (∑ l, u i l * u i l) = ∑ l, (u i l) ^ 2 from
        Finset.sum_congr rfl fun l _ => by ring, hu i]
    simp only [hone, mul_one]
  -- (B) ⟨D − Q, X⟩ ≥ 0
  have hM : 0 ≤ ∑ i, ∑ j, (Matrix.diagonal d i j - Q i j) * (∑ l, u i l * u j l) := by
    -- 展开 X 并把 (i,j,ℓ) 换序为 (ℓ,i,j)
    have hexp : ∑ i, ∑ j, (Matrix.diagonal d i j - Q i j) * (∑ l, u i l * u j l)
        = ∑ l, ∑ i, ∑ j, (Matrix.diagonal d i j - Q i j) * (u i l * u j l) := by
      have h1 : ∀ i j : Fin n,
          (Matrix.diagonal d i j - Q i j) * (∑ l, u i l * u j l)
            = ∑ l, (Matrix.diagonal d i j - Q i j) * (u i l * u j l) := by
        intro i j; rw [Finset.mul_sum]
      simp only [h1]
      -- ∑ i ∑ j ∑ l = ∑ l ∑ i ∑ j
      calc ∑ i, ∑ j, ∑ l, (Matrix.diagonal d i j - Q i j) * (u i l * u j l)
          = ∑ i, ∑ l, ∑ j, (Matrix.diagonal d i j - Q i j) * (u i l * u j l) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ l, ∑ i, ∑ j, (Matrix.diagonal d i j - Q i j) * (u i l * u j l) :=
            Finset.sum_comm
    rw [hexp]
    apply Finset.sum_nonneg
    intro l _
    -- 内层 = ∑ i∑j (v i) (D−Q)_{ij} (v j), v i = u i l
    have hcongr : (∑ i, ∑ j, (Matrix.diagonal d i j - Q i j) * (u i l * u j l))
        = ∑ i, ∑ j, (fun i => u i l) i * (Matrix.diagonal d i j - Q i j) * (fun i => u i l) j := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [hcongr]
    exact hDQ (fun i => u i l)
  -- (C) ⟨Q,X⟩ + ⟨D−Q,X⟩ = ⟨D,X⟩，故 ⟨Q,X⟩ ≤ ⟨D,X⟩ = ∑ dᵢ
  have hsplit : (∑ i, ∑ j, Q i j * (∑ l, u i l * u j l))
      + (∑ i, ∑ j, (Matrix.diagonal d i j - Q i j) * (∑ l, u i l * u j l))
      = ∑ i, ∑ j, Matrix.diagonal d i j * (∑ l, u i l * u j l) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    ring
  linarith [hsplit, hM, hD]

/-! ### 第 2 步：`d_i ≥ Q_{ii}` -/

/-- 单位向量（`k ≥ 2`）至少有一个坐标平方严格小于 1。 -/
theorem exists_sq_lt_one (y : Fin k → ℝ) (hy : ∑ p, (y p) ^ 2 = 1) (hk : 2 ≤ k) :
    ∃ a : Fin k, (y a) ^ 2 < 1 := by
  by_contra h
  push Not at h
  have hge : (k : ℝ) ≤ ∑ p, (y p) ^ 2 := by
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
      (fun p (_ : p ∈ Finset.univ) => h p)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hle
    exact hle
  have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [hy] at hge
  linarith

/-- **第 2 步**：二阶条件（`τ = 0`）给出 `d_i ≥ Q_{ii}`。

证明：取 `w ⊥ y_i`（`w_p = δ_{pa} − y_{ia} y_{ip}`，`a` 为某平方 < 1 的坐标），
令 `V` 只在第 `i` 行为 `w`。则 `V` 切向，且
`hessForm = (Q_{ii} − d_i)‖w‖² ≤ 0`，而 `‖w‖² > 0`，故 `Q_{ii} ≤ d_i`。 -/
theorem dval_ge_diag (Q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ)
    (hy : UnitRows y) (hk : 2 ≤ k) (hconc : TauConcave Q y 0) (i : Fin n) :
    Q i i ≤ dval Q y i := by
  classical
  obtain ⟨a, ha⟩ := exists_sq_lt_one (fun p => y i p) (hy i) hk
  set w : Fin k → ℝ := fun p => (if p = a then (1 : ℝ) else 0) - y i a * y i p with hw
  have hwa : w a = 1 - (y i a) ^ 2 := by simp only [hw]; simp; ring
  have hwapos : 0 < w a := by rw [hwa]; linarith
  have horth : ∑ p, y i p * w p = 0 := by
    have hpt : ∀ p, y i p * w p
        = y i p * (if p = a then (1 : ℝ) else 0) - y i a * (y i p) ^ 2 := by
      intro p; simp only [hw]; ring
    simp only [hpt, Finset.sum_sub_distrib]
    have h1 : ∑ p, y i p * (if p = a then (1 : ℝ) else 0) = y i a := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [if_neg hb]
      · intro haa; exact absurd (Finset.mem_univ a) haa
    have h2 : ∑ p, y i a * (y i p) ^ 2 = y i a := by
      rw [← Finset.mul_sum, hy i, mul_one]
    rw [h1, h2, sub_self]
  set V : Fin n → Fin k → ℝ := fun i' p => if i' = i then w p else 0 with hV
  have hVi : ∀ p, V i p = w p := by intro p; simp [hV]
  have hVne : ∀ b p, b ≠ i → V b p = 0 := by intro b p hb; simp [hV, hb]
  have hVtan : IsTangent y V := by
    intro i'
    by_cases hi' : i' = i
    · rw [hi']
      rw [show (∑ p, y i p * V i p) = ∑ p, y i p * w p from
            Finset.sum_congr rfl fun p _ => by rw [hVi p]]
      exact horth
    · have hpt : ∀ p, y i' p * V i' p = 0 := by
        intro p; rw [hVne i' p hi', mul_zero]
      simp only [hpt, Finset.sum_const_zero]
  have hSpos : 0 < ∑ p, (w p) ^ 2 := by
    apply Finset.sum_pos'
    · intro p _; positivity
    · exact ⟨a, Finset.mem_univ a, pow_pos hwapos 2⟩
  have hinnerj : ∀ i' p, ∑ j, Q i' j * V j p = Q i' i * w p := by
    intro i' p
    rw [Finset.sum_eq_single i]
    · rw [hVi p]
    · intro b _ hb; rw [hVne b p hb, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hterm1 : ∑ i', ∑ p, V i' p * (∑ j, Q i' j * V j p)
      = Q i i * ∑ p, (w p) ^ 2 := by
    simp only [hinnerj]
    rw [Finset.sum_eq_single i]
    · have hp : ∀ p, V i p * (Q i i * w p) = Q i i * (w p) ^ 2 := by
        intro p; rw [hVi p]; ring
      simp only [hp, ← Finset.mul_sum]
    · intro b _ hb
      have hp : ∀ p, V b p * (Q b i * w p) = 0 := by
        intro p; rw [hVne b p hb, zero_mul]
      simp only [hp, Finset.sum_const_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hterm2 : ∑ i', dval Q y i' * ∑ p, (V i' p) ^ 2
      = dval Q y i * ∑ p, (w p) ^ 2 := by
    rw [Finset.sum_eq_single i]
    · have hp : ∀ p, (V i p) ^ 2 = (w p) ^ 2 := by
        intro p; rw [hVi p]
      simp only [hp]
    · intro b _ hb
      have hp : ∀ p, (V b p) ^ 2 = 0 := by
        intro p; rw [hVne b p hb]; ring
      simp only [hp, Finset.sum_const_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hhess : hessForm Q y V = (Q i i - dval Q y i) * ∑ p, (w p) ^ 2 := by
    simp only [hessForm]; rw [hterm1, hterm2]; ring
  have hle : hessForm Q y V ≤ 0 := by
    have := hconc V hVtan
    simpa using this
  rw [hhess] at hle
  nlinarith [hle, hSpos]

/-- **第 3 步（`rank(Y) < k` 情形）**：若存在非零 `z` 使 `Y z = 0`，
则 `D − Q ⪰ 0`（二次形式意义）。 -/
theorem psd_of_null_vector (Q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ)
    (hconc : TauConcave Q y 0)
    (z : Fin k → ℝ) (hz : z ≠ 0) (hYz : ∀ i, ∑ p, y i p * z p = 0) :
    ∀ x : Fin n → ℝ,
      0 ≤ ∑ i, ∑ j, x i * (Matrix.diagonal (dval Q y) i j - Q i j) * x j := by
  intro x
  classical
  -- S = ∑ p (z p)^2 > 0
  have hSpos : 0 < ∑ p, (z p) ^ 2 := by
    have hne : ∃ p, z p ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext fun p => h p)
    obtain ⟨p0, hp0⟩ := hne
    apply Finset.sum_pos'
    · intro p _; positivity
    · exact ⟨p0, Finset.mem_univ p0, by positivity⟩
  set V : Fin n → Fin k → ℝ := fun i p => x i * z p with hV
  have hVtan : IsTangent y V := by
    intro i
    rw [show (∑ p, y i p * V i p) = ∑ p, y i p * (x i * z p) from rfl]
    rw [show (∑ p, y i p * (x i * z p)) = x i * ∑ p, y i p * z p from by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring]
    rw [hYz i, mul_zero]
  -- hessForm 计算
  have hVnorm : ∀ i, ∑ p, (V i p) ^ 2 = (x i) ^ 2 * ∑ p, (z p) ^ 2 := by
    intro i
    rw [show (∑ p, (V i p) ^ 2) = ∑ p, (x i)^2 * (z p)^2 from
      Finset.sum_congr rfl fun p _ => by rw [hV]; ring]
    rw [← Finset.mul_sum]
  have hD : ∑ i, dval Q y i * ∑ p, (V i p) ^ 2
      = (∑ i, dval Q y i * (x i) ^ 2) * ∑ p, (z p) ^ 2 := by
    simp only [hVnorm]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _; ring
  have hVi : ∀ i p, V i p = x i * z p := by intro i p; simp [hV]
  have hQ : ∑ i, ∑ p, V i p * (∑ j, Q i j * V j p)
      = (∑ i, ∑ j, Q i j * x i * x j) * ∑ p, (z p) ^ 2 := by
    have hinner : ∀ i, ∑ p, V i p * (∑ j, Q i j * V j p)
        = x i * (∑ j, Q i j * x j) * ∑ p, (z p) ^ 2 := by
      intro i
      have hin : ∀ p, ∑ j, Q i j * V j p = (∑ j, Q i j * x j) * z p := by
        intro p
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _; rw [hVi j p]; ring
      have hstep : ∀ p, V i p * (∑ j, Q i j * V j p)
          = (x i * (∑ j, Q i j * x j)) * (z p) ^ 2 := by
        intro p; rw [hVi i p, hin p]; ring
      rw [show (∑ p, V i p * (∑ j, Q i j * V j p))
            = ∑ p, (x i * (∑ j, Q i j * x j)) * (z p) ^ 2 from
          Finset.sum_congr rfl fun p _ => hstep p]
      rw [← Finset.mul_sum]
    simp only [hinner]
    rw [← Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  have hhess : hessForm Q y V
      = (∑ p, (z p) ^ 2) * ((∑ i, ∑ j, Q i j * x i * x j) - ∑ i, dval Q y i * (x i) ^ 2) := by
    simp only [hessForm]; rw [hQ, hD]; ring
  -- 二阶条件
  have hle : hessForm Q y V ≤ 0 := by have := hconc V hVtan; simpa using this
  rw [hhess] at hle
  -- Qsum ≤ Dsum
  have hkey : ∑ i, ∑ j, Q i j * x i * x j ≤ ∑ i, dval Q y i * (x i) ^ 2 := by
    nlinarith [hle, hSpos]
  -- 结论
  have hDsum : ∑ i, ∑ j, x i * Matrix.diagonal (dval Q y) i j * x j
      = ∑ i, dval Q y i * (x i) ^ 2 := by
    have hinner : ∀ i, ∑ j, x i * Matrix.diagonal (dval Q y) i j * x j
        = dval Q y i * (x i)^2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.diagonal]; simp; ring
      · intro b _ hb
        have h0 : Matrix.diagonal (dval Q y) i b = 0 := by simp [Matrix.diagonal, Ne.symm hb]
        rw [h0]; ring
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [hinner]
  have hsplit : ∑ i, ∑ j, x i * (Matrix.diagonal (dval Q y) i j - Q i j) * x j
      = (∑ i, ∑ j, x i * Matrix.diagonal (dval Q y) i j * x j)
        - (∑ i, ∑ j, Q i j * x i * x j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hsplit, hDsum]
  linarith [hkey]

/-! ### 第 2 步推论：`D ≻ 0`（对角严格正） -/

/-- 若 `Q_{ii} > 0`（对一切 `i`），则 `d_i > 0`，即 `D ≻ 0`。
（论文第 2 步：「故 D ≻ 0」。） -/
theorem dval_pos (Q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ)
    (hy : UnitRows y) (hk : 2 ≤ k) (hconc : TauConcave Q y 0)
    (hpos : ∀ i, 0 < Q i i) (i : Fin n) : 0 < dval Q y i :=
  lt_of_lt_of_le (hpos i) (dval_ge_diag Q y hy hk hconc i)

/-! ### 组装：弱对偶 + `tr D = F_Q(Y)` -/

/-- **定理 3.1 的组装（给定 `D − Q ⪰ 0`）**。

若 `D − Q` 半正定（二次形式意义），则对任意椭圆体可行点
`X_{ij} = ∑_ℓ u_{iℓ}u_{jℓ}`（`u` 单位行），
`⟨Q,X⟩ ≤ tr D = F_Q(Y)`。

这一步把第 5 步（`weak_duality`）与恒等式 `tr D = F_Q(Y)` 拼起来，
不含任何线性代数；第 3、4 步正是用来提供前置假设 `hDQ`。 -/
theorem cost_rank_threshold_of_psd (Q : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → Fin k → ℝ)
    (hDQ : ∀ v : Fin n → ℝ,
      0 ≤ ∑ i, ∑ j, v i * (Matrix.diagonal (dval Q y) i j - Q i j) * v j)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i, ∑ l, (u i l) ^ 2 = 1) :
    ∑ i, ∑ j, Q i j * (∑ l, u i l * u j l) ≤ Fval Q y := by
  have h := weak_duality Q (dval Q y) hDQ u hu
  rw [trace_D_eq_F] at h
  simpa [Fval] using h

/-! ### 定理 3.1，`rank(Y) < k` 情形（完整证明） -/

/-- **定理 3.1（`rank(Y) < k` 情形，逐点形式，完整证明）**。

设 `Y ∈ M_k` 是二阶临界点（`TauConcave Q y 0`），且存在非零 `z`
使 `Y z = 0`（这正是 `rank(Y) < k` 的解析含义）。则对任意椭圆体可行点
`X_{ij} = ∑_ℓ u_{iℓ}u_{jℓ}`（`u` 单位行），有 `⟨Q,X⟩ ≤ F_Q(Y)`。

证明：第 3 步（`psd_of_null_vector`）给出 `D − Q ⪰ 0`，
再由组装定理得结论。注意此处不需要 `Q ⪰ 0` 与驻点条件：
`rank(Y) < k` 时仅二阶条件就足够。 -/
theorem cost_rank_threshold_rank_lt (Q : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → Fin k → ℝ)
    (hconc : TauConcave Q y 0)
    (z : Fin k → ℝ) (hz : z ≠ 0) (hYz : ∀ i, ∑ p, y i p * z p = 0)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i, ∑ l, (u i l) ^ 2 = 1) :
    ∑ i, ∑ j, Q i j * (∑ l, u i l * u j l) ≤ Fval Q y :=
  cost_rank_threshold_of_psd Q y (psd_of_null_vector Q y hconc z hz hYz) u hu

end SDPFormal
