/-
**Lemma 4.2**（Explicit finite realization）的形式化。

论文：对每个 `k ≥ 2`，存在有限等权列表 `y_1,…,y_n ∈ S^{k-1}`，`n = k(k+2)2^k`，
使得
  (mom12)  𝔼 y = 0,  𝔼 yyᵀ = I/k
  (mom34)  𝔼 y_i y_j y_ℓ = 0,
           𝔼 y_i y_j y_ℓ y_m = (δ_{ij}δ_{ℓm} + δ_{iℓ}δ_{jm} + δ_{im}δ_{jℓ}) / (k(k+2)).

构造（与论文同）：
  * 轴向量 `±e_j`（共 `2k` 个），每个放 `2^k` 份；
  * 立方体顶点 `(±1/√k)^k`（共 `2^k` 个），每个放 `k²` 份。
总点数 `2k·2^k + 2^k·k² = k(k+2)2^k`。

本文件把索引组织为 `FrameIdx k = (轴块) ⊕ (立方块)`，
证明四个矩条件，再通过 `Fintype.equivFin` 搬到 `Fin n` 上。
-/
import SDPFormal.Foundation.Basic

/-!
Module `SDPFormal.Frames.FourTwo`: Lemma 4.2, an explicit finite realization.

See `SDPFormal/Frames/README.md` for the group layout.
-/

open Finset

namespace SDPFormal

variable {k : ℕ}

/-! ### 符号函数与立方体尺度 -/

/-- Rademacher 符号：`0 ↦ 1`，`1 ↦ -1`。 -/
noncomputable def sgnR (b : Fin 2) : ℝ := if b = 0 then 1 else -1

@[simp] theorem sgnR_zero : sgnR (0 : Fin 2) = 1 := by simp [sgnR]
@[simp] theorem sgnR_one : sgnR (1 : Fin 2) = -1 := by simp [sgnR]

theorem sgnR_sq (b : Fin 2) : sgnR b ^ 2 = 1 := by
  fin_cases b <;> simp

theorem sum_sgnR : ∑ b : Fin 2, sgnR b = 0 := by
  rw [Fin.sum_univ_two]; simp

theorem sgnR_ne_zero (b : Fin 2) : sgnR b ≠ 0 := by
  fin_cases b <;> simp

/-- 立方体顶点的坐标尺度 `1/√k`。 -/
noncomputable def cubeR (k : ℕ) : ℝ := (Real.sqrt k)⁻¹

theorem cubeR_sq (hk : 0 < k) : cubeR k ^ 2 = (k : ℝ)⁻¹ := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  unfold cubeR
  rw [sq, ← mul_inv, ← sq, Real.sq_sqrt (by positivity)]

theorem cubeR_ne_zero (hk : 0 < k) : cubeR k ≠ 0 := by
  unfold cubeR
  exact inv_ne_zero (by
    have : (0:ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
    positivity)

/-! ### 索引类型与向量族 -/

/-- 有限列表的索引：轴向量块 `(a,s,r)` ⊕ 立方体顶点块 `(σ,r)`。
  * 轴块：`a : Fin k` 选轴，`s : Fin 2` 选正负号，`r : Fin (2^k)` 是重复号；
  * 立方块：`σ : Fin k → Fin 2` 是符号向量，`r : Fin (k²)` 是重复号。 -/
abbrev FrameIdx (k : ℕ) : Type :=
  (Fin k × Fin 2 × Fin (2 ^ k)) ⊕ ((Fin k → Fin 2) × Fin (k ^ 2))

/-- 索引对应的向量 `y_a ∈ ℝ^k`。 -/
noncomputable def frameVec (k : ℕ) : FrameIdx k → Fin k → ℝ
  | Sum.inl ⟨a, ⟨s, _⟩⟩ => fun p => if p = a then sgnR s else 0
  | Sum.inr ⟨σ, _⟩ => fun p => sgnR (σ p) * cubeR k

/-- 论文列表 `y : Fin n → Fin k → ℝ`，其中 `n = |FrameIdx k|`。 -/
noncomputable def frameY (k : ℕ) (i : Fin (Fintype.card (FrameIdx k))) : Fin k → ℝ :=
  frameVec k ((Fintype.equivFin (FrameIdx k)).symm i)

/-! ### 索引基数 -/

theorem card_frameIdx (k : ℕ) : Fintype.card (FrameIdx k) = k * (k + 2) * 2 ^ k := by
  unfold FrameIdx
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  ring

/-! ### 立方体顶点的符号和 -/

/-- 立方体块上「逐坐标乘积」的求和分解：
`∑_σ ∏ᵢ Fᵢ(σᵢ) = ∏ᵢ ∑_b Fᵢ(b)`（各坐标独立）。 -/
theorem cube_sum_prod (F : Fin k → Fin 2 → ℝ) :
    ∑ σ : Fin k → Fin 2, ∏ i, F i (σ i) = ∏ i, ∑ b, F i b :=
  (Fintype.prod_sum F).symm

/-- 一阶符号和：`∑_σ sgn(σ p) = 0`。 -/
theorem cube_sum_sgn1 (p : Fin k) :
    ∑ σ : Fin k → Fin 2, sgnR (σ p) = 0 := by
  set F : Fin k → Fin 2 → ℝ := fun i b => if i = p then sgnR b else 1 with hF
  have h1 : ∑ σ : Fin k → Fin 2, sgnR (σ p) = ∑ σ : Fin k → Fin 2, ∏ i, F i (σ i) := by
    apply Finset.sum_congr rfl
    intro σ _
    rw [hF]
    exact (Fintype.prod_ite_eq' p (fun j => sgnR (σ j))).symm
  rw [h1, cube_sum_prod F]
  refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
  simp [hF, sum_sgnR]

/-- 二阶符号和：`∑_σ sgn(σ p) sgn(σ q) = 2^k · [p=q]`。 -/
theorem cube_sum_sgn2 (p q : Fin k) :
    ∑ σ : Fin k → Fin 2, sgnR (σ p) * sgnR (σ q) = if p = q then (2 : ℝ) ^ k else 0 := by
  set F : Fin k → Fin 2 → ℝ :=
    fun i b => (if i = p then sgnR b else 1) * (if i = q then sgnR b else 1) with hF
  have h1 : ∑ σ : Fin k → Fin 2, sgnR (σ p) * sgnR (σ q) = ∑ σ : Fin k → Fin 2, ∏ i, F i (σ i) := by
    apply Finset.sum_congr rfl
    intro σ _
    rw [hF]
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_eq']
  rw [h1, cube_sum_prod F]
  by_cases hpq : p = q
  · subst hpq
    have hfac : ∀ j : Fin k,
        ∑ b : Fin 2, ((if j = p then sgnR b else 1) * (if j = p then sgnR b else 1)) = 2 := by
      intro j
      by_cases hj : j = p
      · subst hj; simp only [if_pos rfl]; norm_num [Fin.sum_univ_two, sgnR]
      · simp only [if_neg hj]; norm_num [Fin.sum_univ_two, sgnR]
    rw [if_pos rfl]
    have hcongr : ∏ i : Fin k, ∑ b : Fin 2, F i b = ∏ _i : Fin k, (2 : ℝ) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [hF]
      exact hfac j
    rw [hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have hzero : ∑ b : Fin 2, F p b = 0 := by
      rw [hF]
      simp [hpq, sum_sgnR]
    rw [if_neg hpq, Finset.prod_eq_zero (Finset.mem_univ p) hzero]

/-- 三阶符号和：`∑_σ sgn(σ p) sgn(σ q) sgn(σ ℓ) = 0`。 -/
theorem cube_sum_sgn3 (p q l : Fin k) :
    ∑ σ : Fin k → Fin 2, sgnR (σ p) * sgnR (σ q) * sgnR (σ l) = 0 := by
  set F : Fin k → Fin 2 → ℝ :=
    fun i b => (if i = p then sgnR b else 1) * (if i = q then sgnR b else 1)
      * (if i = l then sgnR b else 1) with hF
  have h1 : ∑ σ : Fin k → Fin 2, sgnR (σ p) * sgnR (σ q) * sgnR (σ l)
      = ∑ σ : Fin k → Fin 2, ∏ i, F i (σ i) := by
    apply Finset.sum_congr rfl
    intro σ _
    rw [hF]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Fintype.prod_ite_eq', Fintype.prod_ite_eq', Fintype.prod_ite_eq']
  rw [h1, cube_sum_prod F]
  by_cases hpq : p = q
  · by_cases hpl : p = l
    · -- p = q = l：p 的重数为 3，因子 ∑ sgn³ = 0
      subst hpq; subst hpl
      refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
      rw [hF]; simp [sgnR_sq, sum_sgnR]
    · -- p = q ≠ l：l 的重数为 1
      subst hpq
      refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
      rw [hF]; simp [hpl, Ne.symm hpl, sum_sgnR]
  · by_cases hpl : p = l
    · -- p = l ≠ q：q 的重数为 1
      subst hpl
      refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
      rw [hF]; simp [hpq, Ne.symm hpq, sum_sgnR]
    · -- p,q,l 中 p 只出现一次
      refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
      rw [hF]; simp [hpq, hpl, Ne.symm hpq, Ne.symm hpl, sum_sgnR]

/-- 成对出现时 `(if c then sgnR b else 1)² = 1`。 -/
theorem pair_ite_mul (c : Prop) [Decidable c] (b : Fin 2) :
    (if c then sgnR b else 1) * (if c then sgnR b else 1) = 1 := by
  by_cases hc : c
  · rw [if_pos hc, ← sq, sgnR_sq]
  · rw [if_neg hc]; ring

/-- 四阶符号和：`∑_σ ∏ sgn = 2^k · [全为偶次]`，其中「全为偶次」即三个完美配对之一。 -/
theorem cube_sum_sgn4 (p q l m : Fin k) :
    ∑ σ : Fin k → Fin 2, sgnR (σ p) * sgnR (σ q) * sgnR (σ l) * sgnR (σ m)
      = if ((p = q ∧ l = m) ∨ (p = l ∧ q = m) ∨ (p = m ∧ q = l)) then (2 : ℝ) ^ k else 0 := by
  set F : Fin k → Fin 2 → ℝ :=
    fun i b => (if i = p then sgnR b else 1) * (if i = q then sgnR b else 1)
      * (if i = l then sgnR b else 1) * (if i = m then sgnR b else 1) with hF
  have h1 : ∑ σ : Fin k → Fin 2, sgnR (σ p) * sgnR (σ q) * sgnR (σ l) * sgnR (σ m)
      = ∑ σ : Fin k → Fin 2, ∏ i, F i (σ i) := by
    apply Finset.sum_congr rfl
    intro σ _
    rw [hF]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Fintype.prod_ite_eq', Fintype.prod_ite_eq', Fintype.prod_ite_eq', Fintype.prod_ite_eq']
  rw [h1, cube_sum_prod F]
  by_cases hall : ((p = q ∧ l = m) ∨ (p = l ∧ q = m) ∨ (p = m ∧ q = l))
  · -- 「全配对」情形：每个因子恒为 1，故乘积为 2^k
    rw [if_pos hall]
    have hF1 : ∀ i b, F i b = 1 := by
      intro i b
      rw [hF]
      rcases hall with ⟨hpq, hlm⟩ | ⟨hpl, hqm⟩ | ⟨hpm, hql⟩
      · subst hpq; subst hlm
        nlinarith [pair_ite_mul (i = p) b, pair_ite_mul (i = l) b]
      · subst hpl; subst hqm
        nlinarith [pair_ite_mul (i = p) b, pair_ite_mul (i = q) b]
      · subst hpm; subst hql
        nlinarith [pair_ite_mul (i = p) b, pair_ite_mul (i = q) b]
    have hprod : ∏ i : Fin k, ∑ b : Fin 2, F i b = ∏ _i : Fin k, (2 : ℝ) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Finset.sum_congr rfl (fun b _ => hF1 i b)]
      simp
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · -- 否则存在重数为 1 的坐标，其因子 ∑ sgn = 0
    rw [if_neg hall]
    by_cases hpq : p = q
    · -- p = q
      by_cases hlm : l = m
      · exact absurd (Or.inl ⟨hpq, hlm⟩) hall
      · by_cases hpl : p = l
        · -- p = q = l, m 重数为 1
          subst hpq; subst hpl
          refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
          rw [hF]
          simp [hlm, Ne.symm hlm, sum_sgnR]
        · -- p = q, l 重数为 1
          subst hpq
          refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
          rw [hF]
          simp [hpl, Ne.symm hpl, hlm, Ne.symm hlm, sum_sgnR]
    · by_cases hpl : p = l
      · -- p = l, q 重数为 1
        subst hpl
        by_cases hqm : q = m
        · exact absurd (Or.inr (Or.inl ⟨rfl, hqm⟩)) hall
        · refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
          rw [hF]
          simp [hpq, Ne.symm hpq, hqm, Ne.symm hqm, sum_sgnR]
      · by_cases hql : q = l
        · -- p = m ∨ p ≠ m；p,m 成对时 q 重数为 1；否则 p 重数为 1
          by_cases hpm : p = m
          · exact absurd (Or.inr (Or.inr ⟨hpm, hql⟩)) hall
          · refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
            rw [hF]
            simp [hpq, hpl, Ne.symm hpq, Ne.symm hpl, hpm, Ne.symm hpm, sum_sgnR]
        · by_cases hpm : p = m
          · -- p = m 重数为 2，q 重数为 1
            refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
            rw [hF]
            subst hpm
            simp [hpq, hpl, hql, Ne.symm hpq, Ne.symm hpl, sum_sgnR]
          · refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
            rw [hF]
            simp [hpq, hpl, Ne.symm hpq, Ne.symm hpl, hpm, Ne.symm hpm, sum_sgnR]

/-- 组合恒等式：`[全配对] + 2·[四元相等] = δ_pq δ_ℓm + δ_pℓ δ_qm + δ_pm δ_qℓ`。 -/
theorem bracket_identity (p q l m : Fin k) :
    (if (p = q ∧ l = m) ∨ (p = l ∧ q = m) ∨ (p = m ∧ q = l) then (1 : ℝ) else 0)
        + 2 * (if (p = q ∧ q = l ∧ l = m) then (1 : ℝ) else 0)
      = (if p = q then 1 else 0) * (if l = m then 1 else 0)
        + (if p = l then 1 else 0) * (if q = m then 1 else 0)
        + (if p = m then 1 else 0) * (if q = l then 1 else 0) := by
  by_cases h1 : p = q <;> by_cases h2 : p = l <;> by_cases h3 : p = m
    <;> by_cases h4 : q = l <;> by_cases h5 : q = m <;> by_cases h6 : l = m
    <;> subst_vars <;> simp_all; norm_num

/-! ### 各次幂的符号和 -/

theorem sum_sgnR_sq : ∑ b : Fin 2, (sgnR b) ^ 2 = 2 := by
  rw [Fin.sum_univ_two]; norm_num [sgnR]
theorem sum_sgnR_cu : ∑ b : Fin 2, (sgnR b) ^ 3 = 0 := by
  rw [Fin.sum_univ_two]; norm_num [sgnR]
theorem sum_sgnR_four : ∑ b : Fin 2, (sgnR b) ^ 4 = 2 := by
  rw [Fin.sum_univ_two]; norm_num [sgnR]

/-- 常数在 `Fin m` 上的求和。 -/
theorem sum_fin_const (m : ℕ) (c : ℝ) : ∑ _r : Fin m, c = (m : ℝ) * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- 轴块的重复号求和：把 `∑_r` 折成因子 `2^k`。 -/
theorem axis_sum_eq (g : Fin k → Fin 2 → ℝ) :
    (∑ a : Fin k, ∑ s : Fin 2, ∑ _r : Fin (2 ^ k), g a s)
      = (2 : ℝ) ^ k * ∑ a, ∑ s, g a s := by
  have h : ∀ a s, (∑ _r : Fin (2 ^ k), g a s) = (2 : ℝ) ^ k * g a s := fun a s => by
    rw [sum_fin_const]; push_cast; ring
  simp only [h, Finset.mul_sum]

/-! ### 单位行 -/

theorem frameVec_unit (hk : 0 < k) (x : FrameIdx k) : ∑ p, (frameVec k x p) ^ 2 = 1 := by
  obtain (⟨a, s, r⟩ | ⟨σ, r⟩) := x
  · simp only [frameVec]
    have h : ∀ p : Fin k, (if p = a then sgnR s else 0) ^ 2 = (if p = a then (sgnR s) ^ 2 else 0) := by
      intro p; by_cases hp : p = a <;> simp [hp]
    simp only [h]
    rw [Finset.sum_ite_eq' Finset.univ a (fun _ => (sgnR s) ^ 2)]
    simp only [Finset.mem_univ, if_pos, sgnR_sq]
  · simp only [frameVec]
    have h : ∀ p : Fin k, (sgnR (σ p) * cubeR k) ^ 2 = (sgnR (σ p)) ^ 2 * (cubeR k) ^ 2 := by
      intro p; ring
    simp only [h]
    rw [← Finset.sum_mul]
    have h1 : ∑ p : Fin k, (sgnR (σ p)) ^ 2 = (k : ℝ) := by
      simp only [sgnR_sq]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [h1, cubeR_sq hk, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne')]

/-! ### 一阶矩 -/

theorem frame_sum_first (p : Fin k) :
    ∑ x : FrameIdx k, frameVec k x p = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, frameVec]
  have haxis : (∑ a : Fin k, ∑ s : Fin 2, ∑ _r : Fin (2 ^ k), (if p = a then sgnR s else 0)) = 0 := by
    rw [axis_sum_eq]
    suffices hs : (∑ a : Fin k, ∑ s : Fin 2, (if p = a then sgnR s else 0)) = 0 by
      rw [hs, mul_zero]
    calc ∑ a : Fin k, ∑ s : Fin 2, (if p = a then sgnR s else 0)
        = ∑ s : Fin 2, ∑ a : Fin k, (if p = a then sgnR s else 0) := Finset.sum_comm
      _ = ∑ s : Fin 2, sgnR s := by
            apply Finset.sum_congr rfl; intro s _
            rw [Finset.sum_ite_eq Finset.univ p (fun _ => sgnR s)]; simp
      _ = 0 := sum_sgnR
  have hcube : (∑ σ : Fin k → Fin 2, ∑ _r : Fin (k ^ 2), sgnR (σ p) * cubeR k) = 0 := by
    have h : ∀ σ : Fin k → Fin 2, (∑ _r : Fin (k ^ 2), sgnR (σ p) * cubeR k)
        = ((k ^ 2 : ℕ) : ℝ) * (sgnR (σ p) * cubeR k) := fun σ => by
      rw [sum_fin_const]
    simp only [h]
    rw [show (∑ σ : Fin k → Fin 2, ((k ^ 2 : ℕ) : ℝ) * (sgnR (σ p) * cubeR k))
          = ((k ^ 2 : ℕ) : ℝ) * cubeR k * (∑ σ : Fin k → Fin 2, sgnR (σ p)) from ?_]
    · rw [cube_sum_sgn1, mul_zero]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro σ _; ring
  rw [haxis, hcube]; ring

/-! ### 二阶矩 -/

theorem frame_sum_second (hk : 0 < k) (p q : Fin k) :
    ∑ x : FrameIdx k, frameVec k x p * frameVec k x q
      = if p = q then ((k : ℝ) + 2) * (2 : ℝ) ^ k else 0 := by
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, frameVec]
  have haxis : (∑ a : Fin k, ∑ s : Fin 2, ∑ _r : Fin (2 ^ k),
      (if p = a then sgnR s else 0) * (if q = a then sgnR s else 0))
      = (2 : ℝ) ^ k * (if p = q then 2 else 0) := by
    rw [axis_sum_eq]
    congr 1
    have hinner : ∀ s : Fin 2,
        (∑ a : Fin k, (if p = a then sgnR s else 0) * (if q = a then sgnR s else 0))
          = (if p = q then (sgnR s) ^ 2 else 0) := by
      intro s
      by_cases hpq : p = q
      · subst hpq; rw [if_pos rfl]
        rw [show (∑ a : Fin k, (if p = a then sgnR s else 0) * (if p = a then sgnR s else 0))
              = ∑ a, (if p = a then (sgnR s) ^ 2 else 0) from by
            apply Finset.sum_congr rfl; intro a _
            by_cases ha : p = a
            · simp [ha, sq]
            · simp [ha]]
        rw [Finset.sum_ite_eq Finset.univ p (fun _ => (sgnR s) ^ 2)]; simp
      · rw [if_neg hpq]
        apply Finset.sum_eq_zero; intro a _
        by_cases hap : p = a
        · have hq : ¬ q = a := fun h => hpq ((h.trans hap.symm).symm)
          simp [hap, hq]
        · simp [hap]
    rw [Finset.sum_comm]
    simp only [hinner]
    by_cases hpq : p = q
    · rw [if_pos hpq]
      have : (∑ s : Fin 2, (if p = q then (sgnR s) ^ 2 else 0)) = ∑ s : Fin 2, (sgnR s) ^ 2 := by
        simp [hpq]
      rw [this, sum_sgnR_sq]
    · rw [if_neg hpq]; simp [hpq]
  have hcube : (∑ σ : Fin k → Fin 2, ∑ _r : Fin (k ^ 2),
      (sgnR (σ p) * cubeR k) * (sgnR (σ q) * cubeR k))
      = (k : ℝ) * (if p = q then (2 : ℝ) ^ k else 0) := by
    have h : ∀ σ : Fin k → Fin 2, (∑ _r : Fin (k ^ 2),
        (sgnR (σ p) * cubeR k) * (sgnR (σ q) * cubeR k))
        = ((k ^ 2 : ℕ) : ℝ) * ((sgnR (σ p) * cubeR k) * (sgnR (σ q) * cubeR k)) := fun σ => by
      rw [sum_fin_const]
    simp only [h]
    rw [show (∑ σ : Fin k → Fin 2, ((k ^ 2 : ℕ) : ℝ) * ((sgnR (σ p) * cubeR k) * (sgnR (σ q) * cubeR k)))
          = ((k ^ 2 : ℕ) : ℝ) * (cubeR k * cubeR k)
              * (∑ σ : Fin k → Fin 2, sgnR (σ p) * sgnR (σ q)) from ?_]
    · rw [cube_sum_sgn2]
      have hk2 : ((k ^ 2 : ℕ) : ℝ) * (cubeR k * cubeR k) = (k : ℝ) := by
        rw [show cubeR k * cubeR k = (k : ℝ)⁻¹ from by rw [← sq, cubeR_sq hk]]
        push_cast
        rw [sq, mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), mul_one]
      rw [hk2]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro σ _; ring
  rw [haxis, hcube]
  have key : ((2 : ℝ) ^ k * (if p = q then 2 else 0)
      + (k : ℝ) * (if p = q then (2 : ℝ) ^ k else 0))
      = (if p = q then ((k : ℝ) + 2) * (2 : ℝ) ^ k else 0) := by
    by_cases hpq : p = q
    · subst hpq; simp
      ring
    · simp [hpq]
  exact key

/-! ### 三阶矩 -/

theorem frame_sum_third (hk : 0 < k) (p q l : Fin k) :
    ∑ x : FrameIdx k, frameVec k x p * frameVec k x q * frameVec k x l = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, frameVec]
  have haxis : (∑ a : Fin k, ∑ s : Fin 2, ∑ _r : Fin (2 ^ k),
      (if p = a then sgnR s else 0) * (if q = a then sgnR s else 0)
        * (if l = a then sgnR s else 0)) = 0 := by
    rw [axis_sum_eq]
    have hinner : (∑ a : Fin k, ∑ s : Fin 2,
        (if p = a then sgnR s else 0) * (if q = a then sgnR s else 0)
          * (if l = a then sgnR s else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro a _
      by_cases hpa : p = a
      · by_cases hqa : q = a
        · by_cases hla : l = a
          · rw [show (∑ s : Fin 2, (if p = a then sgnR s else 0) * (if q = a then sgnR s else 0)
                  * (if l = a then sgnR s else 0)) = ∑ s : Fin 2, (sgnR s) ^ 3 from by
                apply Finset.sum_congr rfl; intro s _
                rw [if_pos hpa, if_pos hqa, if_pos hla]; ring]
            exact sum_sgnR_cu
          · apply Finset.sum_eq_zero; intro s _; simp [hpa, hla]
        · apply Finset.sum_eq_zero; intro s _; simp [hpa, hqa]
      · apply Finset.sum_eq_zero; intro s _; simp [hpa]
    rw [hinner, mul_zero]
  have hcube : (∑ σ : Fin k → Fin 2, ∑ _r : Fin (k ^ 2),
      (sgnR (σ p) * cubeR k) * (sgnR (σ q) * cubeR k) * (sgnR (σ l) * cubeR k)) = 0 := by
    have h : ∀ σ : Fin k → Fin 2, (∑ _r : Fin (k ^ 2),
        (sgnR (σ p) * cubeR k) * (sgnR (σ q) * cubeR k) * (sgnR (σ l) * cubeR k))
        = ((k ^ 2 : ℕ) : ℝ) * ((sgnR (σ p) * cubeR k) * (sgnR (σ q) * cubeR k)
            * (sgnR (σ l) * cubeR k)) := fun σ => by rw [sum_fin_const]
    simp only [h]
    rw [show (∑ σ : Fin k → Fin 2, ((k ^ 2 : ℕ) : ℝ) * ((sgnR (σ p) * cubeR k) * (sgnR (σ q) * cubeR k)
            * (sgnR (σ l) * cubeR k)))
          = ((k ^ 2 : ℕ) : ℝ) * (cubeR k) ^ 3
              * (∑ σ : Fin k → Fin 2, sgnR (σ p) * sgnR (σ q) * sgnR (σ l)) from ?_]
    · rw [cube_sum_sgn3, mul_zero]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro σ _; ring
  rw [haxis, hcube]; ring

/-! ### 四阶矩 -/

theorem frame_sum_fourth (hk : 0 < k) (p q l m : Fin k) :
    ∑ x : FrameIdx k, frameVec k x p * frameVec k x q * frameVec k x l * frameVec k x m
      = (2 : ℝ) ^ k * ((if p = q then 1 else 0) * (if l = m then 1 else 0)
          + (if p = l then 1 else 0) * (if q = m then 1 else 0)
          + (if p = m then 1 else 0) * (if q = l then 1 else 0)) := by
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, frameVec]
  have haxis : (∑ a : Fin k, ∑ s : Fin 2, ∑ _r : Fin (2 ^ k),
      (if p = a then sgnR s else 0) * (if q = a then sgnR s else 0)
        * (if l = a then sgnR s else 0) * (if m = a then sgnR s else 0))
      = (2 : ℝ) ^ k * (if (p = q ∧ q = l ∧ l = m) then 2 else 0) := by
    rw [axis_sum_eq]
    congr 1
    have hinner : (∑ a : Fin k, ∑ s : Fin 2,
        (if p = a then sgnR s else 0) * (if q = a then sgnR s else 0)
          * (if l = a then sgnR s else 0) * (if m = a then sgnR s else 0))
        = (if (p = q ∧ q = l ∧ l = m) then 2 else 0) := by
      have hpt : ∀ a : Fin k, (∑ s : Fin 2,
          (if p = a then sgnR s else 0) * (if q = a then sgnR s else 0)
            * (if l = a then sgnR s else 0) * (if m = a then sgnR s else 0))
          = (if (p = a ∧ q = a ∧ l = a ∧ m = a) then 2 else 0) := by
        intro a
        by_cases hpa : p = a
        · by_cases hqa : q = a
          · by_cases hla : l = a
            · by_cases hma : m = a
              · rw [if_pos ⟨hpa, hqa, hla, hma⟩]
                rw [show (∑ s : Fin 2, (if p = a then sgnR s else 0) * (if q = a then sgnR s else 0)
                      * (if l = a then sgnR s else 0) * (if m = a then sgnR s else 0))
                      = ∑ s : Fin 2, (sgnR s) ^ 4 from by
                    apply Finset.sum_congr rfl; intro s _
                    rw [if_pos hpa, if_pos hqa, if_pos hla, if_pos hma]; ring]
                exact sum_sgnR_four
              · rw [if_neg (by tauto)]
                apply Finset.sum_eq_zero; intro s _; simp [hpa, hma]
            · rw [if_neg (by tauto)]
              apply Finset.sum_eq_zero; intro s _; simp [hpa, hla]
          · rw [if_neg (by tauto)]
            apply Finset.sum_eq_zero; intro s _; simp [hpa, hqa]
        · rw [if_neg (by tauto)]
          apply Finset.sum_eq_zero; intro s _; simp [hpa]
      simp only [hpt]
      by_cases h4 : (p = q ∧ q = l ∧ l = m)
      · rw [if_pos h4]
        rw [Finset.sum_eq_single p]
        · rw [if_pos ⟨rfl, h4.1.symm, (h4.1.trans h4.2.1).symm,
            ((h4.1.trans h4.2.1).trans h4.2.2).symm⟩]
        · intro a _ ha
          rw [if_neg (by rintro ⟨h1, _⟩; exact ha h1.symm)]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      · rw [if_neg h4]
        apply Finset.sum_eq_zero; intro a _
        have hcond : ¬ (p = a ∧ q = a ∧ l = a ∧ m = a) := by
          rintro ⟨h1, h2, h3, h4m⟩
          exact h4 ⟨h1.trans h2.symm, h2.trans h3.symm, h3.trans h4m.symm⟩
        rw [if_neg hcond]
    rw [hinner]
  have hcube : (∑ σ : Fin k → Fin 2, ∑ _r : Fin (k ^ 2),
      (sgnR (σ p) * cubeR k) * (sgnR (σ q) * cubeR k) * (sgnR (σ l) * cubeR k)
        * (sgnR (σ m) * cubeR k))
      = (if ((p = q ∧ l = m) ∨ (p = l ∧ q = m) ∨ (p = m ∧ q = l)) then (2 : ℝ) ^ k else 0) := by
    have h : ∀ σ : Fin k → Fin 2, (∑ _r : Fin (k ^ 2),
        (sgnR (σ p) * cubeR k) * (sgnR (σ q) * cubeR k) * (sgnR (σ l) * cubeR k)
          * (sgnR (σ m) * cubeR k))
        = ((k ^ 2 : ℕ) : ℝ) * ((sgnR (σ p) * cubeR k) * (sgnR (σ q) * cubeR k)
            * (sgnR (σ l) * cubeR k) * (sgnR (σ m) * cubeR k)) := fun σ => by rw [sum_fin_const]
    simp only [h]
    rw [show (∑ σ : Fin k → Fin 2, ((k ^ 2 : ℕ) : ℝ) * ((sgnR (σ p) * cubeR k) * (sgnR (σ q) * cubeR k)
            * (sgnR (σ l) * cubeR k) * (sgnR (σ m) * cubeR k)))
          = ((k ^ 2 : ℕ) : ℝ) * (cubeR k) ^ 4
              * (∑ σ : Fin k → Fin 2, sgnR (σ p) * sgnR (σ q) * sgnR (σ l) * sgnR (σ m)) from ?_]
    · rw [cube_sum_sgn4]
      have hk4 : ((k ^ 2 : ℕ) : ℝ) * (cubeR k) ^ 4 = 1 := by
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        rw [show (cubeR k) ^ 4 = ((cubeR k) ^ 2) ^ 2 from by ring, cubeR_sq hk]
        push_cast
        rw [← mul_pow, mul_inv_cancel₀ hk0, one_pow]
      rw [hk4, one_mul]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro σ _; ring
  rw [haxis, hcube]
  have key : ((2 : ℝ) ^ k * (if (p = q ∧ q = l ∧ l = m) then 2 else 0)
        + (if ((p = q ∧ l = m) ∨ (p = l ∧ q = m) ∨ (p = m ∧ q = l)) then (2 : ℝ) ^ k else 0))
      = (2 : ℝ) ^ k * ((if ((p = q ∧ l = m) ∨ (p = l ∧ q = m) ∨ (p = m ∧ q = l)) then (1 : ℝ) else 0)
          + 2 * (if (p = q ∧ q = l ∧ l = m) then (1 : ℝ) else 0)) := by
    by_cases hall : ((p = q ∧ l = m) ∨ (p = l ∧ q = m) ∨ (p = m ∧ q = l))
    · by_cases h4 : (p = q ∧ q = l ∧ l = m)
      · simp only [if_pos hall, if_pos h4]; ring
      · simp only [if_pos hall, if_neg h4]; ring
    · have h4 : ¬ (p = q ∧ q = l ∧ l = m) := by
        intro hh; exact hall (Or.inl ⟨hh.1, hh.2.2⟩)
      simp only [if_neg hall, if_neg h4]; ring
  rw [key, bracket_identity]

/-! ### 主定理：Lemma 4.2 的显式有限实现 -/

theorem exists_moment_frames (k : ℕ) (hk : 2 ≤ k) :
    ∃ (n : ℕ) (y : Fin n → Fin k → ℝ),
      n = k * (k + 2) * 2 ^ k ∧
      UnitRows y ∧
      (∀ p, ∑ i, y i p = 0) ∧
      (∀ p q, ∑ i, y i p * y i q = (n : ℝ) / (k : ℝ) * (if p = q then 1 else 0)) ∧
      (∀ p q l, ∑ i, y i p * y i q * y i l = 0) ∧
      (∀ p q l m, ∑ i, y i p * y i q * y i l * y i m
        = (n : ℝ) / ((k : ℝ) * ((k : ℝ) + 2)) *
            ((if p = q then 1 else 0) * (if l = m then 1 else 0)
              + (if p = l then 1 else 0) * (if q = m then 1 else 0)
              + (if p = m then 1 else 0) * (if q = l then 1 else 0))) := by
  have hk0 : 0 < k := by omega
  refine ⟨Fintype.card (FrameIdx k), frameY k, card_frameIdx k, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact frameVec_unit hk0 _
  · intro p
    rw [show (∑ i, frameY k i p) = ∑ a : FrameIdx k, frameVec k a p from
      Equiv.sum_comp (Fintype.equivFin (FrameIdx k)).symm (fun a => frameVec k a p)]
    exact frame_sum_first p
  · intro p q
    rw [show (∑ i, frameY k i p * frameY k i q)
          = ∑ a : FrameIdx k, frameVec k a p * frameVec k a q from
      Equiv.sum_comp (Fintype.equivFin (FrameIdx k)).symm
        (fun a => frameVec k a p * frameVec k a q)]
    rw [frame_sum_second hk0]
    have hn : ((Fintype.card (FrameIdx k) : ℕ) : ℝ) / (k : ℝ) = ((k : ℝ) + 2) * (2 : ℝ) ^ k := by
      rw [card_frameIdx]; push_cast; field_simp; try ring
    rw [hn]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq]
  · intro p q l
    rw [show (∑ i, frameY k i p * frameY k i q * frameY k i l)
          = ∑ a : FrameIdx k, frameVec k a p * frameVec k a q * frameVec k a l from
      Equiv.sum_comp (Fintype.equivFin (FrameIdx k)).symm
        (fun a => frameVec k a p * frameVec k a q * frameVec k a l)]
    exact frame_sum_third hk0 p q l
  · intro p q l m
    rw [show (∑ i, frameY k i p * frameY k i q * frameY k i l * frameY k i m)
          = ∑ a : FrameIdx k, frameVec k a p * frameVec k a q * frameVec k a l * frameVec k a m from
      Equiv.sum_comp (Fintype.equivFin (FrameIdx k)).symm
        (fun a => frameVec k a p * frameVec k a q * frameVec k a l * frameVec k a m)]
    rw [frame_sum_fourth hk0]
    have hn : ((Fintype.card (FrameIdx k) : ℕ) : ℝ) / ((k : ℝ) * ((k : ℝ) + 2)) = (2 : ℝ) ^ k := by
      rw [card_frameIdx]; push_cast; field_simp; try ring
    rw [hn]

end SDPFormal
