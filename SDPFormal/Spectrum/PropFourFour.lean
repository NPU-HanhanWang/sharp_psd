/-
**Proposition 4.4**（切空间上的半 Hessian 算子与三个特征子空间）。

切空间配以归一化度量 `𝔼 vᵢᵀ wᵢ`。定义
  `v̄ = 𝔼 vᵢ`，`M = 𝔼[vᵢ yᵢᵀ]`，
半 Hessian 算子（论文中的 `𝓛`，其特征值是论文 Hessian 特征值的一半）：
  `(𝓛V)ᵢ = −vᵢ + a Pᵢ v̄ + k Pᵢ M yᵢ`，`Pᵢ = I − yᵢyᵢᵀ`。

本文件证明三个"特征向量关系"（核心内容）：

* `Lop_skew`：`vᵢ = A yᵢ`（`Aᵀ = −A`）时 `𝓛V = 0`（**无需额外假设**）。
* `Lop_Pb`：`vᵢ = Pᵢ b` 时 `𝓛V = (a(k−1)/k − 1)·V`，
  需要三阶矩为零：`∀ p q r, ∑ᵢ yᵢp yᵢq yᵢr = 0`。
* `Lop_PAy`：`vᵢ = Pᵢ A yᵢ`（`Aᵀ = A`、`tr A = 0`）时 `𝓛V = (k/(k+2) − 1)·V`，
  需要三阶矩为零以及四阶矩公式
  `∑ᵢ (yᵢᵀ A yᵢ) yᵢp yᵢq = n(2A_pq + (tr A)δ_pq)/(k(k+2))`。

**关于假设的说明**：`Frame` 的三个矩条件只确定到二阶矩；`M = 0`（`vᵢ = Pᵢ b` 情形）
与 `v̄ = 0`、`M = A/(k+2)`（`vᵢ = PᵢAyᵢ` 情形）都用到了三阶/四阶矩恒等式，
这些恒等式**不由 `Frame` 蕴涵**（例如对球面设计成立，对一般的紧框架不成立）。
因此后两条以显式假设的形式陈述。`vᵢ = A yᵢ` 情形只用到 `Frame`，无需额外假设。
-/
import SDPFormal.Foundation.Basic
import SDPFormal.Foundation.SphereProjector
import SDPFormal.Frames.FourThree
import SDPFormal.Frames.FourThreeValue

/-!
Module `SDPFormal.Spectrum.PropFourFour`: Prop 4.4, half-Hessian operator and eigenspaces on the tangent space.

See `SDPFormal/Spectrum/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

/-! ### 基本定义 -/

/-- 归一化平均 `v̄ = 𝔼 vᵢ = (1/n) ∑ᵢ vᵢ`。 -/
noncomputable def vbar (V : Fin n → Fin k → ℝ) : Fin k → ℝ :=
  fun p => (n : ℝ)⁻¹ * ∑ i, V i p

/-- 二阶矩 `M = 𝔼[vᵢ yᵢᵀ]`，`M_pq = (1/n) ∑ᵢ vᵢp yᵢq`。 -/
noncomputable def Mmom (y V : Fin n → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun p q => (n : ℝ)⁻¹ * ∑ i, V i p * y i q

/-- 半 Hessian 算子 `(𝓛V)ᵢ = −vᵢ + a Pᵢ v̄ + k Pᵢ M yᵢ`。 -/
noncomputable def Lop (y V : Fin n → Fin k → ℝ) (a : ℝ) (i : Fin n) : Fin k → ℝ :=
  fun p => - V i p
    + a * (∑ q, Proj y i p q * vbar V q)
    + (k : ℝ) * (∑ q, Proj y i p q * (∑ r, Mmom y V q r * y i r))

/-! ### 基本引理 -/

/-- `∑ᵢ Pᵢ(p,q) = (n − n/k)·δ_pq`（用单位行与紧框架条件）。 -/
theorem sum_Proj_i (y : Fin n → Fin k → ℝ) (hfr : Frame y) (p q : Fin k) :
    ∑ i, Proj y i p q
      = ((n : ℝ) - (n : ℝ) / (k : ℝ)) * (if p = q then (1 : ℝ) else 0) := by
  classical
  rw [show (∑ i, Proj y i p q)
        = ∑ i, ((if p = q then (1 : ℝ) else 0) - y i p * y i q) from
      Finset.sum_congr rfl fun i _ => by simp only [Proj]]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hfr.tight p q]
  by_cases h : p = q
  · rw [if_pos h, if_pos h]; ring
  · rw [if_neg h, if_neg h]; ring

/-- `∑ᵢ Pᵢ(p,q')·yᵢq = 0`（用中心化与三阶矩为零）。 -/
theorem sum_Proj_times_y (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ∀ p q r : Fin k, ∑ i, y i p * y i q * y i r = 0) (p q' q : Fin k) :
    ∑ i, Proj y i p q' * y i q = 0 := by
  classical
  rw [show (∑ i, Proj y i p q' * y i q)
        = ∑ i, ((if p = q' then (1 : ℝ) else 0) * y i q - y i p * y i q' * y i q) from
      Finset.sum_congr rfl fun i _ => by simp only [Proj]; ring]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hfr.meanzero q, mul_zero,
    h3 p q' q, sub_zero]

/-! ### 情形 `vᵢ = A yᵢ`（`A` 反对称），特征值 `0` -/

/-- 反对称矩阵的二次型为零：`yᵢᵀ A yᵢ = 0`。 -/
theorem skew_quad_zero (y : Fin n → Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (hAskew : ∀ p q, A q p = - A p q) (i : Fin n) :
    ∑ p, y i p * (∑ q, A p q * y i q) = 0 := by
  have hexp : ∑ p, y i p * (∑ q, A p q * y i q) = ∑ p, ∑ q, y i p * A p q * y i q := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hexp]
  have h1 : (∑ p, ∑ q, y i p * A p q * y i q)
      = - ∑ p, ∑ q, y i q * A q p * y i p := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hAskew p q]; ring
  have h2 : (∑ p, ∑ q, y i q * A q p * y i p)
      = ∑ p, ∑ q, y i p * A p q * y i q := by
    rw [Finset.sum_comm]
  linarith [h1, h2]

/-- `Pᵢ (A yᵢ) = A yᵢ`（`A` 反对称）。 -/
theorem Proj_mulVec_skew (y : Fin n → Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (hAskew : ∀ p q, A q p = - A p q) (i : Fin n) (p : Fin k) :
    ∑ q, Proj y i p q * (∑ r, A q r * y i r) = ∑ r, A p r * y i r := by
  classical
  rw [show (∑ q, Proj y i p q * (∑ r, A q r * y i r))
        = ∑ q, ((if p = q then (1 : ℝ) else 0) * (∑ r, A q r * y i r)
            - y i p * y i q * (∑ r, A q r * y i r)) from
      Finset.sum_congr rfl fun q _ => by simp only [Proj]; ring]
  rw [Finset.sum_sub_distrib]
  have h2 : ∑ q, (if p = q then (1 : ℝ) else 0) * (∑ r, A q r * y i r)
      = ∑ r, A p r * y i r := by
    rw [show (∑ q, (if p = q then (1 : ℝ) else 0) * (∑ r, A q r * y i r))
          = ∑ q, ∑ r, (if p = q then (1 : ℝ) else 0) * (A q r * y i r) from
        Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sum_ite_mul (f := fun q => A q r * y i r) p]
  have h3 : ∑ q, y i p * y i q * (∑ r, A q r * y i r)
      = y i p * ∑ q, y i q * (∑ r, A q r * y i r) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [h2, h3, skew_quad_zero y A hAskew i]
  ring

/-- `v̄ = 0`（`vᵢ = A yᵢ`，用中心化）。 -/
theorem vbar_Ay (y : Fin n → Fin k → ℝ) (hfr : Frame y) (A : Matrix (Fin k) (Fin k) ℝ)
    (hn : 0 < n) (p : Fin k) :
    vbar (fun i p => ∑ q, A p q * y i q) p = 0 := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [vbar]
  have hswap : ∀ i : Fin n, (∑ q, A p q * y i q) = ∑ q, A p q * y i q := fun i => rfl
  rw [show (∑ i, ∑ q, A p q * y i q) = ∑ q, A p q * ∑ i, y i q from
    Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum])]
  simp only [hfr.meanzero, mul_zero, Finset.sum_const_zero, mul_zero]

/-- `M_pq = A_pq/k`（`vᵢ = A yᵢ`，用紧框架）。 -/
theorem Mmom_Ay (y : Fin n → Fin k → ℝ) (hfr : Frame y) (A : Matrix (Fin k) (Fin k) ℝ)
    (hn : 0 < n) (hk : 0 < k) (p r : Fin k) :
    Mmom y (fun i p => ∑ q, A p q * y i q) p r = A p r / (k : ℝ) := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp only [Mmom]
  have hexp : ∀ i : Fin n, (∑ q, A p q * y i q) * y i r = ∑ q, A p q * (y i q * y i r) := by
    intro i; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q _ => by ring
  simp only [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ q : Fin k, ∑ i, A p q * (y i q * y i r)
      = A p q * (if q = r then (n : ℝ) / (k : ℝ) else 0) := by
    intro q; rw [← Finset.mul_sum, hfr.tight q r]
  simp only [hinner, sum_ite_mul_right (f := fun q => A p q) ((n : ℝ) / (k : ℝ)) r]
  field_simp

/-- **情形 `vᵢ = A yᵢ`（`Aᵀ = −A`）：`𝓛V = 0`**。 -/
theorem Lop_skew (y : Fin n → Fin k → ℝ) (hfr : Frame y) (A : Matrix (Fin k) (Fin k) ℝ)
    (hAskew : ∀ p q, A q p = - A p q) (a : ℝ) (hk : 0 < k) (hn : 0 < n) :
    ∀ i p, Lop y (fun i p => ∑ q, A p q * y i q) a i p = 0 := by
  intro i p
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hv : ∑ q, Proj y i p q * vbar (fun i p => ∑ q, A p q * y i q) q = 0 := by
    have : ∀ q, vbar (fun i p => ∑ q, A p q * y i q) q = 0 :=
      fun q => vbar_Ay y hfr A hn q
    simp only [this, mul_zero, Finset.sum_const_zero]
  have hthird : (k : ℝ) * (∑ q, Proj y i p q
        * (∑ r, Mmom y (fun i p => ∑ q, A p q * y i q) q r * y i r))
      = ∑ q, Proj y i p q * (∑ r, A q r * y i r) := by
    have hM : ∀ q r, Mmom y (fun i p => ∑ q, A p q * y i q) q r = A q r / (k : ℝ) :=
      fun q r => Mmom_Ay y hfr A hn hk q r
    simp only [hM]
    have hq : ∀ q : Fin k, (∑ r, A q r / (k : ℝ) * y i r)
        = (k : ℝ)⁻¹ * (∑ r, A q r * y i r) := by
      intro q
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    simp only [hq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    field_simp
  have hP : ∑ q, Proj y i p q * (∑ r, A q r * y i r) = ∑ r, A p r * y i r :=
    Proj_mulVec_skew y A hAskew i p
  have hthird' : (k : ℝ) * (∑ q, Proj y i p q
        * (∑ r, Mmom y (fun i p => ∑ q, A p q * y i q) q r * y i r))
      = ∑ r, A p r * y i r := by
    rw [hthird, hP]
  simp only [Lop, hv, hthird']
  ring



/-! ### 中间矩引理 -/

/-- `∑ᵢ (A yᵢ)_p · yᵢq = A_pq · (n/k)`（用紧框架）。 -/
theorem sum_Ay_times_y (y : Fin n → Fin k → ℝ) (hfr : Frame y) (A : Matrix (Fin k) (Fin k) ℝ)
    (p q : Fin k) :
    ∑ i, (∑ r, A p r * y i r) * y i q = A p q * ((n : ℝ) / (k : ℝ)) := by
  classical
  have hexp : ∀ i : Fin n, (∑ r, A p r * y i r) * y i q = ∑ r, A p r * (y i r * y i q) := by
    intro i; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
  simp only [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ r : Fin k, ∑ i, A p r * (y i r * y i q)
      = A p r * (if r = q then (n : ℝ) / (k : ℝ) else 0) := by
    intro r; rw [← Finset.mul_sum, hfr.tight r q]
  simp only [hinner, sum_ite_mul_right (f := fun r => A p r) ((n : ℝ) / (k : ℝ)) q]

/-- `∑ᵢ (A yᵢ)_q = 0`（用中心化）。 -/
theorem sum_Ay_eq_zero (y : Fin n → Fin k → ℝ) (hfr : Frame y) (A : Matrix (Fin k) (Fin k) ℝ)
    (q : Fin k) :
    ∑ i, (∑ r, A q r * y i r) = 0 := by
  rw [show (∑ i, ∑ r, A q r * y i r) = ∑ r, A q r * ∑ i, y i r from by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]]
  simp only [hfr.meanzero, mul_zero, Finset.sum_const_zero]

/-- 三阶矩的缩并：`∑ᵢ yᵢp (yᵢq (A yᵢ)_q) = 0`。 -/
theorem sum_third_contract (y : Fin n → Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (h3 : ∀ p q r : Fin k, ∑ i, y i p * y i q * y i r = 0) (p q : Fin k) :
    ∑ i, y i p * y i q * (∑ r, A q r * y i r) = 0 := by
  have hexp : ∀ i : Fin n, y i p * y i q * (∑ r, A q r * y i r)
      = ∑ r, (y i p * y i q * y i r) * A q r := by
    intro i; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  simp only [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ r : Fin k, ∑ i, (y i p * y i q * y i r) * A q r
      = (∑ i, y i p * y i q * y i r) * A q r := fun r => by rw [Finset.sum_mul]
  simp only [hinner, h3 p q, zero_mul, Finset.sum_const_zero]

/-- `Vᵢp = (A yᵢ)_p − yᵢp (yᵢᵀA yᵢ)`，即 `Pᵢ(A yᵢ)` 的展开。 -/
theorem Proj_apply_sym (y : Fin n → Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (i : Fin n) (p : Fin k) :
    ∑ q, Proj y i p q * (∑ r, A q r * y i r)
      = (∑ r, A p r * y i r) - y i p * (∑ a, ∑ c, y i a * A a c * y i c) := by
  classical
  rw [show (∑ q, Proj y i p q * (∑ r, A q r * y i r))
        = ∑ q, ((if p = q then (1 : ℝ) else 0) * (∑ r, A q r * y i r)
            - y i p * y i q * (∑ r, A q r * y i r)) from
      Finset.sum_congr rfl fun q _ => by simp only [Proj]; ring]
  rw [Finset.sum_sub_distrib]
  have h2 : ∑ q, (if p = q then (1 : ℝ) else 0) * (∑ r, A q r * y i r)
      = ∑ r, A p r * y i r := by
    rw [show (∑ q, (if p = q then (1 : ℝ) else 0) * (∑ r, A q r * y i r))
          = ∑ q, ∑ r, (if p = q then (1 : ℝ) else 0) * (A q r * y i r) from
        Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sum_ite_mul (f := fun q => A q r * y i r) p]
  have h3 : ∑ q, y i p * y i q * (∑ r, A q r * y i r)
      = y i p * ∑ q, y i q * (∑ r, A q r * y i r) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [h2, h3]
  congr 1
  have e1 : ∀ q : Fin k, y i q * (∑ r, A q r * y i r) = ∑ r, y i q * A q r * y i r := by
    intro q; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  simp only [e1]

/-! ### 情形 `vᵢ = Pᵢ b`，特征值 `a(k−1)/k − 1` -/

/-- `v̄ = (k−1)/k · b`（`vᵢ = Pᵢ b`，用紧框架）。 -/
theorem vbar_Pb (y : Fin n → Fin k → ℝ) (hfr : Frame y) (b : Fin k → ℝ)
    (hn : 0 < n) (hk : 0 < k) (p : Fin k) :
    vbar (fun i p => ∑ q, Proj y i p q * b q) p = ((k : ℝ) - 1) / (k : ℝ) * b p := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp only [vbar]
  have hs1 : ∑ i, ∑ q, Proj y i p q * b q = ∑ q, b q * ∑ i, Proj y i p q := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs1]
  simp only [sum_Proj_i y hfr]
  have hs2 : ∑ q : Fin k, b q * (((n : ℝ) - (n : ℝ) / (k : ℝ)) * (if p = q then (1 : ℝ) else 0))
      = ((n : ℝ) - (n : ℝ) / (k : ℝ)) * b p := by
    rw [show (∑ q : Fin k, b q * (((n : ℝ) - (n : ℝ) / (k : ℝ))
            * (if p = q then (1 : ℝ) else 0)))
          = ((n : ℝ) - (n : ℝ) / (k : ℝ)) * ∑ q, (if p = q then (1 : ℝ) else 0) * b q from by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring]
    rw [sum_ite_mul (f := b) p]
  rw [hs2]
  field_simp

/-- `M = 0`（`vᵢ = Pᵢ b`，用三阶矩为零）。 -/
theorem Mmom_Pb (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ∀ p q r : Fin k, ∑ i, y i p * y i q * y i r = 0) (b : Fin k → ℝ)
    (hn : 0 < n) (p q : Fin k) :
    Mmom y (fun i p => ∑ q, Proj y i p q * b q) p q = 0 := by
  classical
  simp only [Mmom]
  have hexp : ∀ i : Fin n, (∑ q', Proj y i p q' * b q') * y i q
      = ∑ q', b q' * (Proj y i p q' * y i q) := by
    intro i; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q' _ => by ring
  simp only [hexp]
  have hs : ∑ i, ∑ q', b q' * (Proj y i p q' * y i q)
      = ∑ q', b q' * ∑ i, (Proj y i p q' * y i q) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [Finset.mul_sum]
  rw [hs]
  have hzero : ∀ q' : Fin k, ∑ i, Proj y i p q' * y i q = 0 :=
    fun q' => sum_Proj_times_y y hfr h3 p q' q
  simp only [hzero, mul_zero, Finset.sum_const_zero, mul_zero]

/-- **情形 `vᵢ = Pᵢ b`：`𝓛V = (a(k−1)/k − 1)·V`**。 -/
theorem Lop_Pb (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ∀ p q r : Fin k, ∑ i, y i p * y i q * y i r = 0) (b : Fin k → ℝ)
    (a : ℝ) (hk : 0 < k) (hn : 0 < n) :
    ∀ i p, Lop y (fun i p => ∑ q, Proj y i p q * b q) a i p
      = (a * ((k : ℝ) - 1) / (k : ℝ) - 1) * (∑ q, Proj y i p q * b q) := by
  intro i p
  have hv : ∑ q, Proj y i p q * vbar (fun i p => ∑ q, Proj y i p q * b q) q
      = ((k : ℝ) - 1) / (k : ℝ) * ∑ q, Proj y i p q * b q := by
    have : ∀ q, vbar (fun i p => ∑ q, Proj y i p q * b q) q = ((k : ℝ) - 1) / (k : ℝ) * b q :=
      fun q => vbar_Pb y hfr b hn hk q
    simp only [this]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hM : ∀ q r, Mmom y (fun i p => ∑ q, Proj y i p q * b q) q r = 0 :=
    fun q r => Mmom_Pb y hfr h3 b hn q r
  have ht : (k : ℝ) * (∑ q, Proj y i p q
        * (∑ r, Mmom y (fun i p => ∑ q, Proj y i p q * b q) q r * y i r)) = 0 := by
    simp only [hM, zero_mul, Finset.sum_const_zero, mul_zero]
  simp only [Lop, hv, ht]
  ring

/-! ### 情形 `vᵢ = Pᵢ A yᵢ`（`A` 对称无迹），特征值 `k/(k+2) − 1` -/

/-- `v̄ = 0`（`vᵢ = Pᵢ A yᵢ`，用中心化与三阶矩为零）。 -/
theorem vbar_PAy (y : Fin n → Fin k → ℝ) (hfr : Frame y) (A : Matrix (Fin k) (Fin k) ℝ)
    (h3 : ∀ p q r : Fin k, ∑ i, y i p * y i q * y i r = 0) (hn : 0 < n) (p : Fin k) :
    vbar (fun i p => ∑ q, Proj y i p q * (∑ r, A q r * y i r)) p = 0 := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [vbar]
  have hterm : ∀ i : Fin n, (∑ q, Proj y i p q * (∑ r, A q r * y i r))
      = (∑ q, A p q * y i q) - y i p * (∑ a, ∑ c, y i a * A a c * y i c) :=
    fun i => Proj_apply_sym y A i p
  simp only [hterm]
  rw [Finset.sum_sub_distrib]
  have hfirst : ∑ i, (∑ q, A p q * y i q) = 0 := by
    rw [show (∑ i, ∑ q, A p q * y i q) = ∑ q, A p q * ∑ i, y i q from by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]]
    simp only [hfr.meanzero, mul_zero, Finset.sum_const_zero]
  have hsecond : ∑ i, y i p * (∑ a, ∑ c, y i a * A a c * y i c) = 0 := by
    have hexp : ∀ i : Fin n, y i p * (∑ a, ∑ c, y i a * A a c * y i c)
        = ∑ a, ∑ c, (y i p * y i a * y i c) * A a c := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    simp only [hexp]
    rw [sum_swap3' (α := Fin n) (β := Fin k) (γ := Fin k)
      (F := fun i a c => (y i p * y i a * y i c) * A a c)]
    have hz : ∀ a c : Fin k, ∑ i, (y i p * y i a * y i c) * A a c = 0 := by
      intro a c
      have h := h3 p a c
      rw [← Finset.sum_mul, h, zero_mul]
    simp only [hz, Finset.sum_const_zero]
  rw [hfirst, hsecond, sub_zero, mul_zero]

/-- `M = A/(k+2)`（`vᵢ = Pᵢ A yᵢ`，用三阶矩为零与四阶矩公式）。 -/
theorem Mmom_PAy (y : Fin n → Fin k → ℝ) (hfr : Frame y) (A : Matrix (Fin k) (Fin k) ℝ)
    (h3 : ∀ p q r : Fin k, ∑ i, y i p * y i q * y i r = 0)
    (h4 : ∀ p q : Fin k, ∑ i, (∑ a, ∑ c, y i a * A a c * y i c) * y i p * y i q
      = (n : ℝ) * (2 * A p q + (∑ a, A a a) * (if p = q then (1 : ℝ) else 0))
          / ((k : ℝ) * ((k : ℝ) + 2)))
    (htr : ∑ a, A a a = 0) (hn : 0 < n) (hk : 0 < k) (p q : Fin k) :
    Mmom y (fun i p => ∑ q, Proj y i p q * (∑ r, A q r * y i r)) p q
      = A p q / ((k : ℝ) + 2) := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  simp only [Mmom]
  have hterm : ∀ i : Fin n, (∑ q', Proj y i p q' * (∑ r, A q' r * y i r)) * y i q
      = (∑ q', A p q' * y i q') * y i q
        - y i p * (∑ a, ∑ c, y i a * A a c * y i c) * y i q := by
    intro i
    rw [Proj_apply_sym y A i p]
    ring
  simp only [hterm, Finset.sum_sub_distrib]
  have hf : ∑ i, (∑ q', A p q' * y i q') * y i q = A p q * ((n : ℝ) / (k : ℝ)) :=
    sum_Ay_times_y y hfr A p q
  have hs : ∑ i, y i p * (∑ a, ∑ c, y i a * A a c * y i c) * y i q
      = (n : ℝ) * (2 * A p q + (∑ a, A a a) * (if p = q then (1 : ℝ) else 0))
          / ((k : ℝ) * ((k : ℝ) + 2)) := by
    rw [← h4 p q]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hf, hs, htr]
  field_simp
  ring

/-- **情形 `vᵢ = Pᵢ A yᵢ`（`Aᵀ = A`、`tr A = 0`）：`𝓛V = (k/(k+2) − 1)·V`**。 -/
theorem Lop_PAy (y : Fin n → Fin k → ℝ) (hfr : Frame y) (A : Matrix (Fin k) (Fin k) ℝ)
    (h3 : ∀ p q r : Fin k, ∑ i, y i p * y i q * y i r = 0)
    (h4 : ∀ p q : Fin k, ∑ i, (∑ a, ∑ c, y i a * A a c * y i c) * y i p * y i q
      = (n : ℝ) * (2 * A p q + (∑ a, A a a) * (if p = q then (1 : ℝ) else 0))
          / ((k : ℝ) * ((k : ℝ) + 2)))
    (htr : ∑ a, A a a = 0) (a : ℝ) (hk : 0 < k) (hn : 0 < n) :
    ∀ i p, Lop y (fun i p => ∑ q, Proj y i p q * (∑ r, A q r * y i r)) a i p
      = ((k : ℝ) / ((k : ℝ) + 2) - 1)
          * (∑ q, Proj y i p q * (∑ r, A q r * y i r)) := by
  intro i p
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hv : ∑ q, Proj y i p q
        * vbar (fun i p => ∑ q, Proj y i p q * (∑ r, A q r * y i r)) q = 0 := by
    have : ∀ q, vbar (fun i p => ∑ q, Proj y i p q * (∑ r, A q r * y i r)) q = 0 :=
      fun q => vbar_PAy y hfr A h3 hn q
    simp only [this, mul_zero, Finset.sum_const_zero]
  have hthird : (k : ℝ) * (∑ q, Proj y i p q
        * (∑ r, Mmom y (fun i p => ∑ q, Proj y i p q * (∑ r, A q r * y i r)) q r * y i r))
      = ((k : ℝ) / ((k : ℝ) + 2))
          * (∑ q, Proj y i p q * (∑ r, A q r * y i r)) := by
    have hM : ∀ q r, Mmom y (fun i p => ∑ q, Proj y i p q * (∑ r, A q r * y i r)) q r
        = A q r / ((k : ℝ) + 2) := fun q r => Mmom_PAy y hfr A h3 h4 htr hn hk q r
    simp only [hM]
    have hq : ∀ q : Fin k, (∑ r, A q r / ((k : ℝ) + 2) * y i r)
        = ((k : ℝ) + 2)⁻¹ * (∑ r, A q r * y i r) := by
      intro q
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    simp only [hq]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    field_simp
  simp only [Lop, hv, hthird]
  ring

end SDPFormal
