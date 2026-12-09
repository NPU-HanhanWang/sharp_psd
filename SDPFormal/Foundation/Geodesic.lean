/-
Theorem 4.5（严格局部极大）的关键使能引理：
球面乘积 `M_k` 上二次目标 `F_Q(Y) = ⟨Q, YYᵀ⟩` 沿测地线的展开公式。

球面乘积 `M_k = 𝕊^{k-1} × ⋯ × 𝕊^{k-1}` 上过 `Y`、方向为 `U` 的测地线是

  `Y(t)_i = cos t · y_i + sin t · u_i`。

本文件证明（`Q` 对称）：

  F_Q(Y(t)) = cos²t · F_Q(Y) + 2 cos t sin t · ⟨QY, U⟩ + sin²t · F_Q(U),

其中 `⟨QY,U⟩ = ∑ᵢ ∑ⱼ Qᵢⱼ (yᵢ ⬝ uⱼ)`。

进而：在驻点 `(Q−D)Y = 0` 且 `U ∈ T_Y M_k`（`y_i ⬝ u_i = 0`）时交叉项消失：

  F_Q(Y(t)) = cos²t · F_Q(Y) + sin²t · F_Q(U),

这正是沿测地线的二阶 Taylor 展开；当 `F_Q(U) < F_Q(Y)` 且 `sin t ≠ 0` 时
得到严格下降，即严格局部极大。
-/
import SDPFormal.Foundation.Basic

/-!
Module `SDPFormal.Foundation.Geodesic`: Feasible great circles and derivatives along them.

See `SDPFormal/Foundation/README.md` for the group layout.
-/

open Finset

namespace SDPFormal

variable {n k : ℕ}

/-! ### 第一层：单行内积的逐点展开 -/

/-- 单个坐标 `p` 上的乘积展开：
`(c yᵢ + s uᵢ)·(c yⱼ + s uⱼ)` 展开成 `c² yᵢyⱼ + cs(yᵢuⱼ + uᵢyⱼ) + s² uᵢuⱼ`。 -/
theorem gram_geodesic (y u : Fin n → Fin k → ℝ) (t : ℝ) (i j : Fin n) :
    (∑ p, (Real.cos t * y i p + Real.sin t * u i p) *
         (Real.cos t * y j p + Real.sin t * u j p))
      = Real.cos t ^ 2 * (∑ p, y i p * y j p)
        + Real.cos t * Real.sin t * ((∑ p, y i p * u j p) + (∑ p, u i p * y j p))
        + Real.sin t ^ 2 * (∑ p, u i p * u j p) := by
  have hp : ∀ p : Fin k,
      (Real.cos t * y i p + Real.sin t * u i p) *
        (Real.cos t * y j p + Real.sin t * u j p)
      = Real.cos t ^ 2 * (y i p * y j p)
        + Real.cos t * Real.sin t * (y i p * u j p)
        + Real.cos t * Real.sin t * (u i p * y j p)
        + Real.sin t ^ 2 * (u i p * u j p) := by
    intro p; ring
  simp only [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-! ### 第二层：双层求和的线性性 -/

/-- 双层求和关于线性组合的分配律。 -/
theorem sum2_lin {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f g h : ι → κ → ℝ) (c d e : ℝ) :
    (∑ i, ∑ j, (c * f i j + d * g i j + e * h i j))
      = c * (∑ i, ∑ j, f i j) + d * (∑ i, ∑ j, g i j) + e * (∑ i, ∑ j, h i j) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-! ### 第三层：`F_Q(Y(t))` 的三项展开（不假设对称） -/

/-- **测地线展开（一般形式）**：把 `gram` 的展开代入 `F_Q`。
交叉项保留为 `cos t sin t · (⟨QY,U⟩ + ⟨QU,Y⟩)`，此处暂不利用对称性。 -/
theorem Fval_geodesic_expand (Q : Matrix (Fin n) (Fin n) ℝ)
    (y u : Fin n → Fin k → ℝ) (t : ℝ) :
    Fval Q (fun i p => Real.cos t * y i p + Real.sin t * u i p)
      = Real.cos t ^ 2 * Fval Q y
        + Real.cos t * Real.sin t *
            (∑ i, ∑ j, Q i j * ((∑ p, y i p * u j p) + (∑ p, u i p * y j p)))
        + Real.sin t ^ 2 * Fval Q u := by
  have key : ∀ i j : Fin n,
      gram (fun i p => Real.cos t * y i p + Real.sin t * u i p) i j
        = Real.cos t ^ 2 * gram y i j
          + Real.cos t * Real.sin t * ((∑ p, y i p * u j p) + (∑ p, u i p * y j p))
          + Real.sin t ^ 2 * gram u i j := by
    intro i j
    simp only [gram]
    exact gram_geodesic y u t i j
  have hL : (∑ i, ∑ j, Q i j * (Real.cos t ^ 2 * gram y i j
        + Real.cos t * Real.sin t * ((∑ p, y i p * u j p) + (∑ p, u i p * y j p))
        + Real.sin t ^ 2 * gram u i j))
      = Real.cos t ^ 2 * (∑ i, ∑ j, Q i j * gram y i j)
        + Real.cos t * Real.sin t *
            (∑ i, ∑ j, Q i j * ((∑ p, y i p * u j p) + (∑ p, u i p * y j p)))
        + Real.sin t ^ 2 * (∑ i, ∑ j, Q i j * gram u i j) := by
    rw [show (∑ i, ∑ j, Q i j * (Real.cos t ^ 2 * gram y i j
          + Real.cos t * Real.sin t * ((∑ p, y i p * u j p) + (∑ p, u i p * y j p))
          + Real.sin t ^ 2 * gram u i j))
        = ∑ i, ∑ j, (Real.cos t ^ 2 * (Q i j * gram y i j)
          + Real.cos t * Real.sin t *
              (Q i j * ((∑ p, y i p * u j p) + (∑ p, u i p * y j p)))
          + Real.sin t ^ 2 * (Q i j * gram u i j)) from by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring]
    exact sum2_lin (f := fun i j => Q i j * gram y i j)
      (g := fun i j => Q i j * ((∑ p, y i p * u j p) + (∑ p, u i p * y j p)))
      (h := fun i j => Q i j * gram u i j)
      (c := Real.cos t ^ 2) (d := Real.cos t * Real.sin t) (e := Real.sin t ^ 2)
  simp only [Fval, key]
  rw [hL]

/-! ### 交叉项的对称性 -/

/-- 对称 `Q` 使交叉项的两半相等：
`∑ᵢⱼ Qᵢⱼ (uᵢ ⬝ yⱼ) = ∑ᵢⱼ Qᵢⱼ (yᵢ ⬝ uⱼ)`。 -/
theorem cross_symm (Q : Matrix (Fin n) (Fin n) ℝ) (hQsym : ∀ i j, Q i j = Q j i)
    (y u : Fin n → Fin k → ℝ) :
    (∑ i, ∑ j, Q i j * (∑ p, u i p * y j p))
      = ∑ i, ∑ j, Q i j * (∑ p, y i p * u j p) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hQsym b a]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

/-! ### 主定理：`F_Q` 沿测地线的展开 -/

/-- **主定理**：`Q` 对称时，
`F_Q(Y(t)) = cos²t · F_Q(Y) + 2 cos t sin t · ⟨QY,U⟩ + sin²t · F_Q(U)`，
其中 `⟨QY,U⟩ = ∑ᵢ ∑ⱼ Qᵢⱼ (yᵢ ⬝ uⱼ)`。 -/
theorem Fval_geodesic (Q : Matrix (Fin n) (Fin n) ℝ) (hQsym : ∀ i j, Q i j = Q j i)
    (y u : Fin n → Fin k → ℝ) (t : ℝ) :
    Fval Q (fun i p => Real.cos t * y i p + Real.sin t * u i p)
      = Real.cos t ^ 2 * Fval Q y
        + 2 * Real.cos t * Real.sin t * (∑ i, ∑ j, Q i j * (∑ p, y i p * u j p))
        + Real.sin t ^ 2 * Fval Q u := by
  rw [Fval_geodesic_expand Q y u t]
  have hsplit : (∑ i, ∑ j, Q i j * ((∑ p, y i p * u j p) + (∑ p, u i p * y j p)))
      = (∑ i, ∑ j, Q i j * (∑ p, y i p * u j p))
        + (∑ i, ∑ j, Q i j * (∑ p, u i p * y j p)) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsplit, cross_symm Q hQsym y u]
  ring

/-! ### 驻点处交叉项为零 -/

/-- 在驻点 `(Q−D)Y = 0` 且 `U ∈ T_Y M_k` 时，交叉项 `⟨QY,U⟩ = 0`。 -/
theorem cross_zero (Q : Matrix (Fin n) (Fin n) ℝ) (hQsym : ∀ i j, Q i j = Q j i)
    (y u : Fin n → Fin k → ℝ)
    (hstat : ∀ i p, ∑ j, Q i j * y j p = dval Q y i * y i p)
    (htan : IsTangent y u) :
    (∑ i, ∑ j, Q i j * (∑ p, y i p * u j p)) = 0 := by
  -- 第一步：把内层积展开，得三重和
  have h1 : (∑ i, ∑ j, Q i j * (∑ p, y i p * u j p))
      = ∑ i, ∑ j, ∑ p, Q i j * (y i p * u j p) := by
    simp only [Finset.mul_sum]
  rw [h1]
  -- 第二步：换序成 `∑ j ∑ p ∑ i`
  have h2 : (∑ i, ∑ j, ∑ p, Q i j * (y i p * u j p))
      = ∑ j, ∑ p, ∑ i, Q i j * (y i p * u j p) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  rw [h2]
  -- 第三步：抽出公共因子 `u j p`
  have h3 : ∀ j p, (∑ i, Q i j * (y i p * u j p)) = (∑ i, Q i j * y i p) * u j p := by
    intro j p
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h3]
  -- 第四步：用对称性把 `Qᵢⱼ` 换成 `Qⱼᵢ`，再用驻点条件
  have h4 : ∀ j p,
      (∑ i, Q i j * y i p) * u j p = dval Q y j * y j p * u j p := by
    intro j p
    have hs : (∑ i, Q i j * y i p) = ∑ i, Q j i * y i p :=
      Finset.sum_congr rfl fun i _ => by rw [hQsym i j]
    rw [hs, hstat j p]
  simp only [h4]
  -- 第五步：抽出 `dᵢ`，用 `uᵢ ⊥ yᵢ` 得零
  have h5 : ∀ j, (∑ p, dval Q y j * y j p * u j p)
      = dval Q y j * ∑ p, y j p * u j p := by
    intro j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [h5]
  apply Finset.sum_eq_zero
  intro j _
  rw [htan j, mul_zero]

/-! ### 推论 1：驻点处交叉项消失 -/

/-- **推论 1**：在驻点 `(Q−D)Y = 0` 且 `U ∈ T_Y M_k` 时，
`F_Q(Y(t)) = cos²t · F_Q(Y) + sin²t · F_Q(U)`。 -/
theorem Fval_geodesic_stationary (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQsym : ∀ i j, Q i j = Q j i)
    (y u : Fin n → Fin k → ℝ) (t : ℝ)
    (hstat : ∀ i p, ∑ j, Q i j * y j p = dval Q y i * y i p)
    (htan : IsTangent y u) :
    Fval Q (fun i p => Real.cos t * y i p + Real.sin t * u i p)
      = Real.cos t ^ 2 * Fval Q y + Real.sin t ^ 2 * Fval Q u := by
  rw [Fval_geodesic Q hQsym y u t, cross_zero Q hQsym y u hstat htan]
  ring

/-! ### 推论 2：严格局部极大 -/

/-- **推论 2**：在驻点、`U ∈ T_Y M_k`、`sin t ≠ 0` 且 `F_Q(U) < F_Q(Y)` 时，
沿测地线严格下降：`F_Q(Y(t)) < F_Q(Y)`。

注：严格性要求 `sin t ≠ 0`（否则 `Y(t) = ±Y`，取等号）。 -/
theorem Fval_geodesic_strict (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQsym : ∀ i j, Q i j = Q j i)
    (y u : Fin n → Fin k → ℝ) (t : ℝ)
    (hstat : ∀ i p, ∑ j, Q i j * y j p = dval Q y i * y i p)
    (htan : IsTangent y u)
    (hsin : Real.sin t ≠ 0)
    (hdown : Fval Q u < Fval Q y) :
    Fval Q (fun i p => Real.cos t * y i p + Real.sin t * u i p) < Fval Q y := by
  rw [Fval_geodesic_stationary Q hQsym y u t hstat htan]
  have hpyth : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have hs2pos : 0 < Real.sin t ^ 2 := pow_two_pos_of_ne_zero hsin
  have hprod : 0 < Real.sin t ^ 2 * (Fval Q y - Fval Q u) :=
    mul_pos hs2pos (sub_pos.mpr hdown)
  have hc : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [hpyth]
  rw [hc]
  nlinarith [hprod]

end SDPFormal
