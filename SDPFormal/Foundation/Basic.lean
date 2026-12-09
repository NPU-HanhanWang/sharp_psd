/-
Copyright: 形式化骨架，对应论文
  "Sharp Curvature Guarantees and a Cost-Rank Threshold
   for Positive Semidefinite Optimization over Products of Spheres"

本文件：论文中所有对象在 Lean 4 + Mathlib 中的精确定义。
记号与论文一致。
-/
module

public import Mathlib

/-!
Module `SDPFormal.Foundation.Basic`: Formal skeleton and core objects for SDP over products of spheres.

See `SDPFormal/Foundation/README.md` for the group layout.
-/

open Finset

namespace SDPFormal

@[expose] public section

variable {n k m : ℕ}

/-! ### 基本对象 -/

/-- `Y ∈ ℝ^{n×k}` 的第 `i` 行，即论文中的 `y_i ∈ ℝ^k`。-/
abbrev Row (y : Fin n → Fin k → ℝ) (i : Fin n) : Fin k → ℝ := y i

/-- `M_k`：所有行向量为单位向量的 `n×k` 矩阵，即球面乘积
`𝕊^{k-1} × ⋯ × 𝕊^{k-1}`。-/
def UnitRows (y : Fin n → Fin k → ℝ) : Prop := ∀ i, ∑ p, (y i p) ^ 2 = 1

/-- `S = Y Yᵀ`，第 `(i,j)` 元为 `y_i ⬝ y_j`。-/
noncomputable def gram (y : Fin n → Fin k → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ p, y i p * y j p

/-- Frobenius 内积 `⟨A,B⟩ = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ`。-/
noncomputable def frob {a b : ℕ} (A B : Matrix (Fin a) (Fin b) ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

/-- 目标函数 `F_Q(Y) = ⟨Q, YYᵀ⟩`。-/
noncomputable def Fval (Q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, Q i j * gram y i j

/-- `(QY)_i`，`Q Y` 的第 `i` 行。-/
noncomputable def QYrow (Q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ)
    (i : Fin n) : Fin k → ℝ :=
  fun p => ∑ j, Q i j * y j p

/-- `d_i = y_iᵀ (QY)_i`（论文式 (2)）。-/
noncomputable def dval (Q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ)
    (i : Fin n) : ℝ :=
  ∑ p, y i p * QYrow Q y i p

/-- `D = Diag(d)`（论文式 (2)）。-/
noncomputable def Dmat (Q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (dval Q y)

/-- 切空间 `T_Y M_k = {V : y_iᵀ v_i = 0 ∀ i}` 的成员判定。-/
def IsTangent (y V : Fin n → Fin k → ℝ) : Prop := ∀ i, ∑ p, y i p * V i p = 0

/-- 切向量 `V` 处的二次形式 `⟨V, (Q − D) V⟩`。
这是论文式 (3) 中 Riemannian Hessian 二次形式的代数表达。-/
noncomputable def hessForm (Q : Matrix (Fin n) (Fin n) ℝ) (y V : Fin n → Fin k → ℝ) : ℝ :=
  (∑ i, ∑ p, V i p * (∑ j, Q i j * V j p)) - ∑ i, dval Q y i * ∑ p, (V i p) ^ 2

/-- `τ`-凹点：论文式 (3) 的二次形式版本。
对一切切向量 `V`，`⟨V,(Q−D)V⟩ ≤ (τ/2)‖V‖²`。
（论文中此条件等价于 Riemannian Hessian 在切空间上 `⪯ τI`。）-/
def TauConcave (Q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ) (τ : ℝ) : Prop :=
  ∀ V, IsTangent y V → hessForm Q y V ≤ τ / 2 * ∑ i, ∑ p, (V i p) ^ 2

/-- 椭圆体（elliptope）可行域：`X ⪰ 0` 且对角元全为 1。-/
def Elliptope (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ ∀ i, X i i = 1

/-- `⟨Q, X⟩`。-/
noncomputable def frobSq (Q X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, Q i j * X i j

end

end SDPFormal
