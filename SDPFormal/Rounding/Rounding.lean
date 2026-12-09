/-
Copyright: 形式化骨架，对应论文
  "Sharp Curvature Guarantees and a Cost-Rank Threshold
   for Positive Semidefinite Optimization over Products of Spheres"

§5 宽度二的取整保证。

* **Lemma 5.1**（Circle rounding）
* **Corollary 5.2**（Width-two framework guarantee）

## 数学内容与形式化边界

论文 Lemma 5.1：对 `k = 2`，写 `y_i = (cos θ_i, sin θ_i)`，对均匀
`φ ∈ [0, 2π)` 令 `x_i(φ) = sign cos(θ_i − φ)`，则对 `Q ⪰ 0`、`Y ∈ M_2`
  `E_φ[ x(φ)ᵀ Q x(φ) ] ≥ (8/π²) F_Q(Y)`。

证明的三步：
1. `sign(cos t)` 的 Fourier 级数给出自相关
   `K(t) = (8/π²) ∑_{m odd} cos(m t)/m²`，且
   `K(θ_i − θ_j) = E_φ[ x_i(φ) x_j(φ) ]`。
   ——这是**纯分析**部分（Fourier 级数 / 积分换序）。
2. 对每个 `m`，矩阵 `(cos(m(θ_i−θ_j)))_{ij}` 是 PSD 的，故与 `Q ⪰ 0`
   的内积非负：`R_m := ∑_{ij} Q_{ij} cos(m(θ_i−θ_j)) ≥ 0`。
   ——这部分是**纯代数**，本文件完整证明（`harm_nonneg`）。
3. 第一次调和 `R_1 = ∑_{ij} Q_{ij} cos(θ_i−θ_j) = F_Q(Y)`；
   其余项非负，只保留 `m = 1` 即得结论。
   ——`R_1 = F_Q(Y)` 是**纯代数/三角恒等式**，本文件完整证明（`harm_one`）。

第 1 步（Fourier 自相关展开）已由 `TriangleFourier.lean` 与
`Autocorr.lean` **完整证明**（`triangle_wave_fourier` / `autocorr_integral`），
本文件只保留纯代数部分（`harm_nonneg` / `harm_one` / `gram_circle`）。
无条件的 `lemma_5_1` 与 `corollary_5_2` 见 `RoundMain.lean`；
早期的条件版 `_reduced` 已删除，不再出现在导入图中。
-/
import SDPFormal.Foundation.Basic
import SDPFormal.Curvature.Theorem22

/-!
Module `SDPFormal.Rounding.Rounding`: Formal skeleton of the rounding argument.

See `SDPFormal/Rounding/README.md` for the group layout.
-/

open Finset
open scoped BigOperators

namespace SDPFormal

variable {n m : ℕ}

/-! ### 单位圆上的行与调和量 -/

/-- 单位圆上的行 `y_i = (cos θ_i, sin θ_i)`（`k = 2`）。 -/
noncomputable def circleRow (θ : Fin n → ℝ) (i : Fin n) : Fin 2 → ℝ :=
  ![Real.cos (θ i), Real.sin (θ i)]

/-- 第 `m` 次调和量 `R_m = ∑_{ij} Q_{ij} cos(m(θ_i − θ_j))`。
`m = 1` 时即为 `F_Q(Y)`（见 `harm_one`）。 -/
noncomputable def harm (Q : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ i, ∑ j, Q i j * Real.cos ((m : ℝ) * (θ i - θ j))

/-! ### 三角恒等式：`cos(θ_i − θ_j) = y_i ⬝ y_j` -/

/-- `gram (circleRow θ) i j = cos(θ_i − θ_j)`。 -/
theorem gram_circle (θ : Fin n → ℝ) (i j : Fin n) :
    gram (circleRow θ) i j = Real.cos (θ i - θ j) := by
  unfold gram circleRow
  rw [Fin.sum_univ_two]
  simp
  rw [Real.cos_sub]

/-! ### 第一次调和给出目标函数 -/

/-- `R_1 = F_Q(Y)`：`∑_{ij} Q_{ij} cos(θ_i − θ_j) = F_Q(circleRow θ)`。 -/
theorem harm_one (Q : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    harm Q θ 1 = Fval Q (circleRow θ) := by
  unfold harm Fval
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show ((1 : ℕ) : ℝ) * (θ i - θ j) = θ i - θ j by norm_num, gram_circle]

/-! ### 每个调和量与 PSD 矩阵的内积非负

核心：`cos(m(θ_i − θ_j)) = c_i c_j + s_i s_j`，其中
`c_i = cos(m θ_i)`、`s_i = sin(m θ_i)`，故
`R_m = cᵀ Q c + sᵀ Q s ≥ 0`（`Q ⪰ 0`）。 -/

/-- `R_m ≥ 0`（对一切 `m`，`Q ⪰ 0`）。 -/
theorem harm_nonneg (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * Q i j * v j)
    (θ : Fin n → ℝ) (m : ℕ) : 0 ≤ harm Q θ m := by
  classical
  set c : Fin n → ℝ := fun i => Real.cos ((m : ℝ) * θ i)
  set s : Fin n → ℝ := fun i => Real.sin ((m : ℝ) * θ i)
  -- 把 cos(m(θ_i − θ_j)) 拆成 c_i c_j + s_i s_j
  have hcos : ∀ i j : Fin n,
      Real.cos ((m : ℝ) * (θ i - θ j)) = c i * c j + s i * s j := by
    intro i j
    rw [show (m : ℝ) * (θ i - θ j) = (m : ℝ) * θ i - (m : ℝ) * θ j by ring,
      Real.cos_sub]
  -- R_m 拆成两个二次型之和
  have hsplit : harm Q θ m
      = (∑ i, ∑ j, Q i j * c i * c j) + (∑ i, ∑ j, Q i j * s i * s j) := by
    unfold harm
    have step : ∀ i j : Fin n, Q i j * Real.cos ((m : ℝ) * (θ i - θ j))
        = Q i j * c i * c j + Q i j * s i * s j := by
      intro i j; rw [hcos]; ring
    simp only [step, Finset.sum_add_distrib]
  -- 两个二次型非负（Q ⪰ 0）
  have h1 : 0 ≤ ∑ i, ∑ j, Q i j * c i * c j := by
    have he := hQ c
    have heq : (∑ i, ∑ j, Q i j * c i * c j) = ∑ i, ∑ j, c i * Q i j * c j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [heq]; exact he
  have h2 : 0 ≤ ∑ i, ∑ j, Q i j * s i * s j := by
    have he := hQ s
    have heq : (∑ i, ∑ j, Q i j * s i * s j) = ∑ i, ∑ j, s i * Q i j * s j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [heq]; exact he
  rw [hsplit]; linarith

/-! ### `circleRow` 是单位行 -/

theorem unitRows_circleRow (θ : Fin n → ℝ) : UnitRows (circleRow θ) := by
  intro i
  show ∑ p, (circleRow θ i p) ^ 2 = 1
  rw [show (∑ p, (circleRow θ i p) ^ 2) = gram (circleRow θ) i i by
        unfold gram
        exact Finset.sum_congr rfl fun p _ => by ring]
  rw [gram_circle, sub_self, Real.cos_zero]

end SDPFormal
