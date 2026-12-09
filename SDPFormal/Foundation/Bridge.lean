/-
把 Lemma 4.2 的构造与 Prop 4.4 的谱计算接起来。

Lemma 4.2 构造的框架满足全部四阶矩条件；Prop 4.4 的谱计算需要
三阶矩为零、以及对称矩阵的混合四阶矩
  `∑ᵢ (yᵢᵀAyᵢ) yᵢp yᵢq = n(2A_pq + trA·δ_pq)/(k(k+2))`。

本文件证明：`FourthMoment y`（连同 `A` 的对称性）⟹ 上述混合四阶矩恒等式。
于是 `Lop_PAy` 的额外假设 `h4` 可由 Lemma 4.2 的四阶矩条件提供，
谱结果不再依赖任何未证假设。

组合核心是三条 δ 求和恒等式：
  `∑_a ∑_c A_ac (δ_ac δ_pq) = δ_pq · tr A`
  `∑_a ∑_c A_ac (δ_ap δ_cq) = A_pq`
  `∑_a ∑_c A_ac (δ_aq δ_cp) = A_qp`
-/
import SDPFormal.Frames.FourTwo
import SDPFormal.Frames.FourThree
import SDPFormal.Spectrum.PropFourFour

/-!
Module `SDPFormal.Foundation.Bridge`: Bridge between the Lemma 4.2 construction and the Prop 4.4 spectrum.

See `SDPFormal/Foundation/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

/-- 由矩条件构造 `Frame`。 -/
theorem Frame_of_moment (y : Fin n → Fin k → ℝ) (hu : UnitRows y)
    (hm : ∀ p, ∑ i, y i p = 0)
    (ht : ∀ p q, ∑ i, y i p * y i q = (n : ℝ) / (k : ℝ) * (if p = q then (1 : ℝ) else 0)) :
    Frame y := by
  refine ⟨hu, hm, ?_⟩
  intro p q
  rw [ht p q]
  by_cases h : p = q <;> simp [h]

/-- 四阶矩条件（与 Lemma 4.2 的结论一致）。 -/
def FourthMoment (y : Fin n → Fin k → ℝ) : Prop :=
  ∀ p q l m : Fin k, ∑ i, y i p * y i q * y i l * y i m
    = (n : ℝ) / ((k : ℝ) * ((k : ℝ) + 2))
        * ((if p = q then (1 : ℝ) else 0) * (if l = m then (1 : ℝ) else 0)
          + (if p = l then (1 : ℝ) else 0) * (if q = m then (1 : ℝ) else 0)
          + (if p = m then (1 : ℝ) else 0) * (if q = l then (1 : ℝ) else 0))

/-- 三阶矩条件（与 Lemma 4.2 的结论一致）。 -/
def ThirdMoment (y : Fin n → Fin k → ℝ) : Prop :=
  ∀ p q l : Fin k, ∑ i, y i p * y i q * y i l = 0

/-! ### δ 求值的辅助引理 -/

/-- `∑ x, f x * (δ_{p,x} · d) = f p · d`。 -/
private theorem sum_ite_mul_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι) (f : ι → ℝ) (d : ℝ) :
    ∑ x, f x * ((if p = x then (1 : ℝ) else 0) * d) = f p * d := by
  have h1 : ∀ x : ι, f x * ((if p = x then (1 : ℝ) else 0) * d)
      = if p = x then f x * d else 0 := by
    intro x; by_cases h : p = x <;> simp [h]
  simp only [h1]
  rw [Finset.sum_ite_eq]
  simp

/-- `∑ a ∑ c, A_ac (δ_ac · d) = (tr A) · d`。 -/
private theorem sum_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (d : ℝ) :
    ∑ a, ∑ c, A a c * ((if a = c then (1 : ℝ) else 0) * d) = (∑ a, A a a) * d := by
  have h1 : ∀ a : ι, (∑ c, A a c * ((if a = c then (1 : ℝ) else 0) * d)) = A a a * d :=
    fun a => sum_ite_mul_const a (fun c => A a c) d
  simp only [h1]
  rw [Finset.sum_mul]

/-- `∑ a ∑ c, A_ac (δ_{a,p} δ_{c,q}) = A_pq`。 -/
private theorem sum_pin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (p q : ι) :
    ∑ a, ∑ c, A a c * ((if a = p then (1 : ℝ) else 0) * (if c = q then (1 : ℝ) else 0))
      = A p q := by
  have h1 : ∀ a c : ι, A a c * ((if a = p then (1 : ℝ) else 0) * (if c = q then (1 : ℝ) else 0))
      = if a = p then (if c = q then A a c else 0) else 0 := by
    intro a c; by_cases h : a = p <;> simp [h]
  simp only [h1]
  have h2 : ∀ a : ι, (∑ c, if a = p then (if c = q then A a c else 0) else 0)
      = if a = p then (∑ c, if c = q then A a c else 0) else 0 := by
    intro a
    by_cases h : a = p <;> simp [h]
  simp only [h2]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-! ### 主定理：混合四阶矩 -/

/-- **混合四阶矩恒等式**：由 `FourthMoment` 推出 Prop 4.4 所需的对称矩阵形式。 -/
theorem h4_of_fourth (y : Fin n → Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (hAsym : ∀ a c, A a c = A c a) (h4m : FourthMoment (n := n) y)
    (p q : Fin k) :
    ∑ i, (∑ a, ∑ c, y i a * A a c * y i c) * y i p * y i q
      = (n : ℝ) * (2 * A p q + (∑ a, A a a) * (if p = q then (1 : ℝ) else 0))
          / ((k : ℝ) * ((k : ℝ) + 2)) := by
  classical
  -- 第一步：把每行的二次型展开，`A_ac` 提到外层
  have hstep1 : ∀ i : Fin n, (∑ a, ∑ c, y i a * A a c * y i c) * y i p * y i q
      = ∑ a, ∑ c, A a c * (y i a * y i c * y i p * y i q) := by
    intro i
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  simp only [hstep1]
  -- 第二步：换序，把 `∑_i` 移到内层
  have hswap : ∑ i : Fin n, ∑ a : Fin k, ∑ c : Fin k,
        A a c * (y i a * y i c * y i p * y i q)
      = ∑ a : Fin k, ∑ c : Fin k, A a c * (∑ i, y i a * y i c * y i p * y i q) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap]
  -- 第三步：代入四阶矩条件
  have hsub : ∀ a c : Fin k, A a c * (∑ i, y i a * y i c * y i p * y i q)
      = A a c * ((n : ℝ) / ((k : ℝ) * ((k : ℝ) + 2))
          * ((if a = c then (1 : ℝ) else 0) * (if p = q then (1 : ℝ) else 0)
            + (if a = p then (1 : ℝ) else 0) * (if c = q then (1 : ℝ) else 0)
            + (if a = q then (1 : ℝ) else 0) * (if c = p then (1 : ℝ) else 0))) := by
    intro a c
    rw [h4m a c p q]
  simp only [hsub]
  -- 第四步：把常数 `n/(k(k+2))` 提到双重和外面
  have hpull : ∑ a : Fin k, ∑ c : Fin k, A a c * ((n : ℝ) / ((k : ℝ) * ((k : ℝ) + 2))
        * ((if a = c then (1 : ℝ) else 0) * (if p = q then (1 : ℝ) else 0)
          + (if a = p then (1 : ℝ) else 0) * (if c = q then (1 : ℝ) else 0)
          + (if a = q then (1 : ℝ) else 0) * (if c = p then (1 : ℝ) else 0)))
      = (n : ℝ) / ((k : ℝ) * ((k : ℝ) + 2))
        * ∑ a : Fin k, ∑ c : Fin k, A a c *
            ((if a = c then (1 : ℝ) else 0) * (if p = q then (1 : ℝ) else 0)
              + (if a = p then (1 : ℝ) else 0) * (if c = q then (1 : ℝ) else 0)
              + (if a = q then (1 : ℝ) else 0) * (if c = p then (1 : ℝ) else 0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [hpull]
  -- 第五步：组合恒等式
  have hcomb : ∑ a : Fin k, ∑ c : Fin k, A a c *
        ((if a = c then (1 : ℝ) else 0) * (if p = q then (1 : ℝ) else 0)
          + (if a = p then (1 : ℝ) else 0) * (if c = q then (1 : ℝ) else 0)
          + (if a = q then (1 : ℝ) else 0) * (if c = p then (1 : ℝ) else 0))
      = (if p = q then (1 : ℝ) else 0) * (∑ a, A a a) + A p q + A q p := by
    have hpt : ∀ a c : Fin k, A a c *
          ((if a = c then (1 : ℝ) else 0) * (if p = q then (1 : ℝ) else 0)
            + (if a = p then (1 : ℝ) else 0) * (if c = q then (1 : ℝ) else 0)
            + (if a = q then (1 : ℝ) else 0) * (if c = p then (1 : ℝ) else 0))
        = A a c * ((if a = c then (1 : ℝ) else 0) * (if p = q then (1 : ℝ) else 0))
          + A a c * ((if a = p then (1 : ℝ) else 0) * (if c = q then (1 : ℝ) else 0))
          + A a c * ((if a = q then (1 : ℝ) else 0) * (if c = p then (1 : ℝ) else 0)) := by
      intro a c; ring
    simp only [hpt]
    have hinner : ∀ a : Fin k,
        (∑ c : Fin k, (A a c * ((if a = c then (1 : ℝ) else 0) * (if p = q then (1 : ℝ) else 0))
          + A a c * ((if a = p then (1 : ℝ) else 0) * (if c = q then (1 : ℝ) else 0))
          + A a c * ((if a = q then (1 : ℝ) else 0) * (if c = p then (1 : ℝ) else 0))))
        = (∑ c, A a c * ((if a = c then (1 : ℝ) else 0) * (if p = q then (1 : ℝ) else 0)))
          + (∑ c, A a c * ((if a = p then (1 : ℝ) else 0) * (if c = q then (1 : ℝ) else 0)))
          + (∑ c, A a c * ((if a = q then (1 : ℝ) else 0) * (if c = p then (1 : ℝ) else 0))) := by
      intro a
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [sum_diag, sum_pin A p q, sum_pin A q p]
    ring
  rw [hcomb, hAsym q p]
  -- 第六步：纯算术收尾
  rw [div_eq_mul_inv]
  ring

/-- **`Lop_PAy` 的无条件版本**：混合四阶矩由 `FourthMoment` 提供，
不再需要逐矩阵假设 `h4`。此时 `A` 只需对称且无迹。 -/
theorem Lop_PAy_of_fourth (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (A : Matrix (Fin k) (Fin k) ℝ) (hAsym : ∀ a c, A a c = A c a)
    (htr : ∑ a, A a a = 0) (a : ℝ) (hk : 0 < k) (hn : 0 < n) :
    ∀ i p, Lop y (fun i p => ∑ q, Proj y i p q * (∑ r, A q r * y i r)) a i p
      = ((k : ℝ) / ((k : ℝ) + 2) - 1)
          * (∑ q, Proj y i p q * (∑ r, A q r * y i r)) :=
  Lop_PAy y hfr A h3 (fun p q => h4_of_fourth y A hAsym h4m p q) htr a hk hn

end SDPFormal
