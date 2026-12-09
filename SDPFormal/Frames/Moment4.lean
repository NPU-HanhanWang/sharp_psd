/-
Proposition 4.4 的 `A` 子空间部分：`aField` 的单射性。

`aField y A` 是切向量场 `vᵢ = Pᵢ (A yᵢ)`。要证明 `A ↦ aField y A`
（限制在对称无迹矩阵上）是单射，只需两条二次型恒等式：

* `∑ᵢ |A yᵢ|² = (n/k) ‖A‖²_F`            —— 只用紧框架
* `∑ᵢ (yᵢᵀAyᵢ)² = n(2‖A‖²_F + (trA)²)/(k(k+2))` —— 用四阶矩

于是（`tr A = 0` 时）
  `ipField (aField A) (aField A) = ∑ᵢ (|Ayᵢ|² − (yᵢᵀAyᵢ)²) = n‖A‖²_F/(k+2)`，
故 `aField A = 0 ⟹ ‖A‖²_F = 0 ⟹ A = 0`。

第二条恒等式的关键：`h4_of_fourth` 直接给出矩阵
  `M_pq := ∑ᵢ (yᵢᵀAyᵢ) yᵢp yᵢq = n(2A_pq + trA·δ_pq)/(k(k+2))`，
而 `∑ᵢ (yᵢᵀAyᵢ)² = tr(A·M)`，避免了几重 δ 求和的展开。
-/
import SDPFormal.Foundation.Bridge
import SDPFormal.Spectrum.Orthogonality

/-!
Module `SDPFormal.Frames.Moment4`: The A-subspace of Prop 4.4 and injectivity of aField.

See `SDPFormal/Frames/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

/-- 矩阵的迹。 -/
noncomputable def trMat (A : Matrix (Fin k) (Fin k) ℝ) : ℝ := ∑ a, A a a

/-- 矩阵的 Frobenius 范数平方。 -/
noncomputable def fsq (A : Matrix (Fin k) (Fin k) ℝ) : ℝ := ∑ a, ∑ c, A a c * A a c

/-! ### 恒等式一：`∑ᵢ |A yᵢ|² = (n/k)‖A‖²_F` -/

theorem sum_Ay_sq (y : Fin n → Fin k → ℝ) (hfr : Frame y) (A : Matrix (Fin k) (Fin k) ℝ) :
    ∑ i, ∑ p, (∑ a, A p a * y i a) * (∑ c, A p c * y i c)
      = (n : ℝ) / (k : ℝ) * fsq A := by
  classical
  have hfac : ∀ i : Fin n, (∑ p, (∑ a, A p a * y i a) * (∑ c, A p c * y i c))
      = ∑ p, ∑ a, ∑ c, A p a * A p c * (y i a * y i c) := by
    intro i
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  simp only [hfac]
  have hswap : ∑ i : Fin n, ∑ p : Fin k, ∑ a : Fin k, ∑ c : Fin k,
        A p a * A p c * (y i a * y i c)
      = ∑ p : Fin k, ∑ a : Fin k, ∑ c : Fin k,
          A p a * A p c * (∑ i, y i a * y i c) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap]
  have hsub : ∀ p a c : Fin k, A p a * A p c * (∑ i, y i a * y i c)
      = A p a * A p c * (if a = c then (n : ℝ) / (k : ℝ) else 0) := by
    intro p a c
    rw [hfr.tight a c]
  simp only [hsub]
  have hdiag : ∀ p a : Fin k,
      (∑ c : Fin k, A p a * A p c * (if a = c then (n : ℝ) / (k : ℝ) else 0))
      = (n : ℝ) / (k : ℝ) * (A p a * A p a) := by
    intro p a
    have h : ∀ c : Fin k, A p a * A p c * (if a = c then (n : ℝ) / (k : ℝ) else 0)
        = if a = c then A p a * A p c * ((n : ℝ) / (k : ℝ)) else 0 := by
      intro c; by_cases hc : a = c <;> simp [hc]
    simp only [h]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    ring
  simp only [hdiag]
  rw [fsq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]

/-! ### 恒等式二：`∑ᵢ (yᵢᵀ A yᵢ)² = n(2‖A‖² + (trA)²)/(k(k+2))` -/

theorem sum_quad_sq (y : Fin n → Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (hAsym : ∀ a c, A a c = A c a) (h4m : FourthMoment (n := n) y) :
    ∑ i, (∑ a, ∑ c, y i a * A a c * y i c) * (∑ a, ∑ c, y i a * A a c * y i c)
      = (n : ℝ) / ((k : ℝ) * ((k : ℝ) + 2)) * (2 * fsq A + trMat A * trMat A) := by
  classical
  have hfac : ∀ i : Fin n,
      (∑ a, ∑ c, y i a * A a c * y i c) * (∑ a, ∑ c, y i a * A a c * y i c)
      = ∑ p, ∑ q, ((∑ a, ∑ c, y i a * A a c * y i c) * y i p * y i q) * A p q := by
    intro i
    have hA : (∑ a, ∑ c, y i a * A a c * y i c) = ∑ p, ∑ q, y i p * y i q * A p q := by
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
    calc (∑ a, ∑ c, y i a * A a c * y i c) * (∑ a, ∑ c, y i a * A a c * y i c)
        = (∑ a, ∑ c, y i a * A a c * y i c) * (∑ p, ∑ q, y i p * y i q * A p q) := by
            rw [hA]
      _ = ∑ p, ∑ q, (∑ a, ∑ c, y i a * A a c * y i c) * (y i p * y i q * A p q) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ p, ∑ q, ((∑ a, ∑ c, y i a * A a c * y i c) * y i p * y i q) * A p q := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  simp only [hfac]
  have hswap : ∑ i : Fin n, ∑ p : Fin k, ∑ q : Fin k,
        ((∑ a, ∑ c, y i a * A a c * y i c) * y i p * y i q) * A p q
      = ∑ p : Fin k, ∑ q : Fin k,
          (∑ i, (∑ a, ∑ c, y i a * A a c * y i c) * y i p * y i q) * A p q := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_mul]
  rw [hswap]
  have hsub : ∀ p q : Fin k,
      (∑ i, (∑ a, ∑ c, y i a * A a c * y i c) * y i p * y i q) * A p q
      = (n : ℝ) / ((k : ℝ) * ((k : ℝ) + 2))
          * (2 * (A p q * A p q) + trMat A * ((if p = q then (1 : ℝ) else 0) * A p q)) := by
    intro p q
    rw [h4_of_fourth y A hAsym h4m p q]
    simp only [trMat]
    ring
  simp only [hsub]
  have hpull : ∑ p : Fin k, ∑ q : Fin k,
        ((n : ℝ) / ((k : ℝ) * ((k : ℝ) + 2))
          * (2 * (A p q * A p q) + trMat A * ((if p = q then (1 : ℝ) else 0) * A p q)))
      = (n : ℝ) / ((k : ℝ) * ((k : ℝ) + 2))
          * ∑ p : Fin k, ∑ q : Fin k,
              (2 * (A p q * A p q) + trMat A * ((if p = q then (1 : ℝ) else 0) * A p q)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
  rw [hpull]
  have hZ : ∑ p : Fin k, ∑ q : Fin k,
        (2 * (A p q * A p q) + trMat A * ((if p = q then (1 : ℝ) else 0) * A p q))
      = 2 * fsq A + trMat A * trMat A := by
    have hsplit2 : ∀ p : Fin k,
        (∑ q : Fin k, (2 * (A p q * A p q) + trMat A * ((if p = q then (1 : ℝ) else 0) * A p q)))
        = (∑ q : Fin k, 2 * (A p q * A p q))
          + (∑ q : Fin k, trMat A * ((if p = q then (1 : ℝ) else 0) * A p q)) := by
      intro p
      rw [Finset.sum_add_distrib]
    simp only [hsplit2]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ p : Fin k, ∑ q : Fin k, 2 * (A p q * A p q)) = 2 * fsq A := by
      rw [fsq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
    have h2term : ∀ p : Fin k,
        (∑ q : Fin k, trMat A * ((if p = q then (1 : ℝ) else 0) * A p q))
        = trMat A * A p p := by
      intro p
      rw [← Finset.mul_sum]
      have hq : ∑ q : Fin k, (if p = q then (1 : ℝ) else 0) * A p q = A p p := by
        have h : ∀ q : Fin k, (if p = q then (1 : ℝ) else 0) * A p q
            = if p = q then A p q else 0 := by
          intro q; by_cases hp : p = q <;> simp [hp]
        simp only [h]
        rw [Finset.sum_ite_eq]
        simp
      rw [hq]
    have h2 : (∑ p : Fin k, ∑ q : Fin k, trMat A * ((if p = q then (1 : ℝ) else 0) * A p q))
        = trMat A * trMat A := by
      simp only [h2term]
      rw [← Finset.mul_sum, trMat]
    rw [h1, h2]
  rw [hZ]

/-- `⟨A yᵢ, yᵢ⟩` 与 `∑_{a,c} yᵢₐ A_{ac} yᵢc` 一致。 -/
theorem ay_dot (y : Fin n → Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) (i : Fin n) :
    ipVec (fun p => ∑ r, A p r * y i r) (y i)
      = ∑ a, ∑ c, y i a * A a c * y i c := by
  unfold ipVec
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

/-! ### `aField` 的范数 -/

/-- `aField y A` 的逐点化：`(Pᵢ(Ayᵢ))ₚ = (Ayᵢ)ₚ − yᵢₚ ⟨yᵢ, Ayᵢ⟩`。 -/
theorem aField_apply (y : Fin n → Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (i : Fin n) (p : Fin k) :
    aField y A i p
      = (∑ r, A p r * y i r) - y i p * ipVec (fun q => ∑ r, A q r * y i r) (y i) := by
  rw [aField, Proj_mul_eq]
  have h : (∑ q, y i q * ∑ r, A q r * y i r)
      = ∑ q, (∑ r, A q r * y i r) * y i q :=
    Finset.sum_congr rfl fun q _ => by ring
  rw [h]
  rfl

/-- **`aField` 的范数恒等式**。 -/
theorem ipField_aField (y : Fin n → Fin k → ℝ) (hunit : ∀ i, ∑ p, (y i p) ^ 2 = 1)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    ipField (aField y A) (aField y A)
      = (∑ i, ∑ p, (∑ a, A p a * y i a) * (∑ c, A p c * y i c))
        - ∑ i, ipVec (fun p => ∑ r, A p r * y i r) (y i)
              * ipVec (fun p => ∑ r, A p r * y i r) (y i) := by
  classical
  unfold ipField
  have hpt : ∀ i : Fin n, ipVec (aField y A i) (aField y A i)
      = (∑ p, (∑ a, A p a * y i a) * (∑ c, A p c * y i c))
        - ipVec (fun p => ∑ r, A p r * y i r) (y i)
            * ipVec (fun p => ∑ r, A p r * y i r) (y i) := by
    intro i
    set u : Fin k → ℝ := fun q => ∑ r, A q r * y i r with hu
    have h1 : aField y A i = fun p => u p - y i p * ipVec u (y i) := by
      funext p
      rw [aField_apply, hu]
    rw [h1, center_dot y hunit i u u, hu]
    simp only [ipVec]
  simp only [hpt]
  rw [Finset.sum_sub_distrib]

/-! ### `aField` 的单射性 -/

/-- 一元代数：由 `n/k·F − 2n/(k(k+2))·F = 0` 推出 `F = 0`。 -/
private lemma algebra_key {n k F : ℝ} (hn : 0 < n) (hk : 0 < k)
    (h : n / k * F - n / (k * (k + 2)) * (2 * F) = 0) : F = 0 := by
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hk2 : k + 2 ≠ 0 := by positivity
  have hn0 : n ≠ 0 := ne_of_gt hn
  have heq : n / k * F - n / (k * (k + 2)) * (2 * F) = n / (k + 2) * F := by
    field_simp
    ring
  rw [heq] at h
  have hne : n / (k + 2) ≠ 0 := div_ne_zero hn0 hk2
  exact (mul_eq_zero.mp h).resolve_left hne

/-- **`aField` 的核为零**：对称无迹矩阵若被 `aField` 送到零向量场，则它本身为零。 -/
theorem aField_eq_zero (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h4m : FourthMoment (n := n) y) (hn : 0 < n) (hk : 0 < k)
    (A : Matrix (Fin k) (Fin k) ℝ) (hAsym : ∀ a c, A a c = A c a)
    (htr : trMat A = 0) (h : aField y A = 0) : A = 0 := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  -- 由 `aField = 0` 得 `ipField = 0`
  have h1 : ipField (aField y A) (aField y A) = 0 := by
    rw [h]
    unfold ipField ipVec
    simp
  -- 展开成二次型
  rw [ipField_aField y hfr.unit A, sum_Ay_sq y hfr A] at h1
  simp only [ay_dot] at h1
  rw [sum_quad_sq y A hAsym h4m] at h1
  simp only [htr, mul_zero, add_zero, Finset.sum_sub_distrib] at h1
  -- 现在 `(n/k)·F − (n/(k(k+2)))·(2F) = 0`
  have h2 : fsq A = 0 := algebra_key hn' hk' h1
  -- `‖A‖²_F = 0 ⟹ A = 0`
  have h2' : ∑ a, ∑ c, A a c * A a c = 0 := by
    simpa only [fsq] using h2
  ext a c
  rw [Matrix.zero_apply]
  have hrow : ∀ a : Fin k, (∑ c, A a c * A a c) = 0 := by
    intro a
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun c _ => mul_self_nonneg _)).mp
      h2' a (Finset.mem_univ a)
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun c _ => mul_self_nonneg _)).mp (hrow a) c (Finset.mem_univ c))

/-- `aField` 关于矩阵变量线性（差）。 -/
theorem aField_sub (y : Fin n → Fin k → ℝ) (A B : Matrix (Fin k) (Fin k) ℝ) :
    aField y (A - B) = aField y A - aField y B := by
  funext i p
  simp only [aField, Pi.sub_apply, Matrix.sub_apply]
  have h : ∀ q : Fin k, Proj y i p q * (∑ r, (A q r - B q r) * y i r)
      = Proj y i p q * (∑ r, A q r * y i r) - Proj y i p q * (∑ r, B q r * y i r) := by
    intro q
    rw [show (∑ r, (A q r - B q r) * y i r)
          = ∑ r, (A q r * y i r - B q r * y i r) from
        Finset.sum_congr rfl fun r _ => by ring]
    rw [Finset.sum_sub_distrib, mul_sub]
  simp only [h, Finset.sum_sub_distrib]

/-- **`aField` 在对称无迹矩阵上是单射**，故 `A` 子空间维数为 `k(k+1)/2 − 1`。 -/
theorem aField_injective (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h4m : FourthMoment (n := n) y) (hn : 0 < n) (hk : 0 < k)
    (A B : Matrix (Fin k) (Fin k) ℝ)
    (hAsymA : ∀ a c, A a c = A c a) (hAsymB : ∀ a c, B a c = B c a)
    (htrA : trMat A = 0) (htrB : trMat B = 0)
    (h : aField y A = aField y B) : A = B := by
  have hsub : aField y (A - B) = 0 := by
    rw [aField_sub, h]
    simp
  have hAsym : ∀ a c, (A - B) a c = (A - B) c a := by
    intro a c
    simp only [Matrix.sub_apply, hAsymA a c, hAsymB a c]
  have htr : trMat (A - B) = 0 := by
    have h1 : trMat A - trMat B = 0 := by rw [htrA, htrB, sub_zero]
    simpa only [trMat, Matrix.sub_apply, Finset.sum_sub_distrib] using h1
  have hzero := aField_eq_zero y hfr h4m hn hk (A - B) hAsym htr hsub
  exact sub_eq_zero.mp hzero

end SDPFormal
