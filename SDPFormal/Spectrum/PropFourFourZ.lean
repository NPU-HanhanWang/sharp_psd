/-
Proposition 4.4：半 Hessian 算子 `𝓛` 在子空间 `Z` 上等于 `−I`。

记 `v̄ = vbar V`、`M = Mmom y V`。要证 `𝓛V = −V`，只需
  `a·Pᵢv̄ + k·Pᵢ(M yᵢ) = 0`，
其充分条件是 `v̄ = 0` 且 `M = 0`（两项各自为零）。本文件用三条正交性假设
`hC`、`hR`、`hA` 以及切向条件 `htan` 直接推出这两个零性：

* `v̄ = 0`：`hC` 给出 `∑ᵢ Pᵢvᵢ = 0`，`htan` 给出 `Pᵢvᵢ = vᵢ`。
* `M = 0`：记 `W_pq = ∑ᵢ vᵢp yᵢq`，则
  - `hR`（在所有反对称 `A` 上消失）⟹ `W` 对称；
  - `htan` ⟹ `W` 无迹；
  - `hA`（在所有对称无迹 `A` 上消失）作用于对称无迹的 `W` 本身
    给出 `∑_{p,q} W_pq² = 0`，故 `W = 0`，从而 `M = 0`。

不必借助三阶 / 四阶矩，也不必 `a ≠ 0`、`k > 0`、`n > 0`；这些参数保留在
陈述中以匹配论文中的记号，但在证明中并未用到。
-/
import SDPFormal.Spectrum.PropFourFour
import SDPFormal.Spectrum.Orthogonality

/-!
Module `SDPFormal.Spectrum.PropFourFourZ`: The half-Hessian equals -I on the subspace Z.

See `SDPFormal/Spectrum/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

/-! ### 辅助对象 -/

/-- `W_pq = ∑ᵢ vᵢp yᵢq`，即 `n · M_pq`。 -/
noncomputable def Wmat (y V : Fin n → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun p q => ∑ i, V i p * y i q

/-- 投影矩阵对称：`Pᵢ` 的第 `(a,b)` 元等于第 `(b,a)` 元。 -/
theorem Proj_comm (y : Fin n → Fin k → ℝ) (i : Fin n) (a b : Fin k) :
    Proj y i a b = Proj y i b a := by
  unfold Proj
  by_cases h : a = b
  · subst h; ring
  · have h' : ¬ b = a := fun hh => h hh.symm
    rw [if_neg h, if_neg h']; ring

/-! ### 把内积写成 `∑ A_pq W_pq` -/

/-- `⟨V, rField A⟩ = ∑_{p,q} A_pq W_pq`。 -/
theorem ipField_rField_W (y V : Fin n → Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    ipField V (rField y A) = ∑ p, ∑ q, A p q * Wmat y V p q := by
  simp only [ipField, ipVec, rField, Wmat]
  rw [show (∑ i, ∑ p, V i p * (∑ q, A p q * y i q))
        = ∑ i, ∑ p, ∑ q, V i p * (A p q * y i q) from by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]]
  rw [sum_swap3' (α := Fin n) (β := Fin k) (γ := Fin k)
        (F := fun i p q => V i p * (A p q * y i q))]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [show (∑ i, V i p * (A p q * y i q)) = ∑ i, A p q * (V i p * y i q) from
        Finset.sum_congr rfl fun i _ => by ring]
  rw [← Finset.mul_sum]

/-- `⟨V, aField A⟩ = ∑_{p,q} A_pq W_pq`（切向条件使 `Pᵢvᵢ = vᵢ`）。 -/
theorem ipField_aField_W (y V : Fin n → Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (htan : ∀ i, ∑ p, y i p * V i p = 0) :
    ipField V (aField y A) = ∑ p, ∑ q, A p q * Wmat y V p q := by
  rw [← ipField_rField_W y V A]
  unfold ipField
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show aField y A i = fun p => ∑ q, Proj y i p q * rField y A i q from rfl]
  rw [proj_dot_right y i (V i) (rField y A i)]
  have hz : ipVec (V i) (y i) = 0 := by
    unfold ipVec
    rw [show (∑ p, V i p * y i p) = ∑ p, y i p * V i p from
          Finset.sum_congr rfl fun p _ => by ring, htan i]
  rw [hz, zero_mul, sub_zero]

/-! ### 平方和为零 ⟹ 逐项为零 -/

/-- 双重平方和为零，则每项为零。 -/
theorem sum_sq_double_eq_zero {g : Fin k → Fin k → ℝ}
    (h : ∑ p, ∑ q, g p q * g p q = 0) : ∀ p q, g p q = 0 := by
  have hinner : ∀ p, ∑ q, g p q * g p q = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg
          (fun p _ => Finset.sum_nonneg (fun q _ => mul_self_nonneg (g p q)))] at h
    exact fun p => h p (Finset.mem_univ p)
  intro p q
  exact (Finset.sum_mul_self_eq_zero_iff (s := Finset.univ) (f := fun q => g p q)).mp
          (by simpa using hinner p) q (Finset.mem_univ q)

/-! ### 由 `hR` 推出 `W` 对称 -/

/-- 若 `W` 与所有反对称矩阵的 Frobenius 内积为零，则 `W` 对称。 -/
theorem sym_of_skew_frob_zero (W : Matrix (Fin k) (Fin k) ℝ)
    (h : ∀ A : Matrix (Fin k) (Fin k) ℝ, (∀ p q, A q p = - A p q) →
          ∑ p, ∑ q, A p q * W p q = 0) :
    ∀ p q, W p q = W q p := by
  set D : Matrix (Fin k) (Fin k) ℝ := fun p q => W p q - W q p with hD
  have hDskew : ∀ p q, D q p = - D p q := by intro p q; simp only [hD]; ring
  have hDW : ∑ p, ∑ q, D p q * W p q = 0 := h D hDskew
  have hsplit : ∑ p, ∑ q, D p q * W p q
      = (∑ p, ∑ q, D p q * D p q) + ∑ p, ∑ q, D p q * W q p := by
    have hbody : ∀ p, ∑ q, D p q * W p q
        = (∑ q, D p q * D p q) + ∑ q, D p q * W q p := by
      intro p
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [hD]; ring
    simp only [hbody, Finset.sum_add_distrib]
  have hswap : ∑ p, ∑ q, D p q * W q p = - ∑ p, ∑ q, D p q * W p q := by
    rw [Finset.sum_comm]
    have hneg : (∑ q : Fin k, ∑ p : Fin k, D p q * W q p)
        = - (∑ q : Fin k, ∑ p : Fin k, D q p * W q p) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hDskew p q]; ring
    rw [hneg]
  have hD2 : ∑ p, ∑ q, D p q * D p q = 0 := by linarith [hsplit, hswap, hDW]
  have hDzero : ∀ p q, D p q = 0 := sum_sq_double_eq_zero (k := k) hD2
  intro p q
  have hp := hDzero p q
  simp only [hD] at hp
  linarith

/-! ### `v̄ = 0` -/

/-- 切向 + `C` 正交 ⟹ `v̄ = 0`。 -/
theorem vbar_eq_zero (y V : Fin n → Fin k → ℝ)
    (htan : ∀ i, ∑ p, y i p * V i p = 0)
    (hC : ∀ b : Fin k → ℝ, ipField V (cField y b) = 0) :
    ∀ p, vbar V p = 0 := by
  intro p
  simp only [vbar]
  have hCp : ∑ i, ∑ p', V i p' * Proj y i p' p = 0 := by
    have h := hC (fun q => if p = q then (1 : ℝ) else 0)
    simp only [ipField, ipVec, cField] at h
    rw [show (∑ i, ∑ p', V i p' * (∑ q, Proj y i p' q * (if p = q then (1 : ℝ) else 0)))
          = ∑ i, ∑ p', V i p' * Proj y i p' p from
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p' _ => by
          rw [sum_ite_mul_cond (f := fun q => Proj y i p' q) 1 p, mul_one]] at h
    exact h
  have key : ∀ i, V i p = ∑ p', V i p' * Proj y i p' p := by
    intro i
    rw [show (∑ p', V i p' * Proj y i p' p) = ∑ q, Proj y i p q * V i q from by
      rw [show (∑ p', V i p' * Proj y i p' p) = ∑ p', Proj y i p p' * V i p' from
            Finset.sum_congr rfl fun p' _ => by rw [Proj_comm y i p' p]; ring]]
    rw [Proj_mul_eq y i (V i) p,
        show (∑ q, y i q * V i q) = 0 from htan i, mul_zero, sub_zero]
  rw [show (∑ i, V i p) = ∑ i, ∑ p', V i p' * Proj y i p' p from
        Finset.sum_congr rfl fun i _ => key i, hCp, mul_zero]

/-! ### 主定理 -/

/-- **`Z` 上 `𝓛 = −I`**：`Lop y V a i = − V i`。 -/
theorem Lop_Z (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (V : Fin n → Fin k → ℝ) (a : ℝ) (ha : a ≠ 0) (hk : 0 < k) (hn : 0 < n)
    (htan : ∀ i, ∑ p, y i p * V i p = 0)
    (hC : ∀ b : Fin k → ℝ, ipField V (cField y b) = 0)
    (hR : ∀ A : Matrix (Fin k) (Fin k) ℝ, (∀ p q, A q p = - A p q) →
            ipField V (rField y A) = 0)
    (hA : ∀ A : Matrix (Fin k) (Fin k) ℝ, (∀ p q, A p q = A q p) → (∑ p, A p p = 0) →
            ipField V (aField y A) = 0)
    (i : Fin n) :
    Lop y V a i = - V i := by
  have hvbar : ∀ p, vbar V p = 0 := vbar_eq_zero y V htan hC
  have hR' : ∀ A : Matrix (Fin k) (Fin k) ℝ, (∀ p q, A q p = - A p q) →
      ∑ p, ∑ q, A p q * Wmat y V p q = 0 := by
    intro A hsk
    rw [← ipField_rField_W y V A]
    exact hR A hsk
  have hA' : ∀ A : Matrix (Fin k) (Fin k) ℝ, (∀ p q, A p q = A q p) →
      (∑ p, A p p = 0) → ∑ p, ∑ q, A p q * Wmat y V p q = 0 := by
    intro A hs ht
    rw [← ipField_aField_W y V A htan]
    exact hA A hs ht
  have hWsym : ∀ p q, Wmat y V p q = Wmat y V q p :=
    sym_of_skew_frob_zero (Wmat y V) hR'
  have htrW : ∑ p, Wmat y V p p = 0 := by
    simp only [Wmat]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by
      rw [show (∑ p, V i p * y i p) = ∑ p, y i p * V i p from
            Finset.sum_congr rfl fun p _ => by ring]
      exact htan i
  have hWW : ∑ p, ∑ q, Wmat y V p q * Wmat y V p q = 0 := hA' (Wmat y V) hWsym htrW
  have hWzero : ∀ p q, Wmat y V p q = 0 := sum_sq_double_eq_zero (k := k) hWW
  have hM0 : Mmom y V = 0 := by
    funext p q
    simp only [Mmom, Matrix.zero_apply]
    rw [show (∑ i, V i p * y i q) = Wmat y V p q from rfl, hWzero p q, mul_zero]
  funext p
  simp only [Lop, Pi.neg_apply]
  rw [show (∑ q, Proj y i p q * vbar V q) = 0 from by
        simp only [hvbar, mul_zero, Finset.sum_const_zero]]
  rw [show (∑ q, Proj y i p q * (∑ r, Mmom y V q r * y i r)) = 0 from by
        simp only [hM0, Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero]]
  ring

end SDPFormal
