/-
**Theorem 4.5 最后一环**所需的基础设施。

显式分解的构造：
```
b  = k·Σ(V)/(n(k−1)),  As = (k+2)·Sym(M(V)),  Ks = k·Skew(M(V))
W  = cField b + aField As + rField Ks      （∈ C + R + A）
Z  = V − W
```
由矩映射（`MomentMap.lean`）得 `Σ(Z) = 0`、`M(Z) = 0`；配合 `Z ∈ T`（即 `yᵢ·zᵢ = 0`）得
```
∑ᵢ (Pᵢ Z)ₚ = Σ(Z)ₚ − ∑ᵢ yᵢₚ (yᵢ·zᵢ) = 0     即 Z ⊥ C
Wmat(Z) = n·M(Z) = 0                          即 Z ⊥ R, Z ⊥ A
```
本文件先把这些判别式准备好。
-/
import SDPFormal.Spectrum.MomentMap

/-!
Module `SDPFormal.Spectrum.Theorem45Final`: Infrastructure for the final step of Theorem 4.5.

See `SDPFormal/Spectrum/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

/-! ### `ipField` 与矩的线性 -/

theorem ipField_neg_right (V W : Fin n → Fin k → ℝ) : ipField V (-W) = - ipField V W := by
  unfold ipField ipVec
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem Sig_add (V W : Fin n → Fin k → ℝ) : Sig (V + W) = Sig V + Sig W := by
  funext p
  simp only [Sig, Pi.add_apply, Finset.sum_add_distrib]

theorem Sig_sub (V W : Fin n → Fin k → ℝ) : Sig (V - W) = Sig V - Sig W := by
  funext p
  simp only [Sig, Pi.sub_apply, Finset.sum_sub_distrib]

theorem Mmom_add (y : Fin n → Fin k → ℝ) (V W : Fin n → Fin k → ℝ) :
    Mmom y (V + W) = Mmom y V + Mmom y W := by
  funext p q
  simp only [Mmom, Pi.add_apply, Matrix.add_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Mmom_sub (y : Fin n → Fin k → ℝ) (V W : Fin n → Fin k → ℝ) :
    Mmom y (V - W) = Mmom y V - Mmom y W := by
  funext p q
  simp only [Mmom, Pi.sub_apply, Matrix.sub_apply]
  have h : ∀ i : Fin n, (V i p - W i p) * y i q = V i p * y i q - W i p * y i q :=
    fun i => by ring
  simp only [h, Finset.sum_sub_distrib, mul_sub]

/-- `Wmat = n · Mmom`。 -/
theorem Wmat_eq (y : Fin n → Fin k → ℝ) (V : Fin n → Fin k → ℝ) (p q : Fin k)
    (hn : (n : ℝ) ≠ 0) :
    Wmat y V p q = (n : ℝ) * Mmom y V p q := by
  simp only [Wmat, Mmom]
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-! ### `Z ⊥ C` 的判别 -/

/-- 切向 + `Σ = 0` ⟹ `∑ᵢ (Pᵢ Z)ₚ = 0`。 -/
theorem sum_Proj_zero_of (y : Fin n → Fin k → ℝ) (Z : Fin n → Fin k → ℝ)
    (htan : ∀ i, ∑ p, y i p * Z i p = 0) (hSig : Sig Z = 0) (p : Fin k) :
    ∑ i, (∑ q, Proj y i p q * Z i q) = 0 := by
  classical
  have hpt : ∀ i : Fin n, (∑ q, Proj y i p q * Z i q)
      = Z i p - y i p * (∑ q, y i q * Z i q) := fun i => Proj_mul_eq y i (Z i) p
  simp only [hpt, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin n, Z i p) = 0 := by
    have hh := congrFun hSig p
    simpa only [Sig, Pi.zero_apply] using hh
  have h2 : (∑ i : Fin n, y i p * (∑ q, y i q * Z i q)) = 0 := by
    have hzero : ∀ i : Fin n, y i p * (∑ q, y i q * Z i q) = 0 := by
      intro i
      have hz : (∑ q, y i q * Z i q) = 0 := by
        rw [← htan i]
      rw [hz, mul_zero]
    simp only [hzero, Finset.sum_const_zero]
  rw [h1, h2, sub_zero]
/-- **`Z ⊥ C`**：`ipField Z (cField b) = 0`。 -/
theorem ipField_cField_zero (y : Fin n → Fin k → ℝ) (Z : Fin n → Fin k → ℝ)
    (htan : ∀ i, ∑ p, y i p * Z i p = 0) (hSig : Sig Z = 0) (b : Fin k → ℝ) :
    ipField Z (cField y b) = 0 := by
  classical
  unfold ipField ipVec
  -- 逐点：`(Pᵢ Zᵢ)_q = Zᵢq`（切向条件）
  have hPZ : ∀ (i : Fin n) (q : Fin k), (∑ p, Proj y i q p * Z i p) = Z i q := by
    intro i q
    rw [Proj_mul_eq y i (Z i) q]
    have hz : (∑ p, y i p * Z i p) = 0 := htan i
    rw [hz, mul_zero, sub_zero]
  have hstep : ∀ i : Fin n, (∑ p, Z i p * cField y b i p)
      = ∑ q, (∑ p, Proj y i q p * Z i p) * b q := by
    intro i
    simp only [cField]
    rw [show (∑ p, Z i p * (∑ q, Proj y i p q * b q))
          = ∑ p, ∑ q, Z i p * (Proj y i p q * b q) from by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [show (∑ p, Z i p * (Proj y i p q * b q))
          = (∑ p, Z i p * Proj y i p q) * b q from by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ => by ring]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by
      rw [Proj_comm y i p q]; ring
  simp only [hstep, hPZ]
  rw [Finset.sum_comm]
  have hz : ∀ q : Fin k, (∑ i : Fin n, Z i q * b q) = 0 := by
    intro q
    have hq : (∑ i : Fin n, Z i q) = 0 := by
      have hh := congrFun hSig q
      simpa only [Sig, Pi.zero_apply] using hh
    rw [← Finset.sum_mul, hq, zero_mul]
  simp only [hz, Finset.sum_const_zero]

/-! ### `Z ⊥ R, Z ⊥ A` 的判别 -/

/-- `M(Z) = 0` ⟹ `Z ⊥ R`。 -/
theorem ipField_rField_zero (y : Fin n → Fin k → ℝ) (Z : Fin n → Fin k → ℝ)
    (hM : Mmom y Z = 0) (hn : (n : ℝ) ≠ 0) (K : Matrix (Fin k) (Fin k) ℝ) :
    ipField Z (rField y K) = 0 := by
  classical
  rw [ipField_rField_W]
  have hW : ∀ p q : Fin k, Wmat y Z p q = 0 := by
    intro p q
    rw [Wmat_eq y Z p q hn, hM]
    simp
  simp only [hW, mul_zero, Finset.sum_const_zero]

/-- `M(Z) = 0` ⟹ `Z ⊥ A`。 -/
theorem ipField_aField_zero (y : Fin n → Fin k → ℝ) (Z : Fin n → Fin k → ℝ)
    (htan : ∀ i, ∑ p, y i p * Z i p = 0) (hM : Mmom y Z = 0)
    (hn : (n : ℝ) ≠ 0) (A : Matrix (Fin k) (Fin k) ℝ) :
    ipField Z (aField y A) = 0 := by
  classical
  rw [ipField_aField_W y Z A htan]
  have hW : ∀ p q : Fin k, Wmat y Z p q = 0 := by
    intro p q
    rw [Wmat_eq y Z p q hn, hM]
    simp
  simp only [hW, mul_zero, Finset.sum_const_zero]

end SDPFormal
