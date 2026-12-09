/-
矩映射在三个特征族上的取值。

记 `Σ(V)_p = ∑ᵢ Vᵢp`、`M(V) = Mmom y V`（`M_pq = (1/n)∑ᵢ Vᵢp yᵢq`）。本文件证明
```
Σ(cField b)  = (n − n/k) • b          M(cField b)  = 0
Σ(rField K)  = 0                       M(rField K)  = K / k
Σ(aField A)  = 0                       M(aField A)  = A / (k+2)   （A 对称无迹）
```
这些是 `T = (C+R+A) ⊕ Z` 的显式构造基础：
给定切向量 `V`，取
```
w = cField (k Σ(V)/(n(k−1))) + aField ((k+2) M_sym(V)) + rField (k M_skew(V))
z = V − w
```
则 `Σ(z) = 0`、`M(z) = 0`，配合 `z ∈ T`（即 `yᵢ·zᵢ = 0`）即得 `z ⊥ C, R, A`。
-/
import SDPFormal.Spectrum.LandscapeNeg
import SDPFormal.Frames.Moment4

/-!
Module `SDPFormal.Spectrum.MomentMap`: Values of the moment map on the three eigenfamilies.

See `SDPFormal/Spectrum/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

/-- `Σ(V)_p = ∑ᵢ Vᵢp`（未归一化的 `n·vbar`）。 -/
noncomputable def Sig (V : Fin n → Fin k → ℝ) : Fin k → ℝ := fun p => ∑ i, V i p

/-! ### `cField` 的矩 -/

theorem Sig_cField (y : Fin n → Fin k → ℝ) (hfr : Frame y) (b : Fin k → ℝ) (p : Fin k) :
    Sig (cField y b) p = ((n : ℝ) - (n : ℝ) / (k : ℝ)) * b p :=
  sum_cField y hfr b p

/-- `M(cField b) = 0`（用中心化 + 三阶矩）。 -/
theorem Mmom_cField (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (b : Fin k → ℝ) (hn : (n : ℝ) ≠ 0) :
    Mmom y (cField y b) = 0 := by
  classical
  funext p q
  simp only [Mmom, Matrix.zero_apply]
  -- 逐 i 展开 `(cField b)ᵢp = b_p − yᵢp (yᵢ·b)`
  have hpt : ∀ i : Fin n, cField y b i p
      = b p - y i p * (∑ r, y i r * b r) := fun i => cField_apply y b i p
  simp only [hpt]
  -- `∑ᵢ (b_p − yᵢp (yᵢ·b)) yᵢq = b_p ∑ᵢ yᵢq − ∑ᵢ yᵢp yᵢq (yᵢ·b)`
  have hsplit : ∀ i : Fin n, (b p - y i p * (∑ r, y i r * b r)) * y i q
      = b p * y i q - (y i p * y i q) * (∑ r, y i r * b r) := fun i => by ring
  simp only [hsplit, Finset.sum_sub_distrib]
  have hz1 : (∑ i : Fin n, b p * y i q) = 0 := by
    rw [← Finset.mul_sum, hfr.meanzero q, mul_zero]
  have hz2 : (∑ i : Fin n, (y i p * y i q) * (∑ r, y i r * b r)) = 0 := by
    -- 换成 `∑_r b_r ∑_i y_ip y_iq y_ir`，用三阶矩
    have hstep : ∀ i : Fin n, (y i p * y i q) * (∑ r, y i r * b r)
        = ∑ r, b r * (y i p * y i q * y i r) := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp only [hstep]
    rw [Finset.sum_comm]
    have hzero : ∀ r : Fin k, (∑ i : Fin n, b r * (y i p * y i q * y i r)) = 0 := by
      intro r
      rw [← Finset.mul_sum, h3 p q r, mul_zero]
    simp only [hzero, Finset.sum_const_zero]
  rw [hz1, hz2, sub_zero]
  ring

/-! ### `rField` 的矩 -/

theorem Sig_rField (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (K : Matrix (Fin k) (Fin k) ℝ) (p : Fin k) :
    Sig (rField y K) p = 0 := by
  classical
  simp only [Sig, rField]
  rw [Finset.sum_comm]
  have hzero : ∀ q : Fin k, (∑ i : Fin n, K p q * y i q) = 0 := by
    intro q
    rw [← Finset.mul_sum, hfr.meanzero q, mul_zero]
  simp only [hzero, Finset.sum_const_zero]

theorem Mmom_rField (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (K : Matrix (Fin k) (Fin k) ℝ) (p q : Fin k) (hn : (n : ℝ) ≠ 0) (hk : (k : ℝ) ≠ 0) :
    Mmom y (rField y K) p q = K p q / (k : ℝ) := by
  classical
  simp only [Mmom, rField]
  -- 展开成 `∑_r K_pr ∑_i y_ir y_iq`
  have hstep : ∀ i : Fin n, (∑ r : Fin k, K p r * y i r) * y i q
      = ∑ r, K p r * (y i r * y i q) := by
    intro i
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  simp only [hstep]
  rw [Finset.sum_comm]
  have hkey : ∀ r : Fin k, (∑ i : Fin n, K p r * (y i r * y i q))
      = K p r * (if r = q then (n : ℝ) / (k : ℝ) else 0) := by
    intro r
    rw [← Finset.mul_sum]
    congr 1
    exact hfr.tight r q
  simp only [hkey]
  -- δ 收缩
  have hfin : (∑ r : Fin k, K p r * (if r = q then (n : ℝ) / (k : ℝ) else 0))
      = K p q * ((n : ℝ) / (k : ℝ)) := by
    have h : ∀ r : Fin k, K p r * (if r = q then (n : ℝ) / (k : ℝ) else 0)
        = if r = q then K p r * ((n : ℝ) / (k : ℝ)) else 0 := by
      intro r; by_cases hr : r = q <;> simp [hr]
    simp only [h]
    rw [Finset.sum_ite_eq']
    simp
  rw [hfin]
  field_simp

/-! ### `aField` 的矩 -/

theorem Sig_aField (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (A : Matrix (Fin k) (Fin k) ℝ) (p : Fin k) :
    Sig (aField y A) p = 0 := by
  classical
  simp only [Sig]
  -- 用 `Proj_mul_eq` 展开每个 `(aField A i)_p`
  have hpt : ∀ i : Fin n, aField y A i p
      = (∑ r, A p r * y i r) - y i p * (∑ q, y i q * (∑ r, A q r * y i r)) := by
    intro i
    rw [aField]
    exact Proj_mul_eq y i (fun q => ∑ r, A q r * y i r) p
  simp only [hpt, Finset.sum_sub_distrib]
  have hz1 : (∑ i : Fin n, ∑ r, A p r * y i r) = 0 := by
    rw [Finset.sum_comm]
    have h : ∀ r : Fin k, (∑ i : Fin n, A p r * y i r) = 0 := by
      intro r; rw [← Finset.mul_sum, hfr.meanzero r, mul_zero]
    simp only [h, Finset.sum_const_zero]
  have hz2 : (∑ i : Fin n, y i p * (∑ q, y i q * (∑ r, A q r * y i r))) = 0 := by
    -- 化为 `∑_q ∑_r A_qr ∑_i y_ip y_iq y_ir`
    have hstep : ∀ i : Fin n, y i p * (∑ q, y i q * (∑ r, A q r * y i r))
        = ∑ q, ∑ r, A q r * (y i p * y i q * y i r) := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp only [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.mul_sum, h3 p q r, mul_zero]
  rw [hz1, hz2, sub_zero]

/-- `M(aField A) = A/(k+2)`（`A` 对称无迹；用紧框架 + 四阶矩）。 -/
theorem Mmom_aField (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (A : Matrix (Fin k) (Fin k) ℝ) (hAsym : ∀ p q, A p q = A q p)
    (htr : ∑ p, A p p = 0) (p q : Fin k) (hn : (n : ℝ) ≠ 0) (hk : (k : ℝ) ≠ 0)
    (hk2 : ((k : ℝ) + 2) ≠ 0) :
    Mmom y (aField y A) p q = A p q / ((k : ℝ) + 2) := by
  classical
  simp only [Mmom]
  have hpt : ∀ i : Fin n, aField y A i p * y i q
      = (∑ r, A p r * y i r) * y i q
        - (∑ a, ∑ c, y i a * A a c * y i c) * y i p * y i q := by
    intro i
    rw [aField, Proj_mul_eq]
    have e : (∑ s, y i s * (∑ r, A s r * y i r)) = ∑ a, ∑ c, y i a * A a c * y i c := by
      rw [show (∑ s : Fin k, y i s * (∑ r, A s r * y i r))
            = ∑ s, ∑ r, y i s * (A s r * y i r) from by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
    rw [e]
    ring
  simp only [hpt, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin n, (∑ r, A p r * y i r) * y i q) = (n : ℝ) / (k : ℝ) * A p q := by
    have hstep : ∀ i : Fin n, (∑ r, A p r * y i r) * y i q
        = ∑ r, A p r * (y i r * y i q) := by
      intro i
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring
    simp only [hstep]
    rw [Finset.sum_comm]
    have hkey : ∀ r : Fin k, (∑ i : Fin n, A p r * (y i r * y i q))
        = A p r * (if r = q then (n : ℝ) / (k : ℝ) else 0) := by
      intro r
      rw [← Finset.mul_sum]
      congr 1
      exact hfr.tight r q
    simp only [hkey]
    have hfin : (∑ r : Fin k, A p r * (if r = q then (n : ℝ) / (k : ℝ) else 0))
        = A p q * ((n : ℝ) / (k : ℝ)) := by
      have h : ∀ r : Fin k, A p r * (if r = q then (n : ℝ) / (k : ℝ) else 0)
          = if r = q then A p r * ((n : ℝ) / (k : ℝ)) else 0 := by
        intro r; by_cases hr : r = q <;> simp [hr]
      simp only [h]
      rw [Finset.sum_ite_eq']
      simp
    rw [hfin]; ring
  have h2 : (∑ i : Fin n, (∑ a, ∑ c, y i a * A a c * y i c) * y i p * y i q)
      = (n : ℝ) * (2 * A p q) / ((k : ℝ) * ((k : ℝ) + 2)) := by
    rw [h4_of_fourth y A hAsym h4m p q, htr]
    ring
  rw [h1, h2]
  field_simp
  ring

end SDPFormal
