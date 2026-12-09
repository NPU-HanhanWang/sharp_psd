/-
Proposition 4.4 的几何部分：三个切向量族的定义与 `C ⊥ R`。

论文：`C` 与其余正交（一阶矩与三阶矩为零），`R` 与 `A` 正交（反对称 vs 对称）。
-/
import SDPFormal.Foundation.Basic
import SDPFormal.Foundation.SphereProjector
import SDPFormal.Frames.FourThree
import SDPFormal.Foundation.Bridge

/-!
Module `SDPFormal.Spectrum.PropFourFourGeom`: Geometric part of Prop 4.4 and the orthogonality C ⊥ R.

See `SDPFormal/Spectrum/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

noncomputable def ipVec (u v : Fin k → ℝ) : ℝ := ∑ p, u p * v p
noncomputable def ipField (V W : Fin n → Fin k → ℝ) : ℝ := ∑ i, ipVec (V i) (W i)

/-- `C` 场：`vᵢ = Pᵢ b`。 -/
noncomputable def cField (y : Fin n → Fin k → ℝ) (b : Fin k → ℝ) : Fin n → Fin k → ℝ :=
  fun i p => ∑ q, Proj y i p q * b q

/-- `R` 场：`vᵢ = A yᵢ`。 -/
noncomputable def rField (y : Fin n → Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    Fin n → Fin k → ℝ :=
  fun i p => ∑ q, A p q * y i q

/-- `(Pᵢ b)ₚ = bₚ − yᵢₚ (b·yᵢ)`。 -/
theorem cField_apply (y : Fin n → Fin k → ℝ) (b : Fin k → ℝ) (i : Fin n) (p : Fin k) :
    cField y b i p = b p - y i p * (∑ q, y i q * b q) := by
  have hpt : cField y b i p
      = (∑ q : Fin k, (if p = q then (1 : ℝ) else 0) * b q)
        - ∑ q : Fin k, (y i p * y i q) * b q := by
    simp only [cField, Proj, sub_mul, Finset.sum_sub_distrib]
  rw [hpt]
  congr 1
  · exact sum_ite_mul p
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring

/-- **反对称矩阵二次型为零**：`yᵀ A y = 0`。 -/
theorem skew_quad_zero_aux (y : Fin n → Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : ∀ p q, A q p = - A p q) (i : Fin n) :
    ∑ p, y i p * (∑ q, A p q * y i q) = 0 := by
  classical
  have hexp : ∑ p, y i p * (∑ q, A p q * y i q)
      = ∑ p, ∑ q, y i p * (A p q * y i q) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
  rw [hexp]
  -- S + S = 0，其中第二项按（p↔q）重写后 A_qp 与 A_pq 抵消
  have hren : ∑ p, ∑ q, y i p * (A p q * y i q)
      = ∑ p, ∑ q, y i q * (A q p * y i p) := by
    rw [Finset.sum_comm]
  have h2S : (∑ p, ∑ q, y i p * (A p q * y i q))
      + (∑ p, ∑ q, y i p * (A p q * y i q)) = 0 := by
    nth_rewrite 2 [hren]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [hA p q]; ring
  linarith

end SDPFormal
