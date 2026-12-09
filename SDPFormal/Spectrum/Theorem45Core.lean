/-
Theorem 4.5 的枢纽恒等式：对单位切向场 `U`，
  `F_{Q_a}(U) − n = ⟨U, 𝓛U⟩`
其中 `⟨·,·⟩` 是 `ipField`（归一化度量 `∑ᵢ vᵢ·wᵢ`），`𝓛 = Lop`。

由 `Fval_geodesic_stationary`，`F(Y(t)) = cos²t·F(Y) + sin²t·F(U)`，
故 `F(U) < F(Y) = n` 正是"沿测地线二阶导数为负"。

两边都化到同一标准形（`Σ = ∑ᵢ Uᵢ`，`M = Mmom y U`）：
  `F_{Q_a}(U) = (a/n)‖Σ‖² + k·n·∑_{pq} M_pq²`
  `⟨U, 𝓛U⟩ = −n + (a/n)‖Σ‖² + k·n·∑_{pq} M_pq²`
-/
import SDPFormal.Spectrum.PropFourFourComplete
import SDPFormal.Spectrum.Orthogonality
import SDPFormal.Spectrum.PropFourFourZ

/-!
Module `SDPFormal.Spectrum.Theorem45Core`: Pivotal identity for Theorem 4.5.

See `SDPFormal/Spectrum/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

/-! ### 逐点：切向条件下投影可去 -/

/-- `Uᵢ · (Pᵢ w) = Uᵢ · w`（用切向条件 `Uᵢ ⊥ yᵢ`）。 -/
theorem ip_Proj_eq (y : Fin n → Fin k → ℝ) (U : Fin n → Fin k → ℝ)
    (htan : ∀ i, ∑ p, y i p * U i p = 0) (i : Fin n) (w : Fin k → ℝ) :
    ∑ p, U i p * (∑ q, Proj y i p q * w q) = ∑ p, U i p * w p := by
  classical
  have h1 : ∀ p : Fin k, (∑ q, Proj y i p q * w q)
      = w p - y i p * (∑ q, y i q * w q) := fun p => Proj_mul_eq y i w p
  simp only [h1]
  have hsplit : ∀ p : Fin k, U i p * (w p - y i p * (∑ q, y i q * w q))
      = U i p * w p - U i p * (y i p * (∑ q, y i q * w q)) := fun p => by ring
  simp only [hsplit, Finset.sum_sub_distrib]
  have h2 : (∑ p : Fin k, U i p * (y i p * (∑ q, y i q * w q)))
      = (∑ p, U i p * y i p) * (∑ q, y i q * w q) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h2]
  have h3 : (∑ p : Fin k, U i p * y i p) = 0 := by
    rw [← htan i]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h3, zero_mul, sub_zero]

/-! ### `∑ᵢ Uᵢ·v̄ = (1/n)‖Σ‖²` -/

theorem sum_ip_vbar (U : Fin n → Fin k → ℝ) :
    ∑ i, ∑ p, U i p * vbar U p = (n : ℝ)⁻¹ * ∑ p, (∑ i, U i p) ^ 2 := by
  classical
  have hpt : ∀ i : Fin n, (∑ p, U i p * vbar U p)
      = (n : ℝ)⁻¹ * ∑ p, U i p * (∑ j, U j p) := by
    intro i
    simp only [vbar]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  simp only [hpt]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_mul, sq]

/-! ### `∑ᵢ Uᵢ·(M yᵢ) = n·∑_{pq} M_pq²` -/

/-- 矩阵元素平方的全和与转置无关。 -/
theorem sum_sq_transpose (M : Matrix (Fin k) (Fin k) ℝ) :
    ∑ p, ∑ q, (M q p) ^ 2 = ∑ p, ∑ q, (M p q) ^ 2 := by
  have h : (∑ p : Fin k, ∑ q : Fin k, (M q p) ^ 2)
      = ∑ q : Fin k, ∑ p : Fin k, (M q p) ^ 2 := Finset.sum_comm
  rw [h]

theorem sum_ip_My (y : Fin n → Fin k → ℝ) (U : Fin n → Fin k → ℝ)
    (hn : (n : ℝ) ≠ 0) :
    ∑ i, ∑ p, U i p * (∑ q, Mmom y U p q * y i q)
      = (n : ℝ) * ∑ p, ∑ q, (Mmom y U p q) ^ 2 := by
  classical
  have hkey : ∀ p q : Fin k, (∑ i, U i p * y i q) = (n : ℝ) * Mmom y U p q := by
    intro p q
    simp only [Mmom]
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have hexp : ∀ i : Fin n, (∑ p, U i p * (∑ q, Mmom y U p q * y i q))
      = ∑ p, ∑ q, Mmom y U p q * (U i p * y i q) := by
    intro i
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  simp only [hexp]
  calc ∑ i : Fin n, ∑ p : Fin k, ∑ q : Fin k, Mmom y U p q * (U i p * y i q)
      = ∑ p : Fin k, ∑ i : Fin n, ∑ q : Fin k, Mmom y U p q * (U i p * y i q) :=
        Finset.sum_comm
    _ = ∑ p : Fin k, ∑ q : Fin k, ∑ i : Fin n, Mmom y U p q * (U i p * y i q) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ p : Fin k, ∑ q : Fin k, Mmom y U p q * (∑ i, U i p * y i q) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ p : Fin k, ∑ q : Fin k, Mmom y U p q * ((n : ℝ) * Mmom y U p q) := by
        simp only [hkey]
    _ = (n : ℝ) * ∑ p : Fin k, ∑ q : Fin k, (Mmom y U p q) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring

/-! ### `F_{Q_a}(U)` 的标准形 -/

theorem Fval_Qa_normal (y : Fin n → Fin k → ℝ) (a : ℝ) (U : Fin n → Fin k → ℝ)
    (hn : (n : ℝ) ≠ 0) :
    Fval (Qa y a) U
      = a / (n : ℝ) * (∑ p, (∑ i, U i p) ^ 2)
        + (k : ℝ) * (n : ℝ) * ∑ p, ∑ q, (Mmom y U p q) ^ 2 := by
  classical
  rw [Fval_Qa_eq]
  have hkey : ∀ p q : Fin k, (∑ i, y i p * U i q) = (n : ℝ) * Mmom y U q p := by
    intro p q
    have hc : (∑ i : Fin n, y i p * U i q) = ∑ i, U i q * y i p :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hc]
    simp only [Mmom]
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have hsq : ∀ p q : Fin k, (∑ i, y i p * U i q) ^ 2
      = (n : ℝ) ^ 2 * (Mmom y U q p) ^ 2 := by
    intro p q
    rw [hkey p q, mul_pow]
  simp only [hsq]
  have hpull : ∀ p : Fin k,
      (∑ q : Fin k, (n : ℝ) ^ 2 * (Mmom y U q p) ^ 2)
      = (n : ℝ) ^ 2 * ∑ q, (Mmom y U q p) ^ 2 := by
    intro p
    rw [Finset.mul_sum]
  simp only [hpull]
  rw [← Finset.mul_sum]
  congr 1
  rw [← mul_assoc]
  have hn2 : ((k : ℝ) / (n : ℝ)) * (n : ℝ) ^ 2 = (k : ℝ) * (n : ℝ) := by
    field_simp
  rw [hn2]
  congr 1
  exact sum_sq_transpose (Mmom y U)

/-! ### 主恒等式 -/

theorem Fval_Qa_sub_n (y : Fin n → Fin k → ℝ) (a : ℝ) (U : Fin n → Fin k → ℝ)
    (hn : (n : ℝ) ≠ 0)
    (hU : ∀ i, ∑ p, (U i p) ^ 2 = 1)
    (htan : ∀ i, ∑ p, y i p * U i p = 0) :
    Fval (Qa y a) U - (n : ℝ) = ipField U (Lop y U a) := by
  classical
  have hM : ipField U (Lop y U a)
      = - (n : ℝ) + a * ((n : ℝ)⁻¹ * ∑ p, (∑ i, U i p) ^ 2)
        + (k : ℝ) * ((n : ℝ) * ∑ p, ∑ q, (Mmom y U p q) ^ 2) := by
    unfold ipField ipVec
    have hpt : ∀ i : Fin n,
        (∑ p, U i p * Lop y U a i p)
        = (-1 : ℝ) + a * (∑ p, U i p * vbar U p)
          + (k : ℝ) * (∑ p, U i p * (∑ q, Mmom y U p q * y i q)) := by
      intro i
      have e1 : ∀ p : Fin k, U i p * Lop y U a i p
          = U i p * (-U i p)
            + a * (U i p * (∑ q, Proj y i p q * vbar U q))
            + (k : ℝ) * (U i p * (∑ q, Proj y i p q * (∑ r, Mmom y U q r * y i r))) := by
        intro p
        simp only [Lop]
        ring
      simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · congr 1
        · rw [show (∑ p : Fin k, U i p * -U i p) = - ∑ p, (U i p) ^ 2 from by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun p _ => by ring]
          rw [hU i]
        · congr 1
          exact ip_Proj_eq y U htan i (vbar U)
      · congr 1
        exact ip_Proj_eq y U htan i (fun p => ∑ r, Mmom y U p r * y i r)
    simp only [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, (-1 : ℝ)) = - (n : ℝ) := by simp
    have h2 : (∑ i : Fin n, a * (∑ p, U i p * vbar U p))
        = a * ∑ i, ∑ p, U i p * vbar U p := by
      rw [Finset.mul_sum]
    have h3 : (∑ i : Fin n, (k : ℝ) * (∑ p, U i p * (∑ q, Mmom y U p q * y i q)))
        = (k : ℝ) * ∑ i, ∑ p, U i p * (∑ q, Mmom y U p q * y i q) := by
      rw [Finset.mul_sum]
    rw [h1, h2, h3, sum_ip_vbar, sum_ip_My y U hn]
  rw [Fval_Qa_normal y a U hn, hM, div_eq_mul_inv]
  ring

end SDPFormal
