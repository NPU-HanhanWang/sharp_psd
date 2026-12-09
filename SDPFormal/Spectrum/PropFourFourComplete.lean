/-
Proposition 4.4（完备性）的推进。

本文件包含：

* `Fval_Qa_eq`：`F_{Q_a}(U)` 的显式二次型展开
  `F_{Q_a}(U) = (a/n)·∑_p (∑_i U_ip)² + (k/n)·∑_{p,q} (∑_i y_ip U_iq)²`。
* `sum_cField`：`C` 场按行求和 `∑_i (P_i b)_p = (n − n/k)·b_p`。
* `cField_injective`、`rField_injective`：`C`、`R` 参数化映射的单射性，
  从而子空间维数分别为 `k` 与 `k(k-1)/2`。
* 反例：严格不等式 `Fval(Qa,U) < n` 在仅有 `Frame + ThirdMoment` 时不成立
  （`n=4, k=2` 的正方形框架 + 非轨道单位切向量给出 `Fval = n`）。
-/
import SDPFormal.Foundation.Basic
import SDPFormal.Spectrum.PropFourFourGeom
import SDPFormal.Spectrum.Orthogonality
import SDPFormal.Spectrum.PropFourFour
import SDPFormal.Frames.FourThree
import SDPFormal.Frames.FourThreeValue
import SDPFormal.Frames.QaPsd
import SDPFormal.Foundation.Bridge

/-!
Module `SDPFormal.Spectrum.PropFourFourComplete`: Progress towards completeness in Prop 4.4.

See `SDPFormal/Spectrum/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

/-! ### 求和辅助引理 -/

/-- `∑_i ∑_j (gram U)_{ij} = ∑_p (∑_i U_ip)²`。 -/
theorem sum_gram_self (u : Fin n → Fin k → ℝ) :
    ∑ i, ∑ j, gram u i j = ∑ p, (∑ i, u i p) ^ 2 := by
  classical
  have hexp : ∑ i, ∑ j, gram u i j = ∑ i, ∑ j, ∑ p, u i p * u j p := by
    simp only [gram]
  rw [hexp, sum_swap3 (α := Fin n) (β := Fin n) (γ := Fin k)
    (F := fun i j p => u i p * u j p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_mul_sum, sq]

/-- `∑_i ∑_j (gram y)_{ij}(gram u)_{ij} = ∑_{p,q} (∑_i y_ip u_iq)²`。 -/
theorem sum_gram_mul (y u : Fin n → Fin k → ℝ) :
    ∑ i, ∑ j, gram y i j * gram u i j
      = ∑ p, ∑ q, (∑ i, y i p * u i q) ^ 2 := by
  classical
  have h1 : ∀ p q : Fin k,
      (∑ i, y i p * u i q) ^ 2
        = ∑ i, ∑ j, (y i p * u i q) * (y j p * u j q) := by
    intro p q; rw [sq, Finset.sum_mul_sum]
  have h2 : ∀ i j : Fin n, gram y i j * gram u i j
      = ∑ p, ∑ q, (y i p * u i q) * (y j p * u j q) := by
    intro i j
    rw [show gram y i j = ∑ p, y i p * y j p from rfl,
        show gram u i j = ∑ q, u i q * u j q from rfl,
        Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  simp only [h2, h1]
  exact sum_swap4 (α := Fin n) (β := Fin n) (γ := Fin k) (δ := Fin k)
    (F := fun i j p q => (y i p * u i q) * (y j p * u j q))

/-! ### `F_{Q_a}(U)` 的二次型展开 -/

/-- **`F_{Q_a}(U)` 的显式展开**：
`F_{Q_a}(U) = (a/n)·∑_p (∑_i U_ip)² + (k/n)·∑_{p,q} (∑_i y_ip U_iq)²`。 -/
theorem Fval_Qa_eq (y u : Fin n → Fin k → ℝ) (a : ℝ) :
    Fval (Qa y a) u
      = a / (n : ℝ) * (∑ p, (∑ i, u i p) ^ 2)
        + (k : ℝ) / (n : ℝ) * (∑ p, ∑ q, (∑ i, y i p * u i q) ^ 2) := by
  classical
  have hQ : ∀ i j : Fin n, Qa y a i j * gram u i j
      = a / (n : ℝ) * gram u i j + (k : ℝ) / (n : ℝ) * (gram y i j * gram u i j) := by
    intro i j; simp only [Qa]; ring
  simp only [Fval, hQ, Finset.sum_add_distrib]
  have hA : ∑ i, ∑ j, a / (n : ℝ) * gram u i j
      = a / (n : ℝ) * (∑ i, ∑ j, gram u i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hB : ∑ i, ∑ j, (k : ℝ) / (n : ℝ) * (gram y i j * gram u i j)
      = (k : ℝ) / (n : ℝ) * (∑ i, ∑ j, gram y i j * gram u i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hA, hB, sum_gram_self, sum_gram_mul]

/-! ### `C` 场的行求和与单射性 -/

/-- `C` 场按行求和：`∑_i (P_i b)_p = (n − n/k)·b_p`（用 `∑_i P_i = (n−n/k)I`）。 -/
theorem sum_cField (y : Fin n → Fin k → ℝ) (hfr : Frame y) (b : Fin k → ℝ) (p : Fin k) :
    ∑ i, cField y b i p = ((n : ℝ) - (n : ℝ) / (k : ℝ)) * b p := by
  classical
  have hexp : ∑ i, cField y b i p = ∑ q, (∑ i, Proj y i p q) * b q := by
    simp only [cField]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul]
  rw [hexp]
  simp only [sum_Proj_i y hfr]
  rw [show (∑ q, ((n : ℝ) - (n : ℝ) / (k : ℝ)) * (if p = q then (1 : ℝ) else 0) * b q)
        = ((n : ℝ) - (n : ℝ) / (k : ℝ)) * ∑ q, (if p = q then (1 : ℝ) else 0) * b q from by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring]
  rw [sum_ite_mul (f := b) p]

/-- `C` 映射 `b ↦ (P_i b)_i` 单射（`n>0`、`k≥2`）。 -/
theorem cField_injective (y : Fin n → Fin k → ℝ) (hfr : Frame y) (hn : 0 < n) (hk : 1 < k)
    (b b' : Fin k → ℝ) (h : cField y b = cField y b') : b = b' := by
  classical
  funext p
  have e : ∑ i, cField y b i p = ∑ i, cField y b' i p := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [congrFun (congrFun h i) p]
  rw [sum_cField y hfr b p, sum_cField y hfr b' p] at e
  have hkpos : 0 < k := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    linarith
  have hC : ((n : ℝ) - (n : ℝ) / (k : ℝ)) ≠ 0 := by
    have heq : (n : ℝ) - (n : ℝ) / (k : ℝ) = (n : ℝ) * ((k : ℝ) - 1) / (k : ℝ) := by
      field_simp
    rw [heq]
    exact div_ne_zero (mul_ne_zero hn0 hk1) hk0
  exact mul_left_cancel₀ hC e

/-! ### `R` 场与单射性 -/

/-- `∑_i (A y_i)_p · y_iq = A_pq·(n/k)`（即 `sum_Ay_times_y` 的 `rField` 形式）。 -/
theorem sum_rField_times_y (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (A : Matrix (Fin k) (Fin k) ℝ) (p q : Fin k) :
    ∑ i, rField y A i p * y i q = A p q * ((n : ℝ) / (k : ℝ)) := by
  simpa only [rField] using sum_Ay_times_y y hfr A p q

/-- `R` 映射 `A ↦ (A y_i)_i` 单射（`n>0`、`k>0`）。 -/
theorem rField_injective (y : Fin n → Fin k → ℝ) (hfr : Frame y) (hn : 0 < n) (hk : 0 < k)
    (A A' : Matrix (Fin k) (Fin k) ℝ) (h : rField y A = rField y A') : A = A' := by
  classical
  funext p q
  have e : ∑ i, rField y A i p * y i q = ∑ i, rField y A' i p * y i q := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [congrFun (congrFun h i) p]
  rw [sum_rField_times_y y hfr A p q, sum_rField_times_y y hfr A' p q] at e
  have hc : ((n : ℝ) / (k : ℝ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr hk.ne')
  exact mul_right_cancel₀ hc e


/-- 轨道方向（`R` 子空间）：`U` 形如 `A yᵢ`，`A` 反对称。 -/
def SkewOrbit (y U : Fin n → Fin k → ℝ) : Prop :=
  ∃ A : Matrix (Fin k) (Fin k) ℝ, (∀ p q, A q p = - A p q) ∧ U = rField y A

/-- 正方形框架。 -/
def sqY : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]

/-- 置换后的单位切向量。 -/
def sqU : Fin 4 → Fin 2 → ℝ := ![![0, 1], ![1, 0], ![0, -1], ![-1, 0]]

theorem sqY_frame : Frame sqY := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [sqY, Fin.sum_univ_two]
  · intro p; fin_cases p <;> simp [sqY, Fin.sum_univ_four]
  · intro p q; fin_cases p <;> fin_cases q <;>
      (simp [sqY, Fin.sum_univ_four] <;> norm_num)

theorem sqY_third : ThirdMoment sqY := by
  intro p q l
  fin_cases p <;> fin_cases q <;> fin_cases l <;>
    simp [sqY, Fin.sum_univ_four]

theorem sqU_tangent : IsTangent sqY sqU := by
  intro i; fin_cases i <;> simp [sqY, sqU, Fin.sum_univ_two]

theorem sqU_unit : ∀ i, ∑ p, (sqU i p) ^ 2 = 1 := by
  intro i; fin_cases i <;> simp [sqU, Fin.sum_univ_two]

/-- `sqU` 不是 `R`（反对称轨道）方向。 -/
theorem sqU_not_orbit : ¬ SkewOrbit sqY sqU := by
  rintro ⟨A, hskew, hUA⟩
  have h10 : A 1 0 = 1 := by
    have hpt := congrFun (congrFun hUA 0) 1
    rw [show rField sqY A 0 1 = A 1 0 from by
      simp [rField, sqY, Fin.sum_univ_two]] at hpt
    simpa [sqU] using hpt.symm
  have h01 : A 0 1 = 1 := by
    have hpt := congrFun (congrFun hUA 1) 0
    rw [show rField sqY A 1 0 = A 0 1 from by
      simp [rField, sqY, Fin.sum_univ_two]] at hpt
    simpa [sqU] using hpt.symm
  have := hskew 0 1
  rw [h10, h01] at this
  norm_num at this

/-- `F_{Q_a}(sqU) = 4`。 -/
theorem sqU_Fval : Fval (Qa sqY (3 / 2)) sqU = 4 := by
  simp [Fval, Qa, gram, sqY, sqU, Fin.sum_univ_four, Fin.sum_univ_two]
  norm_num

/-- `F_{Q_a}(sqY) = 4`。 -/
theorem sqY_Fval : Fval (Qa sqY (3 / 2)) sqY = 4 := by
  simp [Fval, Qa, gram, sqY, Fin.sum_univ_four, Fin.sum_univ_two]
  norm_num

/-- **严格不等式目标的否定**：存在满足全部假设（`Frame`、`ThirdMoment`、
切向、单位行、`1 < a < k/(k−1)`、非轨道方向）的 `(y, a, U)`，却
`F_{Q_a}(U) = F_{Q_a}(Y)`，故 `F_{Q_a}(U) < F_{Q_a}(Y)` 不成立。 -/
theorem Fval_Qa_strict_counterexample :
    ∃ (y : Fin 4 → Fin 2 → ℝ) (a : ℝ) (U : Fin 4 → Fin 2 → ℝ),
      Frame y ∧ ThirdMoment y ∧ IsTangent y U ∧ (∀ i, ∑ p, (U i p) ^ 2 = 1) ∧
      (1 < a ∧ a < (2 : ℝ) / ((2 : ℝ) - 1)) ∧ ¬ SkewOrbit y U ∧
      Fval (Qa y a) U = Fval (Qa y a) y := by
  refine ⟨sqY, 3 / 2, sqU, sqY_frame, sqY_third, sqU_tangent, sqU_unit, ?_,
    sqU_not_orbit, ?_⟩
  · constructor <;> norm_num
  · rw [sqU_Fval, sqY_Fval]

/-- **严格上界命题为假**：下述全称陈述（即目标 1 在 `n=4,k=2` 的形式）不成立。 -/
theorem Fval_Qa_lt_false :
    ¬ (∀ (y : Fin 4 → Fin 2 → ℝ) (a : ℝ) (U : Fin 4 → Fin 2 → ℝ),
        Frame y → ThirdMoment y → IsTangent y U →
        (∀ i, ∑ p, (U i p) ^ 2 = 1) →
        1 < a → a < (2 : ℝ) / ((2 : ℝ) - 1) → ¬ SkewOrbit y U →
        Fval (Qa y a) U < Fval (Qa y a) y) := by
  intro h
  obtain ⟨y, a, U, hfr, h3, htan, hunit, ha, hne, heq⟩ := Fval_Qa_strict_counterexample
  have := h y a U hfr h3 htan hunit ha.1 ha.2 hne
  rw [heq] at this
  exact lt_irrefl _ this

end SDPFormal
