/-
**Theorem 4.5**（测地线 / Hessian 二次型形式）。

核心恒等式
  `F_{Q_a}(U) − n = ⟨U, 𝓛U⟩`（`⟨·,·⟩ = ipField`），
其中 `𝓛` 是论文的（半）Hessian 算子 `Lop`。由此 `F_{Q_a}` 在单位切方向上
不超过 `n = F_{Q_a}(Y)` 归结为 `𝓛` 在切空间上的半负定性。

本文件交付：
* `ipField_Lop_expand`：`⟨V,𝓛V⟩` 的三项展开（无条件）。
* `sum_ipVec_vbar`、`sum_ipVec_Mmom`：把两项求和化为 `𝔼`-形式。
* `sum_yU_sq`：`∑_{pq}(∑ᵢ yᵢp Uᵢq)² = ∑_{pq}(∑ᵢ Uᵢp yᵢq)²`。
* `Fval_Qa_sub_n_pos`：**目标 1**，`F_{Q_a}(U) − n = ⟨U,𝓛U⟩`。
* `Lop_add`、`Lop_smul`：`𝓛` 关于 `V` 的线性性。
* `Lop_quad_C`、`Lop_quad_A`、`Lop_quad_R`：三个块上的特征值关系（无条件）。

**注意**：无条件的切空间半负定性（`Lop_nonpos_tangent`）与
`Theorem45_geodesic` 已在 `Theorem45Complete.lean` 中用显式
`V = W(𝒞⊕ℛ⊕𝒜) + Z` 分解完成，本文件不重复该结论。此前的条件版
`Theorem45_reduced`（把半负定性当显式假设）已删除，不再出现在导入图中。
-/
import SDPFormal.Foundation.Basic
import SDPFormal.Frames.FourThree
import SDPFormal.Frames.FourThreeValue
import SDPFormal.Spectrum.PropFourFour
import SDPFormal.Spectrum.PropFourFourComplete
import SDPFormal.Spectrum.PropFourFourZ
import SDPFormal.Spectrum.Orthogonality
import SDPFormal.Foundation.Bridge
import SDPFormal.Frames.Moment4
import SDPFormal.Curvature.SchurBound
import SDPFormal.Foundation.Geodesic

/-!
Module `SDPFormal.Spectrum.Theorem45`: Theorem 4.5 in geodesic / Hessian quadratic-form form.

See `SDPFormal/Spectrum/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

/-! ### `⟨V, 𝓛V⟩` 的三项展开 -/

/-- **`⟨V,𝓛V⟩` 的展开**（对任意 `V`，无需假设）：
`⟨V,𝓛V⟩ = −‖V‖² + a·∑ᵢ⟨vᵢ,Pᵢv̄⟩ + k·∑ᵢ⟨vᵢ,Pᵢ(M yᵢ)⟩`。 -/
theorem ipField_Lop_expand (y V : Fin n → Fin k → ℝ) (a : ℝ) :
    ipField V (Lop y V a)
      = -(∑ i, ∑ p, (V i p) ^ 2)
        + a * (∑ i, ipVec (V i) (fun p => ∑ q, Proj y i p q * vbar V q))
        + (k : ℝ) * (∑ i, ipVec (V i) (fun p => ∑ q, Proj y i p q * (∑ r, Mmom y V q r * y i r))) := by
  classical
  have hper : ∀ i : Fin n, ipVec (V i) (Lop y V a i)
      = -(∑ p, (V i p) ^ 2) + a * ipVec (V i) (fun p => ∑ q, Proj y i p q * vbar V q)
        + (k : ℝ) * ipVec (V i) (fun p => ∑ q, Proj y i p q * (∑ r, Mmom y V q r * y i r)) := by
    intro i
    rw [show ipVec (V i) (Lop y V a i) = ∑ p, V i p * Lop y V a i p from rfl]
    have hpt : ∀ p : Fin k, V i p * Lop y V a i p
        = -(V i p * V i p) + a * (V i p * (∑ q, Proj y i p q * vbar V q))
          + (k : ℝ) * (V i p * (∑ q, Proj y i p q * (∑ r, Mmom y V q r * y i r))) := by
      intro p
      simp only [Lop]
      ring
    rw [show (∑ p, V i p * Lop y V a i p)
          = ∑ p, (-(V i p * V i p)
              + a * (V i p * (∑ q, Proj y i p q * vbar V q))
              + (k : ℝ) * (V i p * (∑ q, Proj y i p q * (∑ r, Mmom y V q r * y i r)))) from
        Finset.sum_congr rfl fun p _ => hpt p]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have e1 : (∑ p, -(V i p * V i p)) = -(∑ p, (V i p) ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : (∑ p, a * (V i p * (∑ q, Proj y i p q * vbar V q)))
        = a * ipVec (V i) (fun p => ∑ q, Proj y i p q * vbar V q) := by
      rw [← Finset.mul_sum]
      rfl
    have e3 : (∑ p, (k : ℝ) * (V i p * (∑ q, Proj y i p q * (∑ r, Mmom y V q r * y i r))))
        = (k : ℝ) * ipVec (V i) (fun p => ∑ q, Proj y i p q * (∑ r, Mmom y V q r * y i r)) := by
      rw [← Finset.mul_sum]
      rfl
    rw [e1, e2, e3]
  unfold ipField
  rw [show (∑ i, ipVec (V i) (Lop y V a i))
        = ∑ i, (-(∑ p, (V i p) ^ 2)
            + a * ipVec (V i) (fun p => ∑ q, Proj y i p q * vbar V q)
            + (k : ℝ) * ipVec (V i) (fun p => ∑ q, Proj y i p q * (∑ r, Mmom y V q r * y i r))) from
      Finset.sum_congr rfl fun i _ => hper i]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have f1 : (∑ i, -(∑ p, (V i p) ^ 2)) = -(∑ i, ∑ p, (V i p) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
  have f2 : (∑ i, a * ipVec (V i) (fun p => ∑ q, Proj y i p q * vbar V q))
      = a * ∑ i, ipVec (V i) (fun p => ∑ q, Proj y i p q * vbar V q) := by
    rw [← Finset.mul_sum]
  have f3 : (∑ i, (k : ℝ) * ipVec (V i) (fun p => ∑ q, Proj y i p q * (∑ r, Mmom y V q r * y i r)))
      = (k : ℝ) * ∑ i, ipVec (V i) (fun p => ∑ q, Proj y i p q * (∑ r, Mmom y V q r * y i r)) := by
    rw [← Finset.mul_sum]
  rw [f1, f2, f3]

/-! ### 两个求和化为 `𝔼`-形式 -/

/-- **`∑ᵢ⟨vᵢ, v̄⟩ = (1/n)‖∑ᵢ vᵢ‖²`**。 -/
theorem sum_ipVec_vbar (V : Fin n → Fin k → ℝ) :
    ∑ i, ipVec (V i) (vbar V) = (n : ℝ)⁻¹ * ∑ p, (∑ i, V i p) ^ 2 := by
  classical
  have e0 : ∑ i, ipVec (V i) (vbar V) = ∑ i, ∑ p, V i p * vbar V p := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ipVec (V i) (vbar V) = ∑ p, V i p * vbar V p from rfl]
  rw [e0, Finset.sum_comm]
  have e1 : ∀ p : Fin k, (∑ i, V i p * vbar V p) = (∑ i, V i p) * vbar V p :=
    fun p => by rw [Finset.sum_mul]
  rw [show (∑ p, ∑ i, V i p * vbar V p) = ∑ p, (∑ i, V i p) * vbar V p from
        Finset.sum_congr rfl fun p _ => e1 p]
  have e2 : ∀ p : Fin k, (∑ i, V i p) * vbar V p
      = (n : ℝ)⁻¹ * ((∑ i, V i p) * (∑ j, V j p)) := by
    intro p
    rw [vbar]
    ring
  rw [show (∑ p, (∑ i, V i p) * vbar V p)
        = ∑ p, (n : ℝ)⁻¹ * ((∑ i, V i p) * (∑ j, V j p)) from
      Finset.sum_congr rfl fun p _ => e2 p]
  have e3 : ∀ p : Fin k,
      (n : ℝ)⁻¹ * ((∑ i, V i p) * (∑ j, V j p))
        = (n : ℝ)⁻¹ * ((∑ i, V i p) * (∑ i, V i p)) := by
    intro p
    have h : (∑ j, V j p) = (∑ i, V i p) := Finset.sum_congr rfl fun x _ => rfl
    rw [h]
  rw [show (∑ p, (n : ℝ)⁻¹ * ((∑ i, V i p) * (∑ j, V j p)))
        = ∑ p, (n : ℝ)⁻¹ * ((∑ i, V i p) * (∑ i, V i p)) from
      Finset.sum_congr rfl fun p _ => e3 p]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **`∑ᵢ⟨vᵢ, M yᵢ⟩ = (1/n)∑_{pq}(∑ᵢ vᵢp yᵢq)²`**，其中 `M = Mmom y V`。 -/
theorem sum_ipVec_Mmom (y V : Fin n → Fin k → ℝ) :
    ∑ i, ipVec (V i) (fun p => ∑ r, Mmom y V p r * y i r)
      = (n : ℝ)⁻¹ * ∑ p, ∑ q, (∑ i, V i p * y i q) ^ 2 := by
  classical
  have hterm : ∀ i : Fin n, ipVec (V i) (fun p => ∑ r, Mmom y V p r * y i r)
      = ∑ p, ∑ r, V i p * ((n : ℝ)⁻¹ * (∑ j, V j p * y j r)) * y i r := by
    intro i
    rw [show ipVec (V i) (fun p => ∑ r, Mmom y V p r * y i r)
          = ∑ p, V i p * (∑ r, Mmom y V p r * y i r) from rfl]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show Mmom y V p r = (n : ℝ)⁻¹ * (∑ j, V j p * y j r) from rfl]
    ring
  rw [show (∑ i, ipVec (V i) (fun p => ∑ r, Mmom y V p r * y i r))
        = ∑ i, ∑ p, ∑ r, V i p * ((n : ℝ)⁻¹ * (∑ j, V j p * y j r)) * y i r from
      Finset.sum_congr rfl fun i _ => hterm i]
  rw [sum_swap3' (α := Fin n) (β := Fin k) (γ := Fin k)
        (F := fun i p r => V i p * ((n : ℝ)⁻¹ * (∑ j, V j p * y j r)) * y i r)]
  have hpr : ∀ p r : Fin k,
      (∑ i, V i p * ((n : ℝ)⁻¹ * (∑ j, V j p * y j r)) * y i r)
      = (n : ℝ)⁻¹ * ((∑ j, V j p * y j r) * (∑ i, V i p * y i r)) := by
    intro p r
    have e : ∀ i : Fin n, V i p * ((n : ℝ)⁻¹ * (∑ j, V j p * y j r)) * y i r
        = ((n : ℝ)⁻¹ * (∑ j, V j p * y j r)) * (V i p * y i r) := fun i => by ring
    rw [show (∑ i, V i p * ((n : ℝ)⁻¹ * (∑ j, V j p * y j r)) * y i r)
          = ∑ i, ((n : ℝ)⁻¹ * (∑ j, V j p * y j r)) * (V i p * y i r) from
        Finset.sum_congr rfl fun i _ => e i]
    rw [← Finset.mul_sum]
    ring
  rw [show (∑ p, ∑ r, ∑ i, V i p * ((n : ℝ)⁻¹ * (∑ j, V j p * y j r)) * y i r)
        = ∑ p, ∑ r, (n : ℝ)⁻¹ * ((∑ j, V j p * y j r) * (∑ i, V i p * y i r)) from
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => hpr p r]
  have hsq : ∀ p r : Fin k,
      (n : ℝ)⁻¹ * ((∑ j, V j p * y j r) * (∑ i, V i p * y i r))
        = (n : ℝ)⁻¹ * ((∑ i, V i p * y i r) * (∑ i, V i p * y i r)) := by
    intro p r
    have h : (∑ j, V j p * y j r) = (∑ i, V i p * y i r) := Finset.sum_congr rfl fun x _ => rfl
    rw [h]
  rw [show (∑ p, ∑ r, (n : ℝ)⁻¹ * ((∑ j, V j p * y j r) * (∑ i, V i p * y i r)))
        = ∑ p, ∑ r, (n : ℝ)⁻¹ * ((∑ i, V i p * y i r) * (∑ i, V i p * y i r)) from
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => hsq p r]
  have hpull : (∑ p, ∑ r, (n : ℝ)⁻¹ * ((∑ i, V i p * y i r) * (∑ i, V i p * y i r)))
      = (n : ℝ)⁻¹ * ∑ p, ∑ r, ((∑ i, V i p * y i r) * (∑ i, V i p * y i r)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
  rw [hpull]
  congr 1
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring

/-- **`∑_{pq}(∑ᵢ yᵢp vᵢq)² = ∑_{pq}(∑ᵢ vᵢp yᵢq)²`**（指标互换）。 -/
theorem sum_yU_sq (y V : Fin n → Fin k → ℝ) :
    ∑ p, ∑ q, (∑ i, y i p * V i q) ^ 2 = ∑ p, ∑ q, (∑ i, V i p * y i q) ^ 2 := by
  have e : ∀ p q : Fin k, (∑ i, y i p * V i q) = ∑ i, V i q * y i p :=
    fun p q => Finset.sum_congr rfl fun i _ => by ring
  rw [show (∑ p, ∑ q, (∑ i, y i p * V i q) ^ 2)
        = ∑ p, ∑ q, (∑ i, V i q * y i p) ^ 2 from
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [e p q]]
  rw [Finset.sum_comm]

/-! ### 目标 1：`F_{Q_a}(U) − n = ⟨U, 𝓛U⟩` -/

/-- **目标 1**：在单位行 `‖uᵢ‖ = 1` 与切向 `uᵢ ⊥ yᵢ` 下，
`F_{Q_a}(U) − n = ⟨U, 𝓛U⟩`（`n = F_{Q_a}(Y)`）。 -/
theorem Fval_Qa_sub_n_pos (y : Fin n → Fin k → ℝ) (a : ℝ) (U : Fin n → Fin k → ℝ)
    (hn : 0 < n) (hk : 0 < k)
    (hU : ∀ i, ∑ p, (U i p) ^ 2 = 1)
    (htan : ∀ i, ∑ p, y i p * U i p = 0) :
    Fval (Qa y a) U - (n : ℝ) = ipField U (Lop y U a) := by
  classical
  have hu : ∀ i, ipVec (U i) (y i) = 0 := by
    intro i
    rw [show ipVec (U i) (y i) = ∑ p, U i p * y i p from rfl]
    rw [show (∑ p, U i p * y i p) = ∑ p, y i p * U i p from
          Finset.sum_congr rfl fun p _ => by ring]
    exact htan i
  have hprojV : ∀ i, ipVec (U i) (fun p => ∑ q, Proj y i p q * vbar U q) = ipVec (U i) (vbar U) := by
    intro i
    rw [proj_dot_right y i (U i) (vbar U), hu i, zero_mul, sub_zero]
  have hprojM : ∀ i, ipVec (U i) (fun p => ∑ q, Proj y i p q * (∑ r, Mmom y U q r * y i r))
      = ipVec (U i) (fun p => ∑ r, Mmom y U p r * y i r) := by
    intro i
    rw [proj_dot_right y i (U i) (fun p => ∑ r, Mmom y U p r * y i r), hu i, zero_mul, sub_zero]
  have hV : (∑ i, ipVec (U i) (fun p => ∑ q, Proj y i p q * vbar U q))
      = (n : ℝ)⁻¹ * (∑ p, (∑ i, U i p) ^ 2) := by
    rw [show (∑ i, ipVec (U i) (fun p => ∑ q, Proj y i p q * vbar U q))
          = ∑ i, ipVec (U i) (vbar U) from Finset.sum_congr rfl fun i _ => hprojV i]
    exact sum_ipVec_vbar U
  have hM : (∑ i, ipVec (U i) (fun p => ∑ q, Proj y i p q * (∑ r, Mmom y U q r * y i r)))
      = (n : ℝ)⁻¹ * (∑ p, ∑ q, (∑ i, U i p * y i q) ^ 2) := by
    rw [show (∑ i, ipVec (U i) (fun p => ∑ q, Proj y i p q * (∑ r, Mmom y U q r * y i r)))
          = ∑ i, ipVec (U i) (fun p => ∑ r, Mmom y U p r * y i r) from
        Finset.sum_congr rfl fun i _ => hprojM i]
    exact sum_ipVec_Mmom y U
  have hsumU : (∑ i, ∑ p, (U i p) ^ 2) = (n : ℝ) := by
    rw [Finset.sum_congr rfl (fun i _ => hU i)]
    simp
  have hLop : ipField U (Lop y U a)
      = -(n : ℝ) + a * ((n : ℝ)⁻¹ * (∑ p, (∑ i, U i p) ^ 2))
        + (k : ℝ) * ((n : ℝ)⁻¹ * (∑ p, ∑ q, (∑ i, U i p * y i q) ^ 2)) := by
    rw [ipField_Lop_expand]
    rw [hsumU, hV, hM]
  have hF := Fval_Qa_eq y U a
  have hS : (∑ p, ∑ q, (∑ i, y i p * U i q) ^ 2) = ∑ p, ∑ q, (∑ i, U i p * y i q) ^ 2 :=
    sum_yU_sq y U
  rw [hLop, hF, hS]
  rw [show a / (n : ℝ) = a * (n : ℝ)⁻¹ from div_eq_mul_inv ..
      , show (k : ℝ) / (n : ℝ) = (k : ℝ) * (n : ℝ)⁻¹ from div_eq_mul_inv ..]
  ring

/-! ### 降级 B：线性性与二次型形式的特征值关系 -/

/-- **`𝓛` 的加性**：`𝓛(V+W) = 𝓛V + 𝓛W`。 -/
theorem Lop_add (y V W : Fin n → Fin k → ℝ) (a : ℝ) :
    Lop y (V + W) a = Lop y V a + Lop y W a := by
  classical
  have hv : vbar (V + W) = vbar V + vbar W := by
    funext q
    simp only [vbar, Pi.add_apply, Finset.sum_add_distrib, mul_add]
  have hM : ∀ q r, Mmom y (V + W) q r = Mmom y V q r + Mmom y W q r := by
    intro q r
    simp only [Mmom, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  funext i p
  simp only [Lop, hv, Pi.add_apply, hM]
  have e1 : (∑ q, Proj y i p q * (vbar V q + vbar W q))
      = (∑ q, Proj y i p q * vbar V q) + (∑ q, Proj y i p q * vbar W q) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  have e2 : (∑ q, Proj y i p q * (∑ r, (Mmom y V q r + Mmom y W q r) * y i r))
      = (∑ q, Proj y i p q * (∑ r, Mmom y V q r * y i r))
        + (∑ q, Proj y i p q * (∑ r, Mmom y W q r * y i r)) := by
    have ein : ∀ q : Fin k, (∑ r, (Mmom y V q r + Mmom y W q r) * y i r)
        = (∑ r, Mmom y V q r * y i r) + (∑ r, Mmom y W q r * y i r) := by
      intro q
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [show (∑ q, Proj y i p q * (∑ r, (Mmom y V q r + Mmom y W q r) * y i r))
          = ∑ q, Proj y i p q * ((∑ r, Mmom y V q r * y i r) + (∑ r, Mmom y W q r * y i r)) from
        Finset.sum_congr rfl fun q _ => by rw [ein q]]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [e1, e2]
  ring

/-- **`𝓛` 的齐性**：`𝓛(c·V) = c·(𝓛V)`。 -/
theorem Lop_smul (y V : Fin n → Fin k → ℝ) (a c : ℝ) :
    Lop y (c • V) a = c • Lop y V a := by
  classical
  have hv : vbar (c • V) = c • vbar V := by
    funext q
    simp only [vbar, Pi.smul_apply, smul_eq_mul]
    rw [show (∑ i, c * V i q) = c * ∑ i, V i q from by rw [Finset.mul_sum]]
    ring
  have hM : ∀ q r, Mmom y (c • V) q r = c * Mmom y V q r := by
    intro q r
    simp only [Mmom, Pi.smul_apply, smul_eq_mul]
    rw [show (∑ i, c * V i q * y i r) = c * ∑ i, V i q * y i r from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring]
    ring
  funext i p
  simp only [Lop, hv, Pi.smul_apply, smul_eq_mul, hM]
  have e1 : (∑ q, Proj y i p q * (c * vbar V q)) = c * ∑ q, Proj y i p q * vbar V q := by
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  have e2 : (∑ q, Proj y i p q * (∑ r, (c * Mmom y V q r) * y i r))
      = c * ∑ q, Proj y i p q * (∑ r, Mmom y V q r * y i r) := by
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have er : (∑ r, (c * Mmom y V q r) * y i r) = c * ∑ r, Mmom y V q r * y i r := by
      conv_rhs => rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [er]
    ring
  rw [e1, e2]
  ring

/-- **`C` 子空间上的二次型**：`⟨c_b, 𝓛 c_b⟩ = (a(k−1)/k − 1)·‖c_b‖²`。 -/
theorem Lop_quad_C (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (b : Fin k → ℝ) (a : ℝ)
    (hn : 0 < n) (hk : 0 < k) :
    ipField (cField y b) (Lop y (cField y b) a)
      = (a * ((k : ℝ) - 1) / (k : ℝ) - 1) * ipField (cField y b) (cField y b) := by
  classical
  have hv : ∀ i p, Lop y (cField y b) a i p
      = (a * ((k : ℝ) - 1) / (k : ℝ) - 1) * cField y b i p := by
    intro i p
    have hthis := Lop_Pb y hfr h3 b a hk hn i p
    exact hthis
  have hpull : (∑ i, ∑ p, (a * ((k : ℝ) - 1) / (k : ℝ) - 1) * (cField y b i p * cField y b i p))
      = (a * ((k : ℝ) - 1) / (k : ℝ) - 1) * (∑ i, ∑ p, cField y b i p * cField y b i p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  calc ipField (cField y b) (Lop y (cField y b) a)
      = ∑ i, ∑ p, cField y b i p * Lop y (cField y b) a i p := rfl
    _ = ∑ i, ∑ p, cField y b i p * ((a * ((k : ℝ) - 1) / (k : ℝ) - 1) * cField y b i p) := by
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by rw [hv i p]
    _ = ∑ i, ∑ p, (a * ((k : ℝ) - 1) / (k : ℝ) - 1) * (cField y b i p * cField y b i p) := by
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring
    _ = (a * ((k : ℝ) - 1) / (k : ℝ) - 1) * (∑ i, ∑ p, cField y b i p * cField y b i p) := hpull
    _ = (a * ((k : ℝ) - 1) / (k : ℝ) - 1) * ipField (cField y b) (cField y b) := rfl

/-- **`A` 子空间上的二次型**：`⟨a_A, 𝓛 a_A⟩ = (k/(k+2) − 1)·‖a_A‖²`。 -/
theorem Lop_quad_A (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (A : Matrix (Fin k) (Fin k) ℝ) (hAsym : ∀ p q, A p q = A q p)
    (htr : ∑ p, A p p = 0) (a : ℝ) (hn : 0 < n) (hk : 0 < k) :
    ipField (aField y A) (Lop y (aField y A) a)
      = ((k : ℝ) / ((k : ℝ) + 2) - 1) * ipField (aField y A) (aField y A) := by
  classical
  have hv : ∀ i p, Lop y (aField y A) a i p
      = ((k : ℝ) / ((k : ℝ) + 2) - 1) * aField y A i p := by
    intro i p
    have hthis := Lop_PAy_of_fourth y hfr h3 h4m A hAsym htr a hk hn i p
    exact hthis
  have hpull : (∑ i, ∑ p, ((k : ℝ) / ((k : ℝ) + 2) - 1) * (aField y A i p * aField y A i p))
      = ((k : ℝ) / ((k : ℝ) + 2) - 1) * (∑ i, ∑ p, aField y A i p * aField y A i p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  calc ipField (aField y A) (Lop y (aField y A) a)
      = ∑ i, ∑ p, aField y A i p * Lop y (aField y A) a i p := rfl
    _ = ∑ i, ∑ p, aField y A i p * (((k : ℝ) / ((k : ℝ) + 2) - 1) * aField y A i p) := by
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by rw [hv i p]
    _ = ∑ i, ∑ p, ((k : ℝ) / ((k : ℝ) + 2) - 1) * (aField y A i p * aField y A i p) := by
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring
    _ = ((k : ℝ) / ((k : ℝ) + 2) - 1) * (∑ i, ∑ p, aField y A i p * aField y A i p) := hpull
    _ = ((k : ℝ) / ((k : ℝ) + 2) - 1) * ipField (aField y A) (aField y A) := rfl

/-- **`R` 子空间上的二次型**：`⟨r_A, 𝓛 r_A⟩ = 0`（`Aᵀ = −A`）。 -/
theorem Lop_quad_R (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (A : Matrix (Fin k) (Fin k) ℝ) (hAskew : ∀ p q, A q p = - A p q)
    (a : ℝ) (hn : 0 < n) (hk : 0 < k) :
    ipField (rField y A) (Lop y (rField y A) a) = 0 := by
  classical
  have hv : ∀ i p, Lop y (rField y A) a i p = 0 := by
    intro i p
    have hthis := Lop_skew y hfr A hAskew a hk hn i p
    exact hthis
  calc ipField (rField y A) (Lop y (rField y A) a)
      = ∑ i, ∑ p, rField y A i p * Lop y (rField y A) a i p := rfl
    _ = ∑ i, ∑ p, rField y A i p * (0 : ℝ) := by
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by rw [hv i p]
    _ = 0 := by simp

/-! ### 三个特征子空间上的完整结论（不需要子空间分解）

下面三条给出：当方向 `U` *整个落在*某个特征子空间里时，Theorem 4.5 的结论
`F_{Q_a}(U) ≤ n` 成立。它们只用 `Fval_Qa_sub_n_pos` 与降级 B 的特征值关系，
不依赖切空间的整体分解。 -/

/-- **`C` 块**：方向 `U = cField y b` 时 `F_{Q_a}(U) ≤ n`。 -/
theorem Theorem45_C_block (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (hn : 0 < n) (hk : 2 ≤ k) (a : ℝ)
    (ha2 : a ≤ (k : ℝ) / ((k : ℝ) - 1))
    (b : Fin k → ℝ) (hU : ∀ i, ∑ p, (cField y b i p) ^ 2 = 1)
    (htan : ∀ i, ∑ p, y i p * cField y b i p = 0) :
    Fval (Qa y a) (cField y b) ≤ (n : ℝ) := by
  have hk0 : 0 < k := by omega
  have hq := Lop_quad_C y hfr h3 b a hn hk0
  have hsub := Fval_Qa_sub_n_pos y a (cField y b) hn hk0 hU htan
  have hnorm : ipField (cField y b) (cField y b) = (n : ℝ) := by
    rw [show ipField (cField y b) (cField y b)
          = ∑ i, ∑ p, cField y b i p * cField y b i p from rfl]
    rw [show (∑ i, ∑ p, cField y b i p * cField y b i p)
          = ∑ i, ∑ p, (cField y b i p) ^ 2 from
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring]
    rw [Finset.sum_congr rfl fun i _ => hU i]
    simp
  have hlam : a * ((k : ℝ) - 1) / (k : ℝ) - 1 ≤ 0 := by
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
    have h1 : a * ((k : ℝ) - 1) ≤ (k : ℝ) := by
      have h := mul_le_mul_of_nonneg_right ha2 (le_of_lt hk1)
      rwa [div_mul_cancel₀ ((k : ℝ)) (ne_of_gt hk1)] at h
    have he : a * ((k : ℝ) - 1) / (k : ℝ) - 1
        = (a * ((k : ℝ) - 1) - (k : ℝ)) / (k : ℝ) := by
      field_simp
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hkpos)
  have hval : Fval (Qa y a) (cField y b) - (n : ℝ)
      = (a * ((k : ℝ) - 1) / (k : ℝ) - 1) * (n : ℝ) := by
    rw [hsub, hq, hnorm]
  have hnR : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hle : (a * ((k : ℝ) - 1) / (k : ℝ) - 1) * (n : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hlam hnR
  linarith [hval, hle]

/-- **`A` 块**：方向 `U = aField y A`（`A` 对称无迹）时 `F_{Q_a}(U) ≤ n`。 -/
theorem Theorem45_A_block (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (hn : 0 < n) (hk : 2 ≤ k) (a : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) (hAsym : ∀ p q, A p q = A q p)
    (htr : ∑ p, A p p = 0)
    (hU : ∀ i, ∑ p, (aField y A i p) ^ 2 = 1)
    (htan : ∀ i, ∑ p, y i p * aField y A i p = 0) :
    Fval (Qa y a) (aField y A) ≤ (n : ℝ) := by
  have hk0 : 0 < k := by omega
  have hq := Lop_quad_A y hfr h3 h4m A hAsym htr a hn hk0
  have hsub := Fval_Qa_sub_n_pos y a (aField y A) hn hk0 hU htan
  have hnorm : ipField (aField y A) (aField y A) = (n : ℝ) := by
    rw [show ipField (aField y A) (aField y A)
          = ∑ i, ∑ p, aField y A i p * aField y A i p from rfl]
    rw [show (∑ i, ∑ p, aField y A i p * aField y A i p)
          = ∑ i, ∑ p, (aField y A i p) ^ 2 from
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring]
    rw [Finset.sum_congr rfl fun i _ => hU i]
    simp
  have hlam : (k : ℝ) / ((k : ℝ) + 2) - 1 ≤ 0 := by
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
      linarith
    have he : (k : ℝ) / ((k : ℝ) + 2) - 1 = ((k : ℝ) - ((k : ℝ) + 2)) / ((k : ℝ) + 2) := by
      field_simp
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hk2)
  have hval : Fval (Qa y a) (aField y A) - (n : ℝ)
      = ((k : ℝ) / ((k : ℝ) + 2) - 1) * (n : ℝ) := by
    rw [hsub, hq, hnorm]
  have hnR : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hle : ((k : ℝ) / ((k : ℝ) + 2) - 1) * (n : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hlam hnR
  linarith [hval, hle]

/-- **`R` 块**：方向 `U = rField y A`（`A` 反对称）时 `F_{Q_a}(U) = n`
（等号，正是轨道方向）。 -/
theorem Theorem45_R_block (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (hn : 0 < n) (hk : 2 ≤ k) (a : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) (hAskew : ∀ p q, A q p = - A p q)
    (hU : ∀ i, ∑ p, (rField y A i p) ^ 2 = 1)
    (htan : ∀ i, ∑ p, y i p * rField y A i p = 0) :
    Fval (Qa y a) (rField y A) = (n : ℝ) := by
  have hk0 : 0 < k := by omega
  have hq := Lop_quad_R y hfr A hAskew a hn hk0
  have hsub := Fval_Qa_sub_n_pos y a (rField y A) hn hk0 hU htan
  have hzero : Fval (Qa y a) (rField y A) - (n : ℝ) = 0 := by rw [hsub, hq]
  linarith

end SDPFormal
