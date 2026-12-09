/-
Proposition 4.4 的三条正交性：

* `C ⊥ R`：切向量族 `C`（中心化投影）与 `R`（`A yᵢ`）正交，用中心化 + 反对称性。
* `C ⊥ A`：`C` 与 `A`（`Pᵢ A yᵢ`）正交，用中心化 + 三阶矩。
* `R ⊥ A`：`R` 与 `A` 正交，用反对称 vs 对称 + 紧框架。

核心几何事实：`Pᵢ = I − yᵢyᵢᵀ` 是正交投影，故
  ⟨Pᵢu, v⟩ = ⟨u,v⟩ − (u·yᵢ)(yᵢ·v)，
  ⟨Pᵢu, Pᵢv⟩ = ⟨u,v⟩ − (u·yᵢ)(yᵢ·v)。
把这些逐点恒等式与矩条件（中心化、紧框架、三阶矩）配合即可。
-/
import SDPFormal.Spectrum.PropFourFourGeom
import SDPFormal.Frames.FourThree
import SDPFormal.Foundation.Bridge

/-!
Module `SDPFormal.Spectrum.Orthogonality`: The three orthogonality statements of Prop 4.4.

See `SDPFormal/Spectrum/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

/-- `A` 场：`vᵢ = Pᵢ (A yᵢ)`。 -/
noncomputable def aField (y : Fin n → Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    Fin n → Fin k → ℝ :=
  fun i p => ∑ q, Proj y i p q * (∑ r, A q r * y i r)

/-! ### 投影的单点恒等式 -/

/-- `∑_q (Pᵢ)_{pq} u_q = u_p − yᵢp (yᵢ·u)`（`cField_apply` 的向量版本）。 -/
theorem Proj_mul_eq (y : Fin n → Fin k → ℝ) (i : Fin n) (u : Fin k → ℝ) (p : Fin k) :
    ∑ q, Proj y i p q * u q = u p - y i p * (∑ q, y i q * u q) := by
  simpa only [cField] using cField_apply y u i p

/-- 内积对称。 -/
theorem ipVec_comm (u w : Fin k → ℝ) : ipVec u w = ipVec w u := by
  unfold ipVec
  exact Finset.sum_congr rfl fun p _ => by ring

/-- 反对称矩阵与 `yᵢ` 的二次型为零：`yᵢ·(A yᵢ) = 0`。 -/
theorem skew_ipVec_zero (y : Fin n → Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : ∀ p q, A q p = - A p q) (i : Fin n) :
    ipVec (y i) (rField y A i) = 0 := by
  simpa only [ipVec, rField] using skew_quad_zero_aux y A hA i

/-- **左投影内积**：`⟨Pᵢu, w⟩ = ⟨u,w⟩ − (u·yᵢ)(yᵢ·w)`。 -/
theorem proj_dot_left (y : Fin n → Fin k → ℝ) (i : Fin n) (u w : Fin k → ℝ) :
    ipVec (fun p => ∑ q, Proj y i p q * u q) w
    = ipVec u w - ipVec u (y i) * ipVec (y i) w := by
  classical
  unfold ipVec
  have hterm : ∀ p, (∑ q, Proj y i p q * u q) * w p
      = (u p - y i p * (∑ q, y i q * u q)) * w p := by
    intro p; rw [Proj_mul_eq]
  simp only [hterm]
  have hexp : (∑ p, (u p - y i p * (∑ q, y i q * u q)) * w p)
      = (∑ p, u p * w p) - (∑ q, y i q * u q) * (∑ p, y i p * w p) := by
    have h : ∀ p, (u p - y i p * (∑ q, y i q * u q)) * w p
        = u p * w p - (∑ q, y i q * u q) * (y i p * w p) := by intro p; ring
    simp only [h]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hexp]
  rw [show (∑ q, y i q * u q) = ∑ p, u p * y i p from
        Finset.sum_congr rfl fun q _ => by ring]

/-- **右投影内积**：`⟨u, Pᵢw⟩ = ⟨u,w⟩ − (u·yᵢ)(yᵢ·w)`。 -/
theorem proj_dot_right (y : Fin n → Fin k → ℝ) (i : Fin n) (u w : Fin k → ℝ) :
    ipVec u (fun p => ∑ q, Proj y i p q * w q)
    = ipVec u w - ipVec u (y i) * ipVec (y i) w := by
  classical
  unfold ipVec
  have hterm : ∀ p, u p * (∑ q, Proj y i p q * w q)
      = u p * (w p - y i p * (∑ q, y i q * w q)) := by
    intro p; rw [Proj_mul_eq]
  simp only [hterm]
  have hexp : (∑ p, u p * (w p - y i p * (∑ q, y i q * w q)))
      = (∑ p, u p * w p) - (∑ q, y i q * w q) * (∑ p, u p * y i p) := by
    have h : ∀ p, u p * (w p - y i p * (∑ q, y i q * w q))
        = u p * w p - (∑ q, y i q * w q) * (u p * y i p) := by intro p; ring
    simp only [h]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hexp]
  ring

/-- **双投影内积**：`⟨Pᵢu, Pᵢw⟩ = ⟨u,w⟩ − (u·yᵢ)(yᵢ·w)`。 -/
theorem center_dot (y : Fin n → Fin k → ℝ) (hunit : ∀ i, ∑ p, (y i p) ^ 2 = 1)
    (i : Fin n) (u w : Fin k → ℝ) :
    ipVec (fun p => u p - y i p * ipVec u (y i))
        (fun p => w p - y i p * ipVec w (y i))
    = ipVec u w - ipVec u (y i) * ipVec w (y i) := by
  classical
  unfold ipVec
  have hterm : ∀ p,
      (u p - y i p * (∑ q, u q * y i q)) * (w p - y i p * (∑ q, w q * y i q))
      = u p * w p - (∑ q, w q * y i q) * (u p * y i p)
        - (∑ q, u q * y i q) * (w p * y i p)
        + (∑ q, u q * y i q) * (∑ q, w q * y i q) * (y i p) ^ 2 := by
    intro p; ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e2 : (∑ p, (∑ q, w q * y i q) * (u p * y i p))
      = (∑ q, w q * y i q) * (∑ p, u p * y i p) := by
    rw [Finset.mul_sum]
  have e3 : (∑ p, (∑ q, u q * y i q) * (w p * y i p))
      = (∑ q, u q * y i q) * (∑ p, w p * y i p) := by
    rw [Finset.mul_sum]
  have e4 : (∑ p, (∑ q, u q * y i q) * (∑ q, w q * y i q) * (y i p) ^ 2)
      = (∑ q, u q * y i q) * (∑ q, w q * y i q) * (∑ p, (y i p) ^ 2) :=
    (Finset.mul_sum (s := Finset.univ) (f := fun p => (y i p) ^ 2)
      (a := (∑ q, u q * y i q) * (∑ q, w q * y i q))).symm
  rw [e2, e3, e4, hunit i]
  ring

/-! ### 求和归零引理 -/

/-- 中心化条件下，任意线性型的行和为零。 -/
theorem linear_sum_zero (y : Fin n → Fin k → ℝ) (hm : ∀ q, ∑ i, y i q = 0)
    (F : Fin k → Fin k → ℝ) :
    ∑ i : Fin n, ∑ p : Fin k, ∑ q : Fin k, F p q * y i q = 0 := by
  classical
  rw [show (∑ i, ∑ p, ∑ q, F p q * y i q)
        = ∑ p, ∑ q, F p q * (∑ i, y i q) from ?_]
  · refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    rw [hm q, mul_zero]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]

/-- 三阶矩为零时，任意三次型的行和为零。 -/
theorem third_sum_zero (y : Fin n → Fin k → ℝ) (h3 : ThirdMoment y)
    (F : Fin k → Fin k → Fin k → ℝ) :
    ∑ i : Fin n, ∑ p : Fin k, ∑ q : Fin k, ∑ r : Fin k,
      F p q r * (y i p * y i q * y i r) = 0 := by
  classical
  rw [show (∑ i, ∑ p, ∑ q, ∑ r, F p q r * (y i p * y i q * y i r))
        = ∑ p, ∑ q, ∑ r, F p q r * (∑ i, y i p * y i q * y i r) from ?_]
  · refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => ?_
    rw [h3 p q r, mul_zero]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]

/-- 反对称矩阵与对称矩阵的 Frobenius 内积为零。 -/
theorem skew_sym_frob_zero (A1 A2 : Matrix (Fin k) (Fin k) ℝ)
    (h1 : ∀ p q, A1 q p = - A1 p q) (h2 : ∀ p q, A2 p q = A2 q p) :
    ∑ p : Fin k, ∑ q : Fin k, A1 p q * A2 p q = 0 := by
  classical
  have hstep : (∑ p, ∑ q, A1 p q * A2 p q) = ∑ p, ∑ q, A1 q p * A2 q p := by
    rw [Finset.sum_comm]
  have hzero : (∑ p, ∑ q, (A1 p q * A2 p q + A1 q p * A2 q p)) = 0 := by
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    rw [h1 p q, h2 q p]; ring
  have hsplit : (∑ p, ∑ q, (A1 p q * A2 p q + A1 q p * A2 q p))
      = (∑ p, ∑ q, A1 p q * A2 p q) + (∑ p, ∑ q, A1 q p * A2 q p) := by
    simp only [Finset.sum_add_distrib]
  linarith

/-- `∑_r f r * (if q = r then c else 0) = f q * c`。 -/
theorem sum_ite_mul_cond {f : Fin k → ℝ} (c : ℝ) (q : Fin k) :
    ∑ r : Fin k, f r * (if q = r then c else 0) = f q * c := by
  rw [show (∑ r : Fin k, f r * (if q = r then c else 0))
        = ∑ r : Fin k, f r * (if r = q then c else 0) from
      Finset.sum_congr rfl fun r _ => by by_cases h : q = r <;> simp [h, eq_comm]]
  exact sum_ite_mul_right (f := f) c q

/-! ### 三条正交性定理 -/

/-- **定理 1（`C ⊥ R`）**：`⟨Pᵢb, A yᵢ⟩` 中二次项由反对称性归零，一次项由中心化归零。 -/
theorem C_orth_R (y : Fin n → Fin k → ℝ) (hfr : Frame y) (b : Fin k → ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) (hA : ∀ p q, A q p = - A p q) :
    ipField (cField y b) (rField y A) = 0 := by
  classical
  have hpt : ∀ i, ipVec (cField y b i) (rField y A i) = ipVec b (rField y A i) := by
    intro i
    rw [show cField y b i = fun p => ∑ q, Proj y i p q * b q from rfl]
    rw [proj_dot_left y i b (rField y A i)]
    rw [skew_ipVec_zero y A hA i, mul_zero, sub_zero]
  unfold ipField
  simp only [hpt]
  have hS : (∑ i, ipVec b (rField y A i)) = 0 := by
    unfold ipVec
    rw [show (∑ i, ∑ p, b p * rField y A i p)
          = ∑ i, ∑ p, ∑ q, (b p * A p q) * y i q from
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ =>
          (show b p * rField y A i p = ∑ q, (b p * A p q) * y i q from by
            show b p * (∑ q, A p q * y i q) = ∑ q, (b p * A p q) * y i q
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ => by ring)]
    exact linear_sum_zero y hfr.meanzero (fun p q => b p * A p q)
  exact hS

/-- **定理 2（`C ⊥ A`）**：`⟨Pᵢb, PᵢA yᵢ⟩` 归约为 `b·(Ayᵢ) − (b·yᵢ)(yᵢ·Ayᵢ)`，
前项由中心化归零，后项为三次型、由三阶矩归零。 -/
theorem C_orth_A (y : Fin n → Fin k → ℝ) (hfr : Frame y) (h3 : ThirdMoment y)
    (b : Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (hAsym : ∀ p q, A p q = A q p) (htr : ∑ p, A p p = 0) :
    ipField (cField y b) (aField y A) = 0 := by
  classical
  have hpt : ∀ i, ipVec (cField y b i) (aField y A i)
      = ipVec b (rField y A i) - ipVec b (y i) * ipVec (rField y A i) (y i) := by
    intro i
    have hc : cField y b i = fun p => b p - y i p * ipVec b (y i) := by
      funext p
      rw [show cField y b i p = b p - y i p * (∑ q, y i q * b q) from cField_apply y b i p]
      have hsum : (∑ q, y i q * b q) = ipVec b (y i) := by
        rw [ipVec]
        exact Finset.sum_congr rfl fun q _ => by ring
      rw [hsum]
    have ha : aField y A i = fun p => rField y A i p - y i p * ipVec (rField y A i) (y i) := by
      funext p
      rw [show aField y A i p = ∑ q, Proj y i p q * rField y A i q from rfl]
      rw [Proj_mul_eq y i (rField y A i) p]
      have hsum : (∑ q, y i q * rField y A i q) = ipVec (rField y A i) (y i) := by
        rw [ipVec]
        exact Finset.sum_congr rfl fun q _ => by ring
      rw [hsum]
    rw [hc, ha, center_dot y hfr.unit i b (rField y A i)]
  unfold ipField
  simp only [hpt]
  have hS1 : (∑ i, ipVec b (rField y A i)) = 0 := by
    unfold ipVec
    rw [show (∑ i, ∑ p, b p * rField y A i p)
          = ∑ i, ∑ p, ∑ q, (b p * A p q) * y i q from
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ =>
          (show b p * rField y A i p = ∑ q, (b p * A p q) * y i q from by
            show b p * (∑ q, A p q * y i q) = ∑ q, (b p * A p q) * y i q
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ => by ring)]
    exact linear_sum_zero y hfr.meanzero (fun p q => b p * A p q)
  have hS2 : (∑ i, ipVec b (y i) * ipVec (rField y A i) (y i)) = 0 := by
    unfold ipVec
    have hstep : ∀ i, (∑ p, b p * y i p) * (∑ q, rField y A i q * y i q)
        = ∑ p, ∑ q, ∑ r, (b p * A q r) * (y i p * y i q * y i r) := by
      intro i
      have hinner : (∑ q, rField y A i q * y i q)
          = ∑ q, ∑ r, A q r * (y i r * y i q) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        show (∑ r, A q r * y i r) * y i q = ∑ r, A q r * (y i r * y i q)
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [hinner]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [show (∑ i, (∑ p, b p * y i p) * (∑ q, rField y A i q * y i q))
          = ∑ i, ∑ p, ∑ q, ∑ r, (b p * A q r) * (y i p * y i q * y i r) from
        Finset.sum_congr rfl fun i _ => hstep i]
    exact third_sum_zero y h3 (fun p q r => b p * A q r)
  rw [Finset.sum_sub_distrib, hS1, hS2, sub_self]

/-- **定理 3（`R ⊥ A`）**：`⟨A₁yᵢ, PᵢA₂yᵢ⟩` 的二次项由 `A₁` 反对称归零，
主项 `∑ᵢ (A₁yᵢ)·(A₂yᵢ) = (n/k)·tr(A₁A₂ᵀ) = 0`（反对称 vs 对称）。 -/
theorem R_orth_A (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (A1 A2 : Matrix (Fin k) (Fin k) ℝ) (hA1 : ∀ p q, A1 q p = - A1 p q)
    (hAsym : ∀ p q, A2 p q = A2 q p) :
    ipField (rField y A1) (aField y A2) = 0 := by
  classical
  have hpt : ∀ i, ipVec (rField y A1 i) (aField y A2 i)
      = ipVec (rField y A1 i) (rField y A2 i) := by
    intro i
    rw [show aField y A2 i = fun p => ∑ q, Proj y i p q * rField y A2 i q from rfl]
    rw [proj_dot_right y i (rField y A1 i) (rField y A2 i)]
    rw [show ipVec (rField y A1 i) (y i) = 0 from by
          rw [ipVec_comm (rField y A1 i) (y i)]
          exact skew_ipVec_zero y A1 hA1 i]
    rw [zero_mul, sub_zero]
  unfold ipField
  simp only [hpt]
  have hfinal : (∑ i, ipVec (rField y A1 i) (rField y A2 i)) = 0 := by
    unfold ipVec
    have h1 : (∑ i, ∑ p, rField y A1 i p * rField y A2 i p)
        = ∑ i, ∑ p, ∑ q, ∑ r, (A1 p q * A2 p r) * (y i q * y i r) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
      show (∑ q, A1 p q * y i q) * (∑ r, A2 p r * y i r)
          = ∑ q, ∑ r, (A1 p q * A2 p r) * (y i q * y i r)
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring
    rw [h1]
    have h2 : (∑ i, ∑ p, ∑ q, ∑ r, (A1 p q * A2 p r) * (y i q * y i r))
        = ∑ p, ∑ q, ∑ r, (A1 p q * A2 p r) * (∑ i, y i q * y i r) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
    rw [h2]
    have h3 : ∀ q r : Fin k, (∑ i, y i q * y i r) = if q = r then (n : ℝ) / k else 0 :=
      fun q r => hfr.tight q r
    have h4 : ∀ p q : Fin k,
        (∑ r, (A1 p q * A2 p r) * (if q = r then (n : ℝ) / k else 0))
          = (A1 p q * A2 p q) * ((n : ℝ) / k) := by
      intro p q
      exact sum_ite_mul_cond ((n : ℝ) / k) q
    simp only [h3, h4]
    have hfin : (∑ p : Fin k, ∑ q : Fin k, (A1 p q * A2 p q) * ((n : ℝ) / k)) = 0 := by
      have hs : (∑ p : Fin k, ∑ q : Fin k, A1 p q * A2 p q) = 0 :=
        skew_sym_frob_zero A1 A2 hA1 hAsym
      calc ∑ p, ∑ q, (A1 p q * A2 p q) * ((n : ℝ) / k)
          = ∑ p, (∑ q, A1 p q * A2 p q) * ((n : ℝ) / k) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_mul]
        _ = (∑ p, ∑ q, A1 p q * A2 p q) * ((n : ℝ) / k) := by
            rw [← Finset.sum_mul]
        _ = 0 := by rw [hs, zero_mul]
    exact hfin
  exact hfinal

end SDPFormal
