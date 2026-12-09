/-
`𝓛` 在半 Hessian 意义下的半负定性（`C ⊕ R ⊕ A` 部分）。

已有：`Lop_quad_C`、`Lop_quad_A`、`Lop_quad_R`（三个特征子空间上的二次型关系）、
`C_orth_R`、`C_orth_A`、`R_orth_A`（两两正交）、`Lop_Z`（与三者都正交处 `𝓛 = −I`）。

本文件补上把这些拼起来所需的东西：
* `ipField` 的双线性/对称性/非负性；
* `Lop_quad_W`：对 `w = cField b + aField A + rField K`（`A` 对称无迹、`K` 反对称），
  `⟨w, 𝓛w⟩ ≤ 0`（当 `a ≤ k/(k−1)`）。

于是 `𝓛` 在 `C + R + A` 上负半定、在 `Z` 上 `= −I`。剩下的唯一缺口是
"任意切向量可分解为 `C+R+A` 与 `Z` 的正交和"，即需要 `Fin n → Fin k → ℝ` 上的
`InnerProductSpace` 结构（用于 `Submodule.orthogonal` 与 `W ⊔ Wᗮ = ⊤`）。
-/
import SDPFormal.Spectrum.Orthogonality
import SDPFormal.Spectrum.PropFourFourZ
import SDPFormal.Spectrum.Theorem45

/-!
Module `SDPFormal.Spectrum.LandscapeNeg`: Seminegativity of the operator on C ⊕ R ⊕ A.

See `SDPFormal/Spectrum/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

/-! ### `ipField` 的基本代数性质 -/

theorem ipField_add_left (V W Z : Fin n → Fin k → ℝ) :
    ipField (V + W) Z = ipField V Z + ipField W Z := by
  unfold ipField ipVec
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem ipField_add_right (V W Z : Fin n → Fin k → ℝ) :
    ipField V (W + Z) = ipField V W + ipField V Z := by
  unfold ipField ipVec
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem ipField_smul_left (c : ℝ) (V Z : Fin n → Fin k → ℝ) :
    ipField (c • V) Z = c * ipField V Z := by
  unfold ipField ipVec
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

theorem ipField_smul_right (c : ℝ) (V Z : Fin n → Fin k → ℝ) :
    ipField V (c • Z) = c * ipField V Z := by
  unfold ipField ipVec
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

theorem ipField_zero_right (V : Fin n → Fin k → ℝ) : ipField V 0 = 0 := by
  unfold ipField ipVec
  simp

theorem ipField_comm (V W : Fin n → Fin k → ℝ) : ipField V W = ipField W V := by
  unfold ipField ipVec
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring

theorem ipField_self_nonneg (V : Fin n → Fin k → ℝ) : 0 ≤ ipField V V := by
  unfold ipField ipVec
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ => mul_self_nonneg _

/-! ### `𝓛` 在 `C + R + A` 上负半定 -/

theorem Lop_quad_W (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (b : Fin k → ℝ) (As Ks : Matrix (Fin k) (Fin k) ℝ)
    (hAsym : ∀ p q, As p q = As q p) (htr : ∑ p, As p p = 0)
    (hKs : ∀ p q, Ks q p = - Ks p q)
    (a : ℝ) (hn : 0 < n) (hk : 0 < k) (hk1 : 1 < k)
    (ha : a ≤ (k : ℝ) / ((k : ℝ) - 1)) :
    ipField (fun i p => cField y b i p + aField y As i p + rField y Ks i p)
      (Lop y (fun i p => cField y b i p + aField y As i p + rField y Ks i p) a) ≤ 0 := by
  classical
  set c : Fin n → Fin k → ℝ := cField y b with hc
  set AS : Fin n → Fin k → ℝ := aField y As with hAS
  set KS : Fin n → Fin k → ℝ := rField y Ks with hKS
  show ipField (c + AS + KS) (Lop y (c + AS + KS) a) ≤ 0
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1R : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    linarith
  -- `𝓛` 线性
  have hLadd : Lop y (c + AS + KS) a = Lop y c a + Lop y AS a + Lop y KS a := by
    rw [Lop_add, Lop_add]
  -- 三个方向的 `𝓛` 作用
  have hLc : Lop y c a = (a * ((k : ℝ) - 1) / (k : ℝ) - 1) • c := by
    funext i p
    rw [hc]
    show Lop y (fun i p => ∑ q, Proj y i p q * b q) a i p
        = (a * ((k : ℝ) - 1) / (k : ℝ) - 1) * (∑ q, Proj y i p q * b q)
    exact Lop_Pb y hfr h3 b a hk hn i p
  have hLA : Lop y AS a = ((k : ℝ) / ((k : ℝ) + 2) - 1) • AS := by
    funext i p
    rw [hAS]
    show Lop y (fun i p => ∑ q, Proj y i p q * (∑ r, As q r * y i r)) a i p
        = ((k : ℝ) / ((k : ℝ) + 2) - 1) * (∑ q, Proj y i p q * (∑ r, As q r * y i r))
    exact Lop_PAy_of_fourth y hfr h3 h4m As hAsym htr a hk hn i p
  have hLK : Lop y KS a = 0 := by
    funext i p
    rw [hKS]
    show Lop y (fun i p => ∑ q, Ks p q * y i q) a i p = 0
    exact Lop_skew y hfr Ks hKs a hk hn i p
  -- 交叉项在 `ipField` 下的取值
  have hcA : ipField c AS = 0 := by
    simpa only [hc, hAS] using C_orth_A y hfr h3 b As hAsym htr
  have hcK : ipField c KS = 0 := by
    simpa only [hc, hKS] using C_orth_R y hfr b Ks hKs
  have hAK : ipField AS KS = 0 := by
    rw [ipField_comm]
    simpa only [hAS, hKS] using R_orth_A y hfr Ks As hKs hAsym
  -- 展开成九项
  have hq : ipField (c + AS + KS) (Lop y (c + AS + KS) a)
      = ipField c (Lop y c a) + ipField AS (Lop y AS a) + ipField KS (Lop y KS a)
        + ipField c (Lop y AS a) + ipField c (Lop y KS a)
        + ipField AS (Lop y c a) + ipField AS (Lop y KS a)
        + ipField KS (Lop y c a) + ipField KS (Lop y AS a) := by
    rw [hLadd]
    simp only [ipField_add_left, ipField_add_right]
    ring
  rw [hq]
  -- 逐项化简
  have e1 : ipField KS (Lop y KS a) = 0 := by rw [hLK, ipField_zero_right]
  have e2 : ipField c (Lop y AS a) = 0 := by rw [hLA, ipField_smul_right, hcA, mul_zero]
  have e3 : ipField c (Lop y KS a) = 0 := by rw [hLK, ipField_zero_right]
  have e4 : ipField AS (Lop y KS a) = 0 := by rw [hLK, ipField_zero_right]
  have e5 : ipField AS (Lop y c a) = 0 := by
    rw [hLc, ipField_smul_right, ipField_comm, hcA, mul_zero]
  have e6 : ipField KS (Lop y c a) = 0 := by
    rw [hLc, ipField_smul_right, ipField_comm, hcK, mul_zero]
  have e7 : ipField KS (Lop y AS a) = 0 := by
    rw [hLA, ipField_smul_right, ipField_comm, hAK, mul_zero]
  rw [e1, e2, e3, e4, e5, e6, e7]
  have dC : ipField c (Lop y c a) = (a * ((k : ℝ) - 1) / (k : ℝ) - 1) * ipField c c := by
    simpa only [hc] using Lop_quad_C y hfr h3 b a hn hk
  have dA : ipField AS (Lop y AS a) = ((k : ℝ) / ((k : ℝ) + 2) - 1) * ipField AS AS := by
    simpa only [hAS] using Lop_quad_A y hfr h3 h4m As hAsym htr a hn hk
  rw [dC, dA]
  -- 只剩两个对角项
  have hcc : 0 ≤ ipField c c := ipField_self_nonneg c
  have hAA : 0 ≤ ipField AS AS := ipField_self_nonneg AS
  -- 两个标量系数都 ≤ 0
  have hcoefC : a * ((k : ℝ) - 1) / (k : ℝ) - 1 ≤ 0 := by
    have hnum : a * ((k : ℝ) - 1) ≤ (k : ℝ) := by
      have h := mul_le_mul_of_nonneg_right ha (le_of_lt hk1R)
      have he : ((k : ℝ) / ((k : ℝ) - 1)) * ((k : ℝ) - 1) = (k : ℝ) := by
        field_simp
      linarith [h, he.le, he.ge]
    have hdiv : a * ((k : ℝ) - 1) / (k : ℝ) ≤ 1 := by
      rw [div_le_one hkR]
      exact hnum
    linarith
  have hcoefA : (k : ℝ) / ((k : ℝ) + 2) - 1 ≤ 0 := by
    have h2 : (0 : ℝ) < (k : ℝ) + 2 := by linarith
    have : (k : ℝ) / ((k : ℝ) + 2) ≤ 1 := by
      rw [div_le_one h2]
      linarith
    linarith
  have h1 : (a * ((k : ℝ) - 1) / (k : ℝ) - 1) * ipField c c ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoefC hcc
  have h2 : ((k : ℝ) / ((k : ℝ) + 2) - 1) * ipField AS AS ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoefA hAA
  linarith [h1, h2]

end SDPFormal
