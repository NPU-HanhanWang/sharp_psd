/-
Lemma 4.3 的 SDP 部分：椭圆体上的上界 `⟨Q_a, X⟩ ≤ a n`，以及 `SDP(Q_a) = OPT(Q_a) = a n`。

关键构件：
* `quad_gram`：`∑ᵢⱼ xᵢ Sᵢⱼ xⱼ = ∑_p (∑ᵢ xᵢ yᵢp)²`（Gram 矩阵的二次形式）
* `gram_posSemidef`：`S ⪰ 0`
* `bessel_bound`：`∑_p (∑ᵢ yᵢp wᵢ)² ≤ (n/k) ‖w‖²`（紧框架的特征值上界 `n/k`）
* `posSemidef_frob_nonneg`：两个 PSD 矩阵的 Frobenius 内积非负
* `dualCert_psd`：`diag(a) − Q_a ⪰ 0`（`a ≥ 1`）
-/
import SDPFormal.Foundation.Basic
import SDPFormal.Curvature.CenteredProjector
import SDPFormal.Foundation.SphereProjector
import SDPFormal.Curvature.SchurBound
import SDPFormal.Frames.FourThree
import SDPFormal.Frames.FourThreeValue

/-!
Module `SDPFormal.Frames.FourThreeSDP`: SDP upper bound and optimal value of Lemma 4.3.

See `SDPFormal/Frames/README.md` for the group layout.
-/

open Finset
open scoped MatrixOrder
namespace SDPFormal
variable {n k : ℕ}

/-! ### Gram 矩阵的二次形式 -/

/-- **`∑ᵢⱼ xᵢ Sᵢⱼ xⱼ = ∑_p (∑ᵢ xᵢ yᵢp)²`**。 -/
theorem quad_gram (y : Fin n → Fin k → ℝ) (x : Fin n → ℝ) :
    ∑ i, ∑ j, x i * gram y i j * x j = ∑ p, (∑ i, x i * y i p) ^ 2 := by
  classical
  have hsq : ∀ p : Fin k,
      (∑ i, x i * y i p) ^ 2 = ∑ i, ∑ j, (x i * y i p) * (x j * y j p) := by
    intro p; rw [sq, Finset.sum_mul_sum]
  simp only [hsq]
  rw [sum_swap3' (α := Fin k) (β := Fin n) (γ := Fin n)
    (F := fun p i j => (x i * y i p) * (x j * y j p))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hpt : ∑ p : Fin k, (x i * y i p) * (x j * y j p) = x i * x j * gram y i j := by
    rw [gram, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hpt]; ring

/-- **`S = YYᵀ ⪰ 0`**（对单位行的 `Y`）。 -/
theorem gram_posSemidef (y : Fin n → Fin k → ℝ) (hy : UnitRows y) :
    (gram y).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rw [Matrix.IsHermitian]
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, gram]
    exact Finset.sum_congr rfl fun p _ => by ring
  · intro x
    have h1 : dotProduct (star x) (Matrix.mulVec (gram y) x)
        = ∑ i, ∑ j, x i * gram y i j * x j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, quad_gram]
    exact Finset.sum_nonneg fun p _ => sq_nonneg _

/-! ### Bessel 上界 -/

/-- **紧框架的特征值上界**：`∑_p (∑ᵢ yᵢp wᵢ)² ≤ (n/k) ∑ᵢ wᵢ²`。

证明：令 `c_p = ∑ᵢ yᵢp wᵢ`。则
* `∑_p c_p² = ∑ᵢ wᵢ (∑_p c_p yᵢp)`；
* `∑ᵢ (∑_p c_p yᵢp)² = (n/k) ∑_p c_p²`（用紧框架条件 `∑ᵢ yᵢp yᵢq = (n/k)δ_pq`）；
* Cauchy–Schwarz 给出 `(∑ᵢ wᵢ (∑_p c_p yᵢp))² ≤ (∑ᵢ wᵢ²)(∑ᵢ (∑_p c_p yᵢp)²)`。
于是 `S² ≤ W·(n/k)·S` 且 `S ≥ 0`，故 `S ≤ (n/k)W`。 -/
theorem bessel_bound (y : Fin n → Fin k → ℝ) (hfr : Frame y) (hk : 0 < k)
    (w : Fin n → ℝ) :
    ∑ p, (∑ i, y i p * w i) ^ 2 ≤ (n : ℝ) / (k : ℝ) * ∑ i, (w i) ^ 2 := by
  classical
  set c : Fin k → ℝ := fun p => ∑ i, y i p * w i with hc
  -- (B) ∑_p c_p² = ∑ᵢ wᵢ (∑_p c_p yᵢp)
  have hL : ∀ i : Fin n, w i * (∑ p, c p * y i p)
      = ∑ p, ∑ i', (y i' p * w i') * (y i p * w i) := by
    intro i
    simp only [hc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    ring
  have hR : ∀ p : Fin k, c p ^ 2 = ∑ i, ∑ i', (y i' p * w i') * (y i p * w i) := by
    intro p
    simp only [hc]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    ring
  have hB : ∑ p, c p ^ 2 = ∑ i, w i * (∑ p, c p * y i p) := by
    calc ∑ p, c p ^ 2 = ∑ p, ∑ i, ∑ i', (y i' p * w i') * (y i p * w i) :=
          Finset.sum_congr rfl fun p _ => hR p
      _ = ∑ i, ∑ p, ∑ i', (y i' p * w i') * (y i p * w i) := Finset.sum_comm
      _ = ∑ i, w i * (∑ p, c p * y i p) :=
          Finset.sum_congr rfl fun i _ => (hL i).symm
  -- (A) ∑ᵢ (∑_p c_p yᵢp)² = (n/k) ∑_p c_p²
  have h2 : ∀ i : Fin n,
      (∑ p, c p * y i p) ^ 2 = ∑ p, ∑ q, (c p * y i p) * (c q * y i q) := by
    intro i
    rw [sq, Finset.sum_mul_sum]
  have hinner : ∀ p q : Fin k,
      ∑ i, (c p * y i p) * (c q * y i q)
        = c p * c q * (if p = q then (n : ℝ) / (k : ℝ) else 0) := by
    intro p q
    rw [show (∑ i, (c p * y i p) * (c q * y i q))
          = ∑ i, c p * c q * (y i p * y i q) from
        Finset.sum_congr rfl fun i _ => by ring]
    rw [← Finset.mul_sum, hfr.tight p q]
  have hd : ∀ p : Fin k,
      ∑ q : Fin k, c p * c q * (if p = q then (n : ℝ) / (k : ℝ) else 0)
        = c p * (c p * ((n : ℝ) / (k : ℝ))) := by
    intro p
    rw [Finset.sum_eq_single p]
    · rw [if_pos rfl]; ring
    · intro b _ hb
      rw [if_neg (fun h : p = b => hb h.symm)]
      ring
    · intro hp; exact absurd (Finset.mem_univ p) hp
  have hA : ∑ i, (∑ p, c p * y i p) ^ 2 = (n : ℝ) / (k : ℝ) * ∑ p, c p ^ 2 := by
    calc ∑ i, (∑ p, c p * y i p) ^ 2
        = ∑ i, ∑ p, ∑ q, (c p * y i p) * (c q * y i q) :=
          Finset.sum_congr rfl fun i _ => h2 i
      _ = ∑ p, ∑ q, ∑ i, (c p * y i p) * (c q * y i q) :=
          sum_swap3' (α := Fin n) (β := Fin k) (γ := Fin k)
            (F := fun i p q => (c p * y i p) * (c q * y i q))
      _ = ∑ p, ∑ q, c p * c q * (if p = q then (n : ℝ) / (k : ℝ) else 0) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hinner p q
      _ = (n : ℝ) / (k : ℝ) * ∑ p, c p ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hd p]; ring
  -- Cauchy–Schwarz
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n)))
    (f := w) (g := fun i => ∑ p, c p * y i p)
  rw [← hB, hA] at hCS
  -- hCS : (∑ p c p²)² ≤ (∑ᵢ wᵢ²) * ((n/k) * ∑ p c_p²)
  have hSnn : 0 ≤ ∑ p, c p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hWnn : 0 ≤ ∑ i, (w i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hgoal : ∑ p, c p ^ 2 ≤ (n : ℝ) / (k : ℝ) * ∑ i, (w i) ^ 2 := by
    have h1 : ∑ p, c p ^ 2 ≤ (∑ i, (w i) ^ 2) * ((n : ℝ) / (k : ℝ)) := by
      by_cases hz : ∑ p, c p ^ 2 = 0
      · rw [hz]
        have : 0 ≤ (∑ i, (w i) ^ 2) * ((n : ℝ) / (k : ℝ)) := by
          apply mul_nonneg hWnn; positivity
        linarith
      · have hpos : 0 < ∑ p, c p ^ 2 := lt_of_le_of_ne hSnn (Ne.symm hz)
        nlinarith [hCS, hpos]
    calc ∑ p, c p ^ 2 ≤ (∑ i, (w i) ^ 2) * ((n : ℝ) / (k : ℝ)) := h1
      _ = (n : ℝ) / (k : ℝ) * ∑ i, (w i) ^ 2 := by ring
  exact hgoal


/-! ### PSD 矩阵的 Frobenius 内积非负 -/

/-- 两个 PSD 矩阵的 Frobenius 内积非负：`0 ≤ ∑ᵢⱼ Aᵢⱼ Xᵢⱼ`。
证明：`A = BᵀB`（`CStarAlgebra.nonneg_iff_eq_star_mul_self`），于是
`∑ᵢⱼ AᵢⱼXᵢⱼ = ∑ₗ (bₗ)ᵀ X (bₗ) ≥ 0`，其中 `bₗ` 是 `B` 的第 `l` 列。 -/
theorem posSemidef_frob_nonneg {A X : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ ∑ i, ∑ j, A i j * X i j := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hXq : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, v i * (∑ j, X i j * v j) := by
    intro v
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 v
    simpa [dotProduct, Matrix.mulVec, star_trivial] using h
  have hAij : ∀ i j : Fin n, A i j = ∑ l, B l i * B l j := by
    intro i j
    rw [hB]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
  simp only [hAij]
  have key : ∀ l : Fin n, 0 ≤ ∑ i, ∑ j, B l i * B l j * X i j := by
    intro l
    have hsplit : ∑ i, ∑ j, B l i * B l j * X i j
        = ∑ i, B l i * (∑ j, X i j * B l j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsplit]
    exact hXq (fun i => B l i)
  have hswap : ∑ i, ∑ j, (∑ l, B l i * B l j) * X i j
      = ∑ l, ∑ i, ∑ j, B l i * B l j * X i j := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
  rw [hswap]
  exact Finset.sum_nonneg fun l _ => key l

/-! ### 对偶证书 `diag(a) − Q_a ⪰ 0` -/

/-- `diag(a) − Q_a`。 -/
noncomputable def dualCert (y : Fin n → Fin k → ℝ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if i = j then a else 0) - Qa y a i j

theorem dualCert_isHermitian (y : Fin n → Fin k → ℝ) (a : ℝ) :
    (dualCert y a).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, dualCert, Qa]
  have hsum : gram y j i = gram y i j := by
    simp only [gram]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hsum]
  by_cases h : i = j
  · subst h; simp
  · have h' : ¬ (j = i) := fun hh => h hh.symm
    simp [h, h']

/-- **对偶证书半正定**：若 `a ≥ 1`，则 `diag(a) − Q_a ⪰ 0`。

二次形式：`xᵀ(diag(a) − Q_a)x = a‖w‖² − (k/n)∑_p(y_p·w)² ≥ (a−1)‖w‖²`，
其中 `w = x − (∑x/n)e`；最后一步用 Bessel 上界 `∑_p(y_p·w)² ≤ (n/k)‖w‖²`。 -/
theorem dualCert_psd (y : Fin n → Fin k → ℝ) (hfr : Frame y) (a : ℝ) (ha : 1 ≤ a)
    (hk : 0 < k) (hn : 0 < n) :
    (dualCert y a).PosSemidef := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨dualCert_isHermitian y a, ?_⟩
  intro v
  set S1 : ℝ := ∑ i, v i with hS1
  set w : Fin n → ℝ := fun i => v i - S1 / (n : ℝ) with hw
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  -- (1) 展开二次形式
  have hexp : dotProduct (star v) (Matrix.mulVec (dualCert y a) v)
      = a * (∑ i, (v i) ^ 2) - (a / (n : ℝ)) * S1 ^ 2
          - (k : ℝ) / (n : ℝ) * (∑ i, ∑ j, v i * gram y i j * v j) := by
    have hstep : dotProduct (star v) (Matrix.mulVec (dualCert y a) v)
        = ∑ i, ∑ j, v i * dualCert y a i j * v j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hstep]
    have hpt : ∀ i j : Fin n, v i * dualCert y a i j * v j
        = v i * v j * (if i = j then a else 0)
          - (a / (n : ℝ)) * (v i * v j)
          - (k : ℝ) / (n : ℝ) * (v i * gram y i j * v j) := by
      intro i j; simp only [dualCert, Qa]; ring
    simp only [hpt, Finset.sum_sub_distrib]
    have h1 : ∑ i, ∑ j, v i * v j * (if i = j then a else 0) = a * ∑ i, (v i) ^ 2 := by
      have hin : ∀ i : Fin n, ∑ j, v i * v j * (if i = j then a else 0) = v i * (v i * a) := by
        intro i
        rw [Finset.sum_eq_single i]
        · rw [if_pos rfl]; ring
        · intro b _ hb; rw [if_neg (fun h : i = b => hb h.symm)]; ring
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp only [hin]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i, ∑ j, (a / (n : ℝ)) * (v i * v j) = (a / (n : ℝ)) * S1 ^ 2 := by
      have hin : ∀ i : Fin n, ∑ j, (a / (n : ℝ)) * (v i * v j) = (a / (n : ℝ)) * (v i * S1) := by
        intro i
        rw [← Finset.mul_sum]
        congr 1
        rw [← Finset.mul_sum, ← hS1]
      simp only [hin]
      rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_mul, hS1]; ring
    have h3 : ∑ i, ∑ j, (k : ℝ) / (n : ℝ) * (v i * gram y i j * v j)
        = (k : ℝ) / (n : ℝ) * ∑ i, ∑ j, v i * gram y i j * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [h1, h2, h3]
  -- (2) `a∑v² − (a/n)S1² = a∑w²`
  have hw_sq : ∑ i, (w i) ^ 2 = (∑ i, (v i) ^ 2) - S1 ^ 2 / (n : ℝ) := by
    have hpt : ∀ i : Fin n, (w i) ^ 2
        = (v i) ^ 2 - 2 * (S1 / (n : ℝ)) * v i + (S1 / (n : ℝ)) ^ 2 := by
      intro i; simp only [hw]; ring
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, hS1]
    rw [show (∑ i : Fin n, (S1 / (n : ℝ)) ^ 2) = (n : ℝ) * (S1 / (n : ℝ)) ^ 2 from by
      simp [Finset.sum_const, nsmul_eq_mul]]
    field_simp
    rw [hS1]; ring
  -- (3) `∑ᵢⱼ vᵢ Sᵢⱼ vⱼ = ∑_p (y_p·w)²`
  have hgram2 : (∑ i, ∑ j, v i * gram y i j * v j) = ∑ p, (∑ i, y i p * w i) ^ 2 := by
    rw [quad_gram]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [show (∑ i, v i * y i p) = ∑ i, y i p * v i from
      Finset.sum_congr rfl fun i _ => by ring]
    simp only [hw]
    have hpt : ∀ i : Fin n, y i p * (v i - S1 / (n : ℝ))
        = y i p * v i - y i p * (S1 / (n : ℝ)) := fun i => by ring
    simp only [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, hfr.meanzero p, zero_mul, sub_zero]
  -- 最终不等式
  rw [hexp, hgram2]
  have hbessel := bessel_bound y hfr hk w
  have hstep : a * (∑ i, (v i) ^ 2) - (a / (n : ℝ)) * S1 ^ 2 = a * ∑ i, (w i) ^ 2 := by
    rw [hw_sq]; field_simp
  rw [hstep]
  have hb : (k : ℝ) / (n : ℝ) * ∑ p, (∑ i, y i p * w i) ^ 2
      ≤ (k : ℝ) / (n : ℝ) * ((n : ℝ) / (k : ℝ) * ∑ i, (w i) ^ 2) :=
    mul_le_mul_of_nonneg_left hbessel (by positivity)
  have hc : (k : ℝ) / (n : ℝ) * ((n : ℝ) / (k : ℝ) * ∑ i, (w i) ^ 2)
      = ∑ i, (w i) ^ 2 := by
    field_simp
  have hw_nn : 0 ≤ ∑ i, (w i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith [hb, hc, hw_nn, ha]



/-! ### 全一矩阵 `eeᵀ` 与椭圆体 -/

/-- 全一矩阵 `eeᵀ`。 -/
noncomputable def allOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun _ _ => 1

theorem allOnes_posSemidef (n : ℕ) : (allOnes n).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rw [Matrix.IsHermitian]
    ext i j
    simp [allOnes]
  · intro x
    have h : dotProduct (star x) (Matrix.mulVec (allOnes n) x) = (∑ i, x i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, allOnes, one_mul]
      rw [sq, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
    rw [h]; exact sq_nonneg _

/-- `eeᵀ` 是椭圆体可行点。 -/
theorem allOnes_elliptope (n : ℕ) : Elliptope (allOnes n) :=
  ⟨allOnes_posSemidef n, fun _ => rfl⟩

/-- 单位行的 Gram 矩阵是椭圆体可行点。 -/
theorem gram_elliptope (y : Fin n → Fin k → ℝ) (hy : UnitRows y) : Elliptope (gram y) := by
  refine ⟨gram_posSemidef y hy, fun i => ?_⟩
  have hsq : gram y i i = ∑ p, (y i p) ^ 2 := by
    show (∑ p, y i p * y i p) = ∑ p, (y i p) ^ 2
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hsq, hy i]

/-- **`⟨Q_a, eeᵀ⟩ = a n`**。 -/
theorem frobSq_Qa_allOnes (y : Fin n → Fin k → ℝ) (hfr : Frame y) (a : ℝ) (hn : 0 < n) :
    frobSq (Qa y a) (allOnes n) = a * (n : ℝ) := by
  simp only [frobSq, allOnes, mul_one]
  have hsplit : ∀ i j : Fin n, Qa y a i j = a / (n : ℝ) + (k : ℝ) / (n : ℝ) * gram y i j :=
    fun i j => rfl
  simp only [hsplit, Finset.sum_add_distrib]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : ∑ i : Fin n, ∑ j : Fin n, a / (n : ℝ) = a * (n : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (k : ℝ) / (n : ℝ) * gram y i j = 0 := by
    have hin : ∀ i : Fin n, ∑ j : Fin n, (k : ℝ) / (n : ℝ) * gram y i j
        = (k : ℝ) / (n : ℝ) * ∑ j, gram y i j := fun i => by rw [Finset.mul_sum]
    simp only [hin]
    rw [← Finset.mul_sum, sum_gram_eq_zero y hfr, mul_zero]
  rw [h1, h2]
  ring

/-! ### `SDP(Q_a) = a n` 与 `OPT(Q_a) = a n` -/

/-- **SDP 上界**：对任意椭圆体可行 `X`，`⟨Q_a, X⟩ ≤ a n`。

证明：`⟨Q_a, X⟩ = ⟨diag(a), X⟩ − ⟨diag(a) − Q_a, X⟩ = a n − ⟨A, X⟩`，
而 `A ⪰ 0`、`X ⪰ 0` 故 `⟨A, X⟩ ≥ 0`。 -/
theorem sdp_le (y : Fin n → Fin k → ℝ) (hfr : Frame y) (a : ℝ) (ha : 1 ≤ a)
    (hk : 0 < k) (hn : 0 < n) (X : Matrix (Fin n) (Fin n) ℝ) (hX : Elliptope X) :
    frobSq (Qa y a) X ≤ a * (n : ℝ) := by
  classical
  have hA := dualCert_psd y hfr a ha hk hn
  have hnn := posSemidef_frob_nonneg hA hX.1
  have hid : ∑ i, ∑ j, dualCert y a i j * X i j = a * (n : ℝ) - frobSq (Qa y a) X := by
    simp only [frobSq]
    have hpt : ∀ i j : Fin n, dualCert y a i j * X i j
        = (if i = j then a else 0) * X i j - Qa y a i j * X i j := by
      intro i j; simp only [dualCert]; ring
    simp only [hpt, Finset.sum_sub_distrib]
    have hdiag : ∑ i, ∑ j : Fin n, (if i = j then a else 0) * X i j = a * (n : ℝ) := by
      have hin : ∀ i : Fin n, ∑ j : Fin n, (if i = j then a else 0) * X i j = a * X i i := by
        intro i
        rw [Finset.sum_eq_single i]
        · rw [if_pos rfl]
        · intro b _ hb; rw [if_neg (fun h : i = b => hb h.symm)]; ring
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp only [hin, ← Finset.mul_sum]
      have hd : ∑ i : Fin n, X i i = (n : ℝ) := by
        simp only [hX.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
      rw [hd]
    rw [hdiag]
  linarith

/-- **`SDP` 达到 `a n`**：`eeᵀ` 是可行点且取到值 `a n`。 -/
theorem sdp_attained (y : Fin n → Fin k → ℝ) (hfr : Frame y) (a : ℝ) (hn : 0 < n) :
    Elliptope (allOnes n) ∧ frobSq (Qa y a) (allOnes n) = a * (n : ℝ) :=
  ⟨allOnes_elliptope n, frobSq_Qa_allOnes y hfr a hn⟩

/-- **`OPT(Q_a) ≤ a n`**：任意单位行 `Y'` 处目标值不超过 `a n`。 -/
theorem opt_le (y : Fin n → Fin k → ℝ) (hfr : Frame y) (a : ℝ) (ha : 1 ≤ a)
    (hk : 0 < k) (hn : 0 < n) (y' : Fin n → Fin k → ℝ) (hy' : UnitRows y') :
    Fval (Qa y a) y' ≤ a * (n : ℝ) := by
  have h := sdp_le y hfr a ha hk hn (gram y') (gram_elliptope y' hy')
  simpa only [Fval, frobSq] using h

/-- **`OPT(Q_a) ≥ a n`**：取所有行等于同一个单位标准基向量，则 `YYᵀ = eeᵀ`。 -/
theorem opt_attained (y : Fin n → Fin k → ℝ) (hfr : Frame y) (a : ℝ) (hk : 0 < k)
    (hn : 0 < n) :
    ∃ y' : Fin n → Fin k → ℝ, UnitRows y' ∧ Fval (Qa y a) y' = a * (n : ℝ) := by
  classical
  obtain ⟨p0, hp0⟩ : ∃ p0 : Fin k, True := ⟨⟨0, hk⟩, trivial⟩
  refine ⟨fun _ p => if p = p0 then (1 : ℝ) else 0, ?_, ?_⟩
  · intro i
    rw [Finset.sum_eq_single p0]
    · simp
    · intro b _ hb; simp [hb]
    · intro hp; exact absurd (Finset.mem_univ p0) hp
  · have hy1 : ∀ i j : Fin n, gram (fun _ p => if p = p0 then (1 : ℝ) else 0) i j = 1 := by
      intro i j
      have hunf : gram (fun _ p => if p = p0 then (1 : ℝ) else 0) i j
          = ∑ p : Fin k, (if p = p0 then (1 : ℝ) else 0) * (if p = p0 then (1 : ℝ) else 0) :=
        rfl
      rw [hunf, Finset.sum_eq_single p0]
      · simp
      · intro b _ hb; simp [hb]
      · intro hp; exact absurd (Finset.mem_univ p0) hp
    have hEq : Fval (Qa y a) (fun _ p => if p = p0 then (1 : ℝ) else 0)
        = frobSq (Qa y a) (allOnes n) := by
      simp only [Fval, frobSq, allOnes, hy1, mul_one]
    rw [hEq]
    exact frobSq_Qa_allOnes y hfr a hn

end SDPFormal
