/-
Lemma 4.3 的最后一个断言：当 `a > 1` 时 `eeᵀ` 是 **唯一** 的 SDP 最优解。

证明结构：
1. `A := diag(a) − Q_a`，`A ⪰ 0`，故 `⟨A, X⟩ = a n − ⟨Q_a, X⟩ = 0`；
2. 点态拆分 `A = A₂ + (a−1)Π`，其中 `A₂ = dualCert y 1 = Π − (k/n)S ⪰ 0`，`Π = I − eeᵀ/n`；
3. 于是 `0 = ⟨A₂,X⟩ + (a−1)⟨Π,X⟩`，两项均非负、`a−1 > 0`，故 `⟨Π,X⟩ = 0`；
4. `⟨Π,X⟩ = n − (1/n)∑ᵢⱼXᵢⱼ`，故 `∑ᵢⱼXᵢⱼ = n²`；
5. 又椭圆体可行 `X` 满足 `Xᵢⱼ ≤ 1`，`n²` 个不超过 `1` 的实数之和为 `n²` 迫使每个都等于 `1`。
-/
import SDPFormal.Foundation.Basic
import SDPFormal.Frames.FourThree
import SDPFormal.Frames.FourThreeValue
import SDPFormal.Frames.FourThreeSDP

/-!
Module `SDPFormal.Frames.FourThreeUnique`: Uniqueness of the SDP optimizer when a > 1.

See `SDPFormal/Frames/README.md` for the group layout.
-/

open Finset
open scoped MatrixOrder
namespace SDPFormal
variable {n k : ℕ}

/-! ### 中心化投影矩阵 `Π` -/

/-- `Π = I − (1/n)eeᵀ`。 -/
noncomputable def centering (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if i = j then (1 : ℝ) else 0) - (n : ℝ)⁻¹

theorem centering_posSemidef (n : ℕ) (hn : 0 < n) : (centering n).PosSemidef := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rw [Matrix.IsHermitian]
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, centering]
    by_cases h : i = j
    · subst h; simp
    · have h' : ¬ (j = i) := fun hh => h hh.symm
      simp [h, h']
  · intro x
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hval : dotProduct (star x) (Matrix.mulVec (centering n) x)
        = (∑ i, (x i) ^ 2) - (n : ℝ)⁻¹ * (∑ i, x i) ^ 2 := by
      have hpt : ∀ i : Fin n, x i * (∑ j, centering n i j * x j)
          = (x i * x i - (n : ℝ)⁻¹ * (x i * ∑ j, x j)) := by
        intro i
        rw [show (∑ j, centering n i j * x j)
              = ∑ j, ((if i = j then (1 : ℝ) else 0) * x j - (n : ℝ)⁻¹ * x j) from
            Finset.sum_congr rfl fun j _ => by simp only [centering]; ring]
        rw [Finset.sum_sub_distrib, sum_ite_mul, ← Finset.mul_sum]
        ring
      simp only [dotProduct, Matrix.mulVec, star_trivial, hpt, Finset.sum_sub_distrib]
      rw [show (∑ i, x i * x i) = ∑ i, (x i) ^ 2 from Finset.sum_congr rfl fun i _ => by ring]
      rw [show (∑ i, (n : ℝ)⁻¹ * (x i * ∑ j, x j)) = (n : ℝ)⁻¹ * (∑ i, x i) ^ 2 from by
        rw [← Finset.mul_sum]
        congr 1
        rw [sq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring]
    have hCS : (∑ i, x i) ^ 2 ≤ (n : ℝ) * ∑ i, (x i) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n)))
        (f := x) (g := fun _ => (1 : ℝ))
      simpa [mul_comm] using h
    have hle : (n : ℝ)⁻¹ * (∑ i, x i) ^ 2 ≤ ∑ i, (x i) ^ 2 := by
      have h1 : (n : ℝ)⁻¹ * (∑ i, x i) ^ 2
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ∑ i, (x i) ^ 2) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
      have h2 : (n : ℝ)⁻¹ * ((n : ℝ) * ∑ i, (x i) ^ 2) = ∑ i, (x i) ^ 2 := by
        field_simp
      linarith
    rw [hval]; linarith

/-- `⟨Π, X⟩ = n − (1/n)∑ᵢⱼXᵢⱼ`（对角为 1）。 -/
theorem centering_inner (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (hd : ∀ i, X i i = 1) :
    ∑ i, ∑ j, centering n i j * X i j = (n : ℝ) - (n : ℝ)⁻¹ * ∑ i, ∑ j, X i j := by
  classical
  have hpt : ∀ i j : Fin n, centering n i j * X i j
      = (if i = j then (1 : ℝ) else 0) * X i j - (n : ℝ)⁻¹ * X i j := by
    intro i j; simp only [centering]; ring
  simp only [hpt, Finset.sum_sub_distrib]
  congr 1
  · have hin : ∀ i : Fin n, ∑ j, (if i = j then (1 : ℝ) else 0) * X i j = 1 := by
      intro i
      rw [show (∑ j, (if i = j then (1 : ℝ) else 0) * X i j) = X i i from by
        rw [Finset.sum_eq_single i]
        · rw [if_pos rfl]; simp
        · intro b _ hb; rw [if_neg (fun h : i = b => hb h.symm)]; ring
        · intro hi; exact absurd (Finset.mem_univ i) hi]
      exact hd i
    simp only [hin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]

/-! ### 拆分 `A = A₂ + (a−1)Π` -/

theorem dualCert_split (y : Fin n → Fin k → ℝ) (a : ℝ) (hn : 0 < n) (i j : Fin n) :
    dualCert y a i j = dualCert y 1 i j + (a - 1) * centering n i j := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_cases h : i = j
  · simp only [dualCert, centering, Qa, if_pos h]
    field_simp
    ring
  · simp only [dualCert, centering, Qa, if_neg h]
    field_simp
    ring

/-- `⟨A, X⟩ = a n − ⟨Q_a, X⟩`（对角为 1）。 -/
theorem dualCert_inner_eq (y : Fin n → Fin k → ℝ) (a : ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    (hd : ∀ i, X i i = 1) :
    ∑ i, ∑ j, dualCert y a i j * X i j = a * (n : ℝ) - frobSq (Qa y a) X := by
  classical
  have hpt : ∀ i j : Fin n, dualCert y a i j * X i j
      = (if i = j then a else 0) * X i j - Qa y a i j * X i j := by
    intro i j; simp only [dualCert]; ring
  simp only [hpt, Finset.sum_sub_distrib, frobSq]
  have hdiag : ∑ i, ∑ j : Fin n, (if i = j then a else 0) * X i j = a * (n : ℝ) := by
    have hin : ∀ i : Fin n, ∑ j : Fin n, (if i = j then a else 0) * X i j = a := by
      intro i
      rw [show (∑ j, (if i = j then a else 0) * X i j) = a * X i i from by
        rw [Finset.sum_eq_single i]
        · rw [if_pos rfl]
        · intro b _ hb; rw [if_neg (fun h : i = b => hb h.symm)]; ring
        · intro hi; exact absurd (Finset.mem_univ i) hi]
      rw [hd i, mul_one]
    simp only [hin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hdiag]

/-! ### 椭圆体元素的逐项界 -/

/-- 椭圆体可行 `X` 的元素满足 `Xᵢⱼ ≤ 1`（2×2 主子式行列式非负）。 -/
theorem elliptope_entry_le_one {X : Matrix (Fin n) (Fin n) ℝ} (hX : Elliptope X)
    (i j : Fin n) : X i j ≤ 1 := by
  classical
  have hsym : X j i = X i j := by
    have h := congrFun (congrFun hX.1.1 i) j
    simpa [Matrix.conjTranspose_apply, star_trivial] using h
  have hM : (X.submatrix ![i, j] ![i, j]).PosSemidef := hX.1.submatrix _
  have hdet := hM.det_nonneg
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.head_fin_const] at hdet
  rw [hX.2 i, hX.2 j, hsym] at hdet
  nlinarith

/-- 若所有元素 `≤ 1` 且总和为 `n²`，则每个元素都等于 `1`。 -/
theorem all_eq_one_of_sum {f : Fin n → Fin n → ℝ} (h : ∀ i j, f i j ≤ 1)
    (hs : ∑ i, ∑ j, f i j = (n : ℝ) * (n : ℝ)) : ∀ i j, f i j = 1 := by
  have hg : ∀ i j : Fin n, 0 ≤ 1 - f i j := fun i j => by linarith [h i j]
  have hzero : ∑ i, ∑ j, (1 - f i j) = 0 := by
    have e1 : ∀ i : Fin n, ∑ j, (1 - f i j) = (n : ℝ) - ∑ j, f i j := by
      intro i; rw [Finset.sum_sub_distrib]; simp
    simp only [e1]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hs]; ring
  intro i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => ∑ j, (1 - f i j)) (fun i _ => Finset.sum_nonneg fun j _ => hg i j)).mp hzero
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset (Fin n)))
      (f := fun j => 1 - f i j) (fun j _ => hg i j)).mp (h1 i (Finset.mem_univ i))
  have h3 := h2 j (Finset.mem_univ j)
  linarith

/-! ### 唯一性 -/

/-- **`eeᵀ` 是唯一的 SDP 最优解**（`a > 1`）。

即若 `X` 椭圆体可行且 `⟨Q_a, X⟩ = a n`，则 `X = eeᵀ`。 -/
theorem sdp_unique (y : Fin n → Fin k → ℝ) (hfr : Frame y) (a : ℝ) (ha : 1 < a)
    (hk : 0 < k) (hn : 0 < n) (X : Matrix (Fin n) (Fin n) ℝ) (hX : Elliptope X)
    (hval : frobSq (Qa y a) X = a * (n : ℝ)) : X = allOnes n := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  -- ⟨A, X⟩ = 0
  have hA0 : ∑ i, ∑ j, dualCert y a i j * X i j = 0 := by
    rw [dualCert_inner_eq y a X hX.2, hval]; ring
  -- A₂ ⪰ 0 ⟹ ⟨A₂, X⟩ ≥ 0
  have hA2nn : 0 ≤ ∑ i, ∑ j, dualCert y 1 i j * X i j :=
    posSemidef_frob_nonneg (dualCert_psd y hfr 1 le_rfl hk hn) hX.1
  -- Π ⪰ 0 ⟹ ⟨Π, X⟩ ≥ 0
  have hPnn : 0 ≤ ∑ i, ∑ j, centering n i j * X i j :=
    posSemidef_frob_nonneg (centering_posSemidef n hn) hX.1
  -- 拆分
  have hsplit : ∑ i, ∑ j, dualCert y a i j * X i j
      = ∑ i, ∑ j, dualCert y 1 i j * X i j
        + (a - 1) * ∑ i, ∑ j, centering n i j * X i j := by
    rw [show (∑ i, ∑ j, dualCert y a i j * X i j)
          = ∑ i, ∑ j, (dualCert y 1 i j * X i j + (a - 1) * (centering n i j * X i j)) from
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [dualCert_split y a hn i j]; ring]
    simp only [Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  -- ⟨Π, X⟩ = 0
  have hP0 : ∑ i, ∑ j, centering n i j * X i j = 0 := by
    nlinarith [hA0, hA2nn, hsplit, hPnn, ha]
  -- ∑∑X = n²
  have hsum : ∑ i, ∑ j, X i j = (n : ℝ) * (n : ℝ) := by
    have hci := centering_inner n X hX.2
    rw [hci] at hP0
    field_simp at hP0
    linarith
  -- 逐项 = 1
  have hall := all_eq_one_of_sum (fun i j => elliptope_entry_le_one hX i j) hsum
  ext i j
  simpa [allOnes] using hall i j

end SDPFormal
