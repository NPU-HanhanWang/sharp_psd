/-
**Lemma 4.3 的秩断言**：`Q_a` 的秩为 `k+1`。

论文：`Q_a = (a/n)eeᵀ + (k/n)S`（`S = YYᵀ`）是 PSD 且秩 `k+1`。
PSD 部分见 `SDPFormal/Frames/QaPsd.lean`；本文件证明秩部分。

证明路线：`Q_a = M Mᵀ`，其中 `M : Matrix (Fin n) (Option (Fin k)) ℝ` 的
`none` 列是 `√(a/n) • e`，`some q` 列是 `√(k/n) • y_q`。于是
`rank(Q_a) = rank(M) = rank(MᵀM)`，而 `MᵀM = diagM(a, 1, …, 1)` 的秩为 `k+1`。
-/
import SDPFormal.Foundation.Basic
import SDPFormal.Frames.FourThree
import SDPFormal.Frames.QaPsd

/-!
Module `SDPFormal.Frames.QaRank`: Rank of Q_a equals k + 1.

See `SDPFormal/Frames/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

/-- `Q_a` 的显式因子矩阵 `M`（列指标用 `Option (Fin k)`，共 `k+1` 列）：
第 `none` 列是 `√(a/n) • e`，第 `some q` 列是 `√(k/n) • y_q`。 -/
noncomputable def QaFac (y : Fin n → Fin k → ℝ) (a : ℝ) :
    Matrix (Fin n) (Option (Fin k)) ℝ :=
  fun i t => match t with
    | none => Real.sqrt (a / (n : ℝ))
    | some q => Real.sqrt ((k : ℝ) / (n : ℝ)) * y i q

/-- 对角向量 `(a, 1, …, 1)`。 -/
noncomputable def QaDiag (a : ℝ) : Option (Fin k) → ℝ :=
  fun t => match t with
    | none => a
    | some _ => 1

/-- **`Q_a = M Mᵀ`**（逐元素验证）。 -/
theorem Qa_eq_fac_mul_transpose (y : Fin n → Fin k → ℝ) (a : ℝ)
    (ha : 0 < a) (hn : 0 < n) :
    Qa y a = QaFac y a * (QaFac y a).transpose := by
  classical
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hna : (0 : ℝ) ≤ a / (n : ℝ) := div_nonneg ha.le hn'.le
  have hnk : (0 : ℝ) ≤ (k : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg k) hn'.le
  have hsa : Real.sqrt (a / (n : ℝ)) * Real.sqrt (a / (n : ℝ)) = a / (n : ℝ) :=
    Real.mul_self_sqrt hna
  have hsk : Real.sqrt ((k : ℝ) / (n : ℝ)) * Real.sqrt ((k : ℝ) / (n : ℝ))
      = (k : ℝ) / (n : ℝ) := Real.mul_self_sqrt hnk
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, QaFac, Fintype.sum_option, Qa, gram]
  have hinner : ∀ x : Fin k,
      (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i x) * (Real.sqrt ((k : ℝ) / (n : ℝ)) * y j x)
        = ((k : ℝ) / (n : ℝ)) * (y i x * y j x) := by
    intro x
    calc (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i x) * (Real.sqrt ((k : ℝ) / (n : ℝ)) * y j x)
        = (Real.sqrt ((k : ℝ) / (n : ℝ)) * Real.sqrt ((k : ℝ) / (n : ℝ)))
            * (y i x * y j x) := by ring
      _ = ((k : ℝ) / (n : ℝ)) * (y i x * y j x) := by rw [hsk]
  rw [Finset.sum_congr rfl (fun x _ => hinner x), ← Finset.mul_sum, hsa]

/-- **`Mᵀ M = diag(a, 1, …, 1)`**。 -/
theorem fac_transpose_mul_fac (y : Fin n → Fin k → ℝ) (hfr : Frame y) (a : ℝ)
    (ha : 0 < a) (hn : 0 < n) (hk : 0 < k) :
    (QaFac y a).transpose * QaFac y a = Matrix.diagonal (QaDiag (k := k) a) := by
  classical
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
  have hk0 : (k : ℝ) ≠ 0 := by
    have h : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    exact h.ne'
  have hna : (0 : ℝ) ≤ a / (n : ℝ) := div_nonneg ha.le hn'.le
  have hnk : (0 : ℝ) ≤ (k : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg k) hn'.le
  have hsa : Real.sqrt (a / (n : ℝ)) * Real.sqrt (a / (n : ℝ)) = a / (n : ℝ) :=
    Real.mul_self_sqrt hna
  have hsk : Real.sqrt ((k : ℝ) / (n : ℝ)) * Real.sqrt ((k : ℝ) / (n : ℝ))
      = (k : ℝ) / (n : ℝ) := Real.mul_self_sqrt hnk
  ext t t'
  rw [Matrix.mul_apply]
  cases t with
  | none =>
    cases t' with
    | none =>
      rw [Matrix.diagonal_apply_eq]
      simp only [Matrix.transpose_apply, QaFac, QaDiag]
      rw [show (∑ i : Fin n, Real.sqrt (a / (n : ℝ)) * Real.sqrt (a / (n : ℝ)))
            = ∑ _i : Fin n, (a / (n : ℝ)) from Finset.sum_congr rfl fun i _ => hsa]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ a hn0
    | some q =>
      rw [Matrix.diagonal_apply_ne (QaDiag (k := k) a) (by simp)]
      simp only [Matrix.transpose_apply, QaFac]
      rw [show (∑ i : Fin n, Real.sqrt (a / (n : ℝ))
              * (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i q))
            = (Real.sqrt (a / (n : ℝ)) * Real.sqrt ((k : ℝ) / (n : ℝ)))
              * (∑ i : Fin n, y i q) from by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring,
        hfr.meanzero q, mul_zero]
  | some p =>
    cases t' with
    | none =>
      rw [Matrix.diagonal_apply_ne (QaDiag (k := k) a) (by simp)]
      simp only [Matrix.transpose_apply, QaFac]
      rw [show (∑ i : Fin n, (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i p)
              * Real.sqrt (a / (n : ℝ)))
            = (Real.sqrt (a / (n : ℝ)) * Real.sqrt ((k : ℝ) / (n : ℝ)))
              * (∑ i : Fin n, y i p) from by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring,
        hfr.meanzero p, mul_zero]
    | some q =>
      by_cases hpq : p = q
      · subst hpq
        rw [Matrix.diagonal_apply_eq]
        simp only [Matrix.transpose_apply, QaFac, QaDiag]
        have hpt : ∀ i : Fin n,
            (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i p) * (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i p)
              = ((k : ℝ) / (n : ℝ)) * (y i p * y i p) := by
          intro i
          calc (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i p) * (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i p)
              = (Real.sqrt ((k : ℝ) / (n : ℝ)) * Real.sqrt ((k : ℝ) / (n : ℝ)))
                  * (y i p * y i p) := by ring
            _ = ((k : ℝ) / (n : ℝ)) * (y i p * y i p) := by rw [hsk]
        rw [Finset.sum_congr rfl (fun i _ => hpt i), ← Finset.mul_sum, hfr.tight p p]
        simp only [↓reduceIte]
        field_simp
      · rw [Matrix.diagonal_apply_ne (QaDiag (k := k) a) (by simp [hpq])]
        simp only [Matrix.transpose_apply, QaFac]
        have hpt : ∀ i : Fin n,
            (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i p) * (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i q)
              = ((k : ℝ) / (n : ℝ)) * (y i p * y i q) := by
          intro i
          calc (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i p) * (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i q)
              = (Real.sqrt ((k : ℝ) / (n : ℝ)) * Real.sqrt ((k : ℝ) / (n : ℝ)))
                  * (y i p * y i q) := by ring
            _ = ((k : ℝ) / (n : ℝ)) * (y i p * y i q) := by rw [hsk]
        rw [Finset.sum_congr rfl (fun i _ => hpt i), ← Finset.mul_sum, hfr.tight p q]
        simp [hpq]

/-- **`rank Q_a = k + 1`**（论文 Lemma 4.3 最后一条断言）。 -/
theorem Qa_rank (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (a : ℝ) (ha : 0 < a) (hn : 0 < n) (hk : 0 < k) :
    (Qa y a).rank = k + 1 := by
  classical
  have hQ := Qa_eq_fac_mul_transpose y a ha hn
  have h1 : (Qa y a).rank = (QaFac y a).rank := by
    rw [hQ, Matrix.rank_self_mul_transpose]
  have h2 : (QaFac y a).rank = ((QaFac y a).transpose * QaFac y a).rank :=
    (Matrix.rank_transpose_mul_self (QaFac y a)).symm
  have h3 : ((QaFac y a).transpose * QaFac y a).rank = k + 1 := by
    rw [fac_transpose_mul_fac y hfr a ha hn hk, Matrix.rank_diagonal]
    have hw : ∀ t : Option (Fin k), QaDiag (k := k) a t ≠ 0 := by
      intro t
      cases t with
      | none => exact ha.ne'
      | some q => exact one_ne_zero
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hw)]
    simp
  rw [h1, h2, h3]

end SDPFormal
