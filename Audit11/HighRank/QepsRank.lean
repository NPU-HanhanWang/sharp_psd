/-
Rank count for the perturbed cost: `rank (Q_ε) = k + 1 + m`, where `m` is the number of
orthonormal perturbation vectors `u_l`. Taking `m = c - 1` gives `rank Q_ε = k + c`
(Theorem 6.2 of the paper).

The technique is the one already used for `Qa_rank`: exhibit `Q_ε = M Mᵀ` with
`Mᵀ M` diagonal and read off the rank. The column index is
`Sum (Option (Fin k)) (Fin m)`, holding the `e`-column, the `k` columns of `Y`, and the `m`
perturbation columns; its cardinality is `(k+1) + m`.
-/
import Audit11.HighRank.Bessel

/-!
Module `Audit11.HighRank.QepsRank`: Rank count for Q_ε.

See `Audit11/HighRank/README.md` for the group layout.
-/

open Finset

noncomputable section

namespace SDPFormal.Audit11

variable {n k m : ℕ}

/-- Factor matrix of `Q_ε`: the columns are `√(a/n)·e`, `√(k/n)·y_q`, and `√ε·u_l`. -/
noncomputable def QepsFac (y : Fin n → Fin k → ℝ) (a ε : ℝ) (u : Fin m → Fin n → ℝ) :
    Matrix (Fin n) (Sum (Option (Fin k)) (Fin m)) ℝ :=
  fun i t => match t with
    | Sum.inl none => Real.sqrt (a / (n : ℝ))
    | Sum.inl (some q) => Real.sqrt ((k : ℝ) / (n : ℝ)) * y i q
    | Sum.inr l => Real.sqrt ε * u l i

/-- The diagonal of `Mᵀ M`: `(a, 1, …, 1, ε, …, ε)`. -/
noncomputable def QepsDiag (a ε : ℝ) : Sum (Option (Fin k)) (Fin m) → ℝ :=
  fun t => match t with
    | Sum.inl none => a
    | Sum.inl (some _) => 1
    | Sum.inr _ => ε

/-- **`Q_ε = M Mᵀ`**, verified entrywise. -/
theorem Qeps_eq_fac_mul_transpose (y : Fin n → Fin k → ℝ) (a ε : ℝ)
    (ha : 0 < a) (hε : 0 ≤ ε) (hn : 0 < n) (u : Fin m → Fin n → ℝ) :
    Qeps y a ε u = QepsFac y a ε u * (QepsFac y a ε u).transpose := by
  classical
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hna : (0 : ℝ) ≤ a / (n : ℝ) := div_nonneg ha.le hn'.le
  have hnk : (0 : ℝ) ≤ (k : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg k) hn'.le
  have hsa : Real.sqrt (a / (n : ℝ)) * Real.sqrt (a / (n : ℝ)) = a / (n : ℝ) :=
    Real.mul_self_sqrt hna
  have hsk : Real.sqrt ((k : ℝ) / (n : ℝ)) * Real.sqrt ((k : ℝ) / (n : ℝ))
      = (k : ℝ) / (n : ℝ) := Real.mul_self_sqrt hnk
  have hse : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, QepsFac, Fintype.sum_sum_type, Fintype.sum_option,
    Qeps, Qa, gram, rankOneSum]
  have ht1 : Real.sqrt (a / (n : ℝ)) * Real.sqrt (a / (n : ℝ)) = a / (n : ℝ) := hsa
  have ht2 : ∀ x : Fin k, (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i x)
        * (Real.sqrt ((k : ℝ) / (n : ℝ)) * y j x)
      = ((k : ℝ) / (n : ℝ)) * (y i x * y j x) := by
    intro x
    calc (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i x) * (Real.sqrt ((k : ℝ) / (n : ℝ)) * y j x)
        = (Real.sqrt ((k : ℝ) / (n : ℝ)) * Real.sqrt ((k : ℝ) / (n : ℝ)))
            * (y i x * y j x) := by ring
      _ = ((k : ℝ) / (n : ℝ)) * (y i x * y j x) := by rw [hsk]
  have ht3 : ∀ l : Fin m, (Real.sqrt ε * u l i) * (Real.sqrt ε * u l j)
      = ε * (u l i * u l j) := by
    intro l
    calc (Real.sqrt ε * u l i) * (Real.sqrt ε * u l j)
        = (Real.sqrt ε * Real.sqrt ε) * (u l i * u l j) := by ring
      _ = ε * (u l i * u l j) := by rw [hse]
  rw [Finset.sum_congr rfl (fun x _ => ht2 x), ← Finset.mul_sum,
    Finset.sum_congr rfl (fun l _ => ht3 l), ← Finset.mul_sum, ht1]

/-- **`Mᵀ M = diag(a, 1, …, 1, ε, …, ε)`**. -/
theorem fac_transpose_mul_fac_Qeps {y : Fin n → Fin k → ℝ} (hfr : Frame y) (a ε : ℝ)
    (ha : 0 < a) (hε : 0 < ε) (hn : 0 < n) (hk : 0 < k) (u : Fin m → Fin n → ℝ)
    (hu : ∀ l l', ∑ i, u l i * u l' i = if l = l' then (1 : ℝ) else 0)
    (hue : ∀ l, ∑ i, u l i = 0) (huy : ∀ l p, ∑ i, u l i * y i p = 0) :
    (QepsFac y a ε u).transpose * QepsFac y a ε u
      = Matrix.diagonal (QepsDiag (k := k) a ε) := by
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
  have hse : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
  ext t t'
  rw [Matrix.mul_apply]
  cases t with
  | inl o =>
    cases o with
    | none =>
      cases t' with
      | inl o' =>
        cases o' with
        | none =>
          rw [Matrix.diagonal_apply_eq]
          simp only [Matrix.transpose_apply, QepsFac, QepsDiag]
          rw [Finset.sum_congr rfl (fun i _ => hsa), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp
          try ring
        | some q =>
          rw [Matrix.diagonal_apply_ne (QepsDiag (k := k) a ε) (by simp)]
          simp only [Matrix.transpose_apply, QepsFac, QepsDiag]
          rw [Finset.sum_congr rfl (fun i _ => by
            show Real.sqrt (a / (n : ℝ)) * (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i q)
              = (Real.sqrt (a / (n : ℝ)) * Real.sqrt ((k : ℝ) / (n : ℝ))) * y i q
            ring), ← Finset.mul_sum, hfr.meanzero q, mul_zero]
      | inr l =>
        rw [Matrix.diagonal_apply_ne (QepsDiag (k := k) a ε) (by simp)]
        simp only [Matrix.transpose_apply, QepsFac, QepsDiag]
        rw [Finset.sum_congr rfl (fun i _ => by
          show Real.sqrt (a / (n : ℝ)) * (Real.sqrt ε * u l i)
            = (Real.sqrt (a / (n : ℝ)) * Real.sqrt ε) * u l i
          ring), ← Finset.mul_sum, hue l, mul_zero]
    | some q =>
      cases t' with
      | inl o' =>
        cases o' with
        | none =>
          rw [Matrix.diagonal_apply_ne (QepsDiag (k := k) a ε) (by simp)]
          simp only [Matrix.transpose_apply, QepsFac, QepsDiag]
          rw [Finset.sum_congr rfl (fun i _ => by
            show (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i q) * Real.sqrt (a / (n : ℝ))
              = (Real.sqrt (a / (n : ℝ)) * Real.sqrt ((k : ℝ) / (n : ℝ))) * y i q
            ring), ← Finset.mul_sum, hfr.meanzero q, mul_zero]
        | some q' =>
          by_cases hqq' : q = q'
          · subst hqq'
            rw [Matrix.diagonal_apply_eq]
            simp only [Matrix.transpose_apply, QepsFac, QepsDiag]
            rw [Finset.sum_congr rfl (fun i _ => by
              show (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i q)
                  * (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i q)
                = (Real.sqrt ((k : ℝ) / (n : ℝ)) * Real.sqrt ((k : ℝ) / (n : ℝ)))
                    * (y i q * y i q)
              ring), ← Finset.mul_sum, hfr.tight q q, if_pos rfl, hsk]
            rw [show ((k : ℝ) / (n : ℝ)) * ((n : ℝ) / (k : ℝ)) = 1 from by field_simp]
          · rw [Matrix.diagonal_apply_ne (QepsDiag (k := k) a ε) (by simp [hqq'])]
            simp only [Matrix.transpose_apply, QepsFac, QepsDiag]
            rw [Finset.sum_congr rfl (fun i _ => by
              show (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i q)
                  * (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i q')
                = (Real.sqrt ((k : ℝ) / (n : ℝ)) * Real.sqrt ((k : ℝ) / (n : ℝ)))
                    * (y i q * y i q')
              ring), ← Finset.mul_sum, hfr.tight q q', if_neg hqq', mul_zero]
      | inr l =>
        rw [Matrix.diagonal_apply_ne (QepsDiag (k := k) a ε) (by simp)]
        simp only [Matrix.transpose_apply, QepsFac, QepsDiag]
        rw [Finset.sum_congr rfl (fun i _ => by
          show (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i q) * (Real.sqrt ε * u l i)
            = (Real.sqrt ((k : ℝ) / (n : ℝ)) * Real.sqrt ε) * (u l i * y i q)
          ring), ← Finset.mul_sum, huy l q, mul_zero]
  | inr l =>
    cases t' with
    | inl o' =>
      cases o' with
      | none =>
        rw [Matrix.diagonal_apply_ne (QepsDiag (k := k) a ε) (by simp)]
        simp only [Matrix.transpose_apply, QepsFac, QepsDiag]
        rw [Finset.sum_congr rfl (fun i _ => by
          show (Real.sqrt ε * u l i) * Real.sqrt (a / (n : ℝ))
            = (Real.sqrt (a / (n : ℝ)) * Real.sqrt ε) * u l i
          ring), ← Finset.mul_sum, hue l, mul_zero]
      | some q =>
        rw [Matrix.diagonal_apply_ne (QepsDiag (k := k) a ε) (by simp)]
        simp only [Matrix.transpose_apply, QepsFac, QepsDiag]
        rw [Finset.sum_congr rfl (fun i _ => by
          show (Real.sqrt ε * u l i) * (Real.sqrt ((k : ℝ) / (n : ℝ)) * y i q)
            = (Real.sqrt ((k : ℝ) / (n : ℝ)) * Real.sqrt ε) * (u l i * y i q)
          ring), ← Finset.mul_sum, huy l q, mul_zero]
    | inr l' =>
      by_cases hll' : l = l'
      · subst hll'
        rw [Matrix.diagonal_apply_eq]
        simp only [Matrix.transpose_apply, QepsFac, QepsDiag]
        rw [Finset.sum_congr rfl (fun i _ => by
          show (Real.sqrt ε * u l i) * (Real.sqrt ε * u l i)
            = (Real.sqrt ε * Real.sqrt ε) * (u l i * u l i)
          ring), ← Finset.mul_sum, hu l l, if_pos rfl, hse, mul_one]
      · rw [Matrix.diagonal_apply_ne (QepsDiag (k := k) a ε) (by simp [hll'])]
        simp only [Matrix.transpose_apply, QepsFac, QepsDiag]
        rw [Finset.sum_congr rfl (fun i _ => by
          show (Real.sqrt ε * u l i) * (Real.sqrt ε * u l' i)
            = (Real.sqrt ε * Real.sqrt ε) * (u l i * u l' i)
          ring), ← Finset.mul_sum, hu l l', if_neg hll', mul_zero]

/-- **The rank count**: `rank Q_ε = k + 1 + m`. -/
theorem Qeps_rank {y : Fin n → Fin k → ℝ} (hfr : Frame y) (a ε : ℝ)
    (ha : 0 < a) (hε : 0 < ε) (hn : 0 < n) (hk : 0 < k) (u : Fin m → Fin n → ℝ)
    (hu : ∀ l l', ∑ i, u l i * u l' i = if l = l' then (1 : ℝ) else 0)
    (hue : ∀ l, ∑ i, u l i = 0) (huy : ∀ l p, ∑ i, u l i * y i p = 0) :
    (Qeps y a ε u).rank = k + 1 + m := by
  classical
  have hQ := Qeps_eq_fac_mul_transpose y a ε ha hε.le hn u
  have h1 : (Qeps y a ε u).rank = (QepsFac y a ε u).rank := by
    rw [hQ, Matrix.rank_self_mul_transpose]
  have h2 : (QepsFac y a ε u).rank
      = ((QepsFac y a ε u).transpose * QepsFac y a ε u).rank :=
    (Matrix.rank_transpose_mul_self (QepsFac y a ε u)).symm
  have h3 : ((QepsFac y a ε u).transpose * QepsFac y a ε u).rank = k + 1 + m := by
    rw [fac_transpose_mul_fac_Qeps hfr a ε ha hε hn hk u hu hue huy, Matrix.rank_diagonal]
    have hw : ∀ t : Sum (Option (Fin k)) (Fin m), QepsDiag (k := k) a ε t ≠ 0 := by
      intro t
      cases t with
      | inl o => cases o with
        | none => exact ha.ne'
        | some q => exact one_ne_zero
      | inr l => exact hε.ne'
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hw)]
    simp [Fintype.card_sum, Fintype.card_option]
  rw [h1, h2, h3]

end SDPFormal.Audit11
