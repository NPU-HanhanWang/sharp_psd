/-
The dual certificate for the perturbed cost: `Diag(a) − Q_ε ⪰ 0`, hence
`SDP(Q_ε) ≤ a n`.

The proof is the one used for `Qa` (`dualCert_psd`) with the perturbation term handled by
`bessel_centered`. Concretely, for every `v`:
`a‖v‖² − ⟨v, Q_ε v⟩ = a(‖v‖² − (Σv)²/n) − (k/n)‖Yᵀv‖² − ε ∑_l (u_l·v)²`
and, since `∑_l (u_l·v)² ≤ ‖v‖² − (Σv)²/n` and `a − ε ≥ 1`, this is nonnegative.
-/
import Audit11.HighRank.BesselCentered

/-!
Module `Audit11.HighRank.QepsCert`: Dual certificate for Q_ε.

See `Audit11/HighRank/README.md` for the group layout.
-/

open Finset
open scoped MatrixOrder

set_option maxHeartbeats 1200000

noncomputable section

namespace SDPFormal.Audit11

variable {n k m : ℕ}

/-- `⟨v, (YYᵀ) v⟩` as a sum of squares. -/
theorem gram_quad (y : Fin n → Fin k → ℝ) (v : Fin n → ℝ) :
    (∑ i, ∑ j, v i * gram y i j * v j) = ∑ q, (∑ i, y i q * v i) ^ 2 := by
  classical
  have hpt : ∀ i j : Fin n, v i * gram y i j * v j
      = ∑ q, (y i q * v i) * (y j q * v j) := by
    intro i j
    simp only [gram]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  simp only [hpt]
  calc (∑ i, ∑ j, ∑ q, (y i q * v i) * (y j q * v j))
      = ∑ i, ∑ q, ∑ j, (y i q * v i) * (y j q * v j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ q, ∑ i, ∑ j, (y i q * v i) * (y j q * v j) := Finset.sum_comm
    _ = ∑ q, (∑ i, y i q * v i) ^ 2 := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [pow_two, Fintype.sum_mul_sum]

/-- The quadratic form of `Q_a`. -/
theorem Qa_quad (y : Fin n → Fin k → ℝ) (a : ℝ) (v : Fin n → ℝ) :
    (∑ i, ∑ j, v i * Qa y a i j * v j)
      = (a / (n : ℝ)) * (∑ i, v i) ^ 2
        + ((k : ℝ) / (n : ℝ)) * ∑ q, (∑ i, y i q * v i) ^ 2 := by
  classical
  have hpt : ∀ i j : Fin n, v i * Qa y a i j * v j
      = (a / (n : ℝ)) * (v i * v j)
        + ((k : ℝ) / (n : ℝ)) * (v i * gram y i j * v j) := by
    intro i j; simp only [Qa]; ring
  have h1 : (∑ i, ∑ j, v i * v j) = (∑ i, v i) ^ 2 := by
    rw [pow_two, Fintype.sum_mul_sum]
  simp only [hpt, Finset.sum_add_distrib]
  rw [show (∑ i, ∑ j, (a / (n : ℝ)) * (v i * v j))
      = (a / (n : ℝ)) * (∑ i, ∑ j, v i * v j) from by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]]
  rw [show (∑ i, ∑ j, ((k : ℝ) / (n : ℝ)) * (v i * gram y i j * v j))
      = ((k : ℝ) / (n : ℝ)) * (∑ i, ∑ j, v i * gram y i j * v j) from by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]]
  rw [h1, gram_quad]

/-- The quadratic form of `Diag(a) − Q_a` is `a‖v‖² − ⟨v, Q_a v⟩`. -/
theorem dualCert_quad (y : Fin n → Fin k → ℝ) (a : ℝ) (v : Fin n → ℝ) :
    (∑ i, ∑ j, v i * dualCert y a i j * v j)
      = a * (∑ i, (v i) ^ 2) - ∑ i, ∑ j, v i * Qa y a i j * v j := by
  classical
  have hpt : ∀ i j : Fin n, v i * dualCert y a i j * v j
      = v i * v j * (if i = j then a else 0) - v i * Qa y a i j * v j := by
    intro i j; simp only [dualCert]; ring
  simp only [hpt, Finset.sum_sub_distrib]
  congr 1
  have hin : ∀ i : Fin n, ∑ j, v i * v j * (if i = j then a else 0) = v i * (v i * a) := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]; ring
    · intro b _ hb; rw [if_neg (fun h : i = b => hb h.symm)]; ring
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp only [hin]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The quadratic form of the perturbation. -/
theorem rankOneSum_quad_form (u : Fin m → Fin n → ℝ) (v : Fin n → ℝ) :
    (∑ i, ∑ j, v i * rankOneSum u i j * v j) = ∑ l, (∑ i, u l i * v i) ^ 2 :=
  rankOneSum_quad_eq u v

/-- The quadratic form of `Q_ε`. -/
theorem Qeps_quad (y : Fin n → Fin k → ℝ) (a ε : ℝ) (u : Fin m → Fin n → ℝ)
    (v : Fin n → ℝ) :
    (∑ i, ∑ j, v i * Qeps y a ε u i j * v j)
      = (a / (n : ℝ)) * (∑ i, v i) ^ 2
        + ((k : ℝ) / (n : ℝ)) * ∑ q, (∑ i, y i q * v i) ^ 2
        + ε * ∑ l, (∑ i, u l i * v i) ^ 2 := by
  classical
  have hpt : ∀ i j : Fin n, v i * Qeps y a ε u i j * v j
      = v i * Qa y a i j * v j + ε * (v i * rankOneSum u i j * v j) := by
    intro i j; simp only [Qeps]; ring
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Qa_quad, rankOneSum_quad_form]

/-- **The certificate inequality**: `a‖v‖² − ⟨v, Q_ε v⟩ ≥ 0` whenever `ε ≤ a − 1`.

Multiplying by `n` turns the three terms into `a·Un − k·Q − ε·(n·Sb)` with
`Un = n‖v‖² − (Σv)²`, and the two inputs are exactly `k·Q ≤ Un` (the `a = 1` frame
certificate) and `n·Sb ≤ Un` (centred Bessel). -/
theorem Qeps_cert {y : Fin n → Fin k → ℝ} (hfr : Frame y) (a ε : ℝ)
    (ha : 1 ≤ a) (hε0 : 0 ≤ ε) (hεa : ε ≤ a - 1) (hn : 0 < n) (hk : 0 < k)
    (u : Fin m → Fin n → ℝ)
    (hu : ∀ l l', ∑ i, u l i * u l' i = if l = l' then (1 : ℝ) else 0)
    (hue : ∀ l, ∑ i, u l i = 0) (v : Fin n → ℝ) :
    0 ≤ a * (∑ i, (v i) ^ 2) - ∑ i, ∑ j, v i * Qeps y a ε u i j * v j := by
  classical
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
  -- (1) the `a = 1` frame certificate, multiplied by `n`
  have hX : (k : ℝ) * ∑ q, (∑ i, y i q * v i) ^ 2
      ≤ (n : ℝ) * (∑ i, (v i) ^ 2) - (∑ i, v i) ^ 2 := by
    have hpsd := dualCert_psd y hfr 1 le_rfl hk hn
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
    rw [show dotProduct (star v) (Matrix.mulVec (dualCert y 1) v)
        = ∑ i, ∑ j, v i * dualCert y 1 i j * v j from by
      simp only [dotProduct, Matrix.mulVec, star_trivial]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring] at h
    rw [dualCert_quad, Qa_quad] at h
    simp only [one_mul] at h
    have hh : 0 ≤ (∑ i, (v i) ^ 2) - (1 / (n : ℝ)) * (∑ i, v i) ^ 2
        - ((k : ℝ) / (n : ℝ)) * ∑ q, (∑ i, y i q * v i) ^ 2 := by
      have heq : (∑ i, (v i) ^ 2) - (1 / (n : ℝ)) * (∑ i, v i) ^ 2
          - ((k : ℝ) / (n : ℝ)) * ∑ q, (∑ i, y i q * v i) ^ 2
          = (∑ i, (v i) ^ 2)
            - ((1 / (n : ℝ)) * (∑ i, v i) ^ 2
              + ((k : ℝ) / (n : ℝ)) * ∑ q, (∑ i, y i q * v i) ^ 2) := by ring
      rw [heq]; exact h
    have h2 := mul_nonneg hn'.le hh
    have h3 : (n : ℝ) * ((∑ i, (v i) ^ 2) - (1 / (n : ℝ)) * (∑ i, v i) ^ 2
        - ((k : ℝ) / (n : ℝ)) * ∑ q, (∑ i, y i q * v i) ^ 2)
        = (n : ℝ) * (∑ i, (v i) ^ 2) - (∑ i, v i) ^ 2
          - (k : ℝ) * ∑ q, (∑ i, y i q * v i) ^ 2 := by
      field_simp
    rw [h3] at h2
    linarith
  -- (2) centred Bessel, multiplied by `n`
  have hB : (n : ℝ) * ∑ l, (∑ i, u l i * v i) ^ 2
      ≤ (n : ℝ) * (∑ i, (v i) ^ 2) - (∑ i, v i) ^ 2 := by
    have h := bessel_centered u hu hue hn v
    have hmul := mul_le_mul_of_nonneg_left h hn'.le
    have hd : (n : ℝ) * ((∑ i, v i) ^ 2 / (n : ℝ)) = (∑ i, v i) ^ 2 := by
      field_simp
    rw [mul_sub, hd] at hmul
    exact hmul
  -- (3) multiply the goal by `n` and combine the two inputs
  rw [Qeps_quad]
  have hfin : (n : ℝ) * (a * (∑ i, (v i) ^ 2)
      - ((a / (n : ℝ)) * (∑ i, v i) ^ 2
        + ((k : ℝ) / (n : ℝ)) * ∑ q, (∑ i, y i q * v i) ^ 2
        + ε * ∑ l, (∑ i, u l i * v i) ^ 2))
      = a * ((n : ℝ) * (∑ i, (v i) ^ 2) - (∑ i, v i) ^ 2)
        - (k : ℝ) * ∑ q, (∑ i, y i q * v i) ^ 2
        - ε * ((n : ℝ) * ∑ l, (∑ i, u l i * v i) ^ 2) := by
    field_simp
    ring
  have hpos : 0 ≤ a * ((n : ℝ) * (∑ i, (v i) ^ 2) - (∑ i, v i) ^ 2)
      - (k : ℝ) * ∑ q, (∑ i, y i q * v i) ^ 2
      - ε * ((n : ℝ) * ∑ l, (∑ i, u l i * v i) ^ 2) := by
    have hQnn : (0 : ℝ) ≤ ∑ q, (∑ i, y i q * v i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hkQ : (0 : ℝ) ≤ (k : ℝ) * ∑ q, (∑ i, y i q * v i) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg k) hQnn
    have hUn : (0 : ℝ) ≤ (n : ℝ) * (∑ i, (v i) ^ 2) - (∑ i, v i) ^ 2 := by
      linarith
    have ha1 : (0 : ℝ) ≤ a - 1 := by linarith
    have h4 : ε * ((n : ℝ) * ∑ l, (∑ i, u l i * v i) ^ 2)
        ≤ ε * ((n : ℝ) * (∑ i, (v i) ^ 2) - (∑ i, v i) ^ 2) :=
      mul_le_mul_of_nonneg_left hB hε0
    have h5 : ε * ((n : ℝ) * (∑ i, (v i) ^ 2) - (∑ i, v i) ^ 2)
        ≤ (a - 1) * ((n : ℝ) * (∑ i, (v i) ^ 2) - (∑ i, v i) ^ 2) :=
      mul_le_mul_of_nonneg_right hεa hUn
    nlinarith [h4, h5, hUn, ha1, hX]
  rw [← hfin] at hpos
  exact (mul_nonneg_iff_of_pos_left hn').mp hpos

end SDPFormal.Audit11
