/-
The dual certificate for the perturbed cost and the SDP value of `Q_ε`.

`dualCertEps = Diag(a) − Q_ε` is positive semidefinite by `Qeps_cert`, hence every feasible
point satisfies `⟨Q_ε, X⟩ ≤ a n`, and `eeᵀ` attains the bound. This closes
`SDP(Q_ε) = a n` (Theorem 6.2, value part).
-/
import Audit11.HighRank.QepsCert

/-!
Module `Audit11.HighRank.QepsSDP`: SDP value of Q_ε.

See `Audit11/HighRank/README.md` for the group layout.
-/

open Finset
open scoped MatrixOrder

noncomputable section

namespace SDPFormal.Audit11

variable {n k m : ℕ}

/-- The dual certificate matrix `Diag(a) − Q_ε`. -/
noncomputable def dualCertEps (y : Fin n → Fin k → ℝ) (a ε : ℝ)
    (u : Fin m → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if i = j then a else 0) - Qeps y a ε u i j

/-- Turning a matrix quadratic form into its coordinate expansion. -/
theorem dot_mulVec_eq_sum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    dotProduct (star v) (Matrix.mulVec A v) = ∑ i, ∑ j, v i * A i j * v j := by
  simp only [dotProduct, Matrix.mulVec, star_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The quadratic form of `Diag(a) − Q_ε`. -/
theorem dualCertEps_quad (y : Fin n → Fin k → ℝ) (a ε : ℝ) (u : Fin m → Fin n → ℝ)
    (v : Fin n → ℝ) :
    (∑ i, ∑ j, v i * dualCertEps y a ε u i j * v j)
      = a * (∑ i, (v i) ^ 2) - ∑ i, ∑ j, v i * Qeps y a ε u i j * v j := by
  classical
  have hpt : ∀ i j : Fin n, v i * dualCertEps y a ε u i j * v j
      = v i * v j * (if i = j then a else 0) - v i * Qeps y a ε u i j * v j := by
    intro i j; simp only [dualCertEps]; ring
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

theorem dualCertEps_isHermitian {y : Fin n → Fin k → ℝ} (hfr : Frame y) (a ε : ℝ)
    (u : Fin m → Fin n → ℝ) : (dualCertEps y a ε u).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [dualCertEps, Matrix.conjTranspose_apply, star_trivial]
  rw [Qeps_symm hfr a ε u]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- **`Diag(a) − Q_ε ⪰ 0`** for `ε ≤ a − 1`. -/
theorem dualCertEps_psd {y : Fin n → Fin k → ℝ} (hfr : Frame y) (a ε : ℝ)
    (ha : 1 ≤ a) (hε0 : 0 ≤ ε) (hεa : ε ≤ a - 1) (hn : 0 < n) (hk : 0 < k)
    (u : Fin m → Fin n → ℝ)
    (hu : ∀ l l', ∑ i, u l i * u l' i = if l = l' then (1 : ℝ) else 0)
    (hue : ∀ l, ∑ i, u l i = 0) :
    (dualCertEps y a ε u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨dualCertEps_isHermitian hfr a ε u, ?_⟩
  intro v
  rw [dot_mulVec_eq_sum, dualCertEps_quad]
  exact Qeps_cert hfr a ε ha hε0 hεa hn hk u hu hue v

/-- Pairing the certificate with a feasible point. -/
theorem dualCertEps_inner_eq (y : Fin n → Fin k → ℝ) (a ε : ℝ)
    (u : Fin m → Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (hd : ∀ i, X i i = 1) :
    ∑ i, ∑ j, dualCertEps y a ε u i j * X i j
      = a * (n : ℝ) - frobSq (Qeps y a ε u) X := by
  classical
  have hpt : ∀ i j : Fin n, dualCertEps y a ε u i j * X i j
      = (if i = j then a else 0) * X i j - Qeps y a ε u i j * X i j := by
    intro i j; simp only [dualCertEps]; ring
  simp only [hpt, Finset.sum_sub_distrib, frobSq]
  congr 1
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
  exact hdiag

/-- **`SDP(Q_ε) ≤ a n`**: the upper bound from the certificate. -/
theorem Qeps_sdp_le {y : Fin n → Fin k → ℝ} (hfr : Frame y) (a ε : ℝ)
    (ha : 1 ≤ a) (hε0 : 0 ≤ ε) (hεa : ε ≤ a - 1) (hn : 0 < n) (hk : 0 < k)
    (u : Fin m → Fin n → ℝ)
    (hu : ∀ l l', ∑ i, u l i * u l' i = if l = l' then (1 : ℝ) else 0)
    (hue : ∀ l, ∑ i, u l i = 0)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : Elliptope X) :
    frobSq (Qeps y a ε u) X ≤ a * (n : ℝ) := by
  have hA := dualCertEps_psd hfr a ε ha hε0 hεa hn hk u hu hue
  have hnn := posSemidef_frob_nonneg hA hX.1
  have hid := dualCertEps_inner_eq y a ε u X hX.2
  linarith

/-- The perturbation contributes nothing at `eeᵀ`, because every `u_l` sums to zero. -/
theorem frobSq_Qeps_allOnes {y : Fin n → Fin k → ℝ} (hfr : Frame y) (a ε : ℝ)
    (u : Fin m → Fin n → ℝ) (hue : ∀ l, ∑ i, u l i = 0) (hn : 0 < n) :
    frobSq (Qeps y a ε u) (allOnes n) = a * (n : ℝ) := by
  classical
  have hB0 : (∑ i, ∑ j, rankOneSum u i j) = 0 := by
    have hcalc : (∑ i, ∑ j, ∑ l, u l i * u l j)
        = ∑ l, (∑ i, u l i) * (∑ j, u l j) := by
      calc (∑ i, ∑ j, ∑ l, u l i * u l j)
          = ∑ i, ∑ l, ∑ j, u l i * u l j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ l, ∑ i, ∑ j, u l i * u l j := Finset.sum_comm
        _ = ∑ l, (∑ i, u l i) * (∑ j, u l j) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Fintype.sum_mul_sum]
    simp only [rankOneSum]
    rw [hcalc]
    simp only [hue, mul_zero, Finset.sum_const_zero]
  simp only [frobSq, allOnes, mul_one]
  have hsplit : ∀ i j : Fin n, Qeps y a ε u i j = Qa y a i j + ε * rankOneSum u i j :=
    fun i j => rfl
  simp only [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ i, ∑ j, Qa y a i j) = a * (n : ℝ) := by
    simpa only [frobSq, allOnes, mul_one] using frobSq_Qa_allOnes y hfr a hn
  have h2 : (∑ i, ∑ j, ε * rankOneSum u i j) = 0 := by
    rw [show (∑ i, ∑ j, ε * rankOneSum u i j) = ε * ∑ i, ∑ j, rankOneSum u i j from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]]
    rw [hB0, mul_zero]
  linarith

/-- **`SDP(Q_ε) = a n`**. -/
theorem Qeps_sdp {y : Fin n → Fin k → ℝ} (hfr : Frame y) (a ε : ℝ)
    (ha : 1 ≤ a) (hε0 : 0 ≤ ε) (hεa : ε ≤ a - 1) (hn : 0 < n) (hk : 0 < k)
    (u : Fin m → Fin n → ℝ)
    (hu : ∀ l l', ∑ i, u l i * u l' i = if l = l' then (1 : ℝ) else 0)
    (hue : ∀ l, ∑ i, u l i = 0) :
    sdp (Qeps y a ε u) = a * (n : ℝ) := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨frobSq (Qeps y a ε u) (allOnes n), allOnes n, allOnes_elliptope n, rfl⟩
    · rintro v ⟨X, hX, rfl⟩
      exact Qeps_sdp_le hfr a ε ha hε0 hεa hn hk u hu hue X hX
  · have hbdd : BddAbove {v : ℝ |
        ∃ X : Matrix (Fin n) (Fin n) ℝ, Elliptope X ∧ v = frobSq (Qeps y a ε u) X} := by
      refine ⟨a * (n : ℝ), ?_⟩
      rintro v ⟨X, hX, rfl⟩
      exact Qeps_sdp_le hfr a ε ha hε0 hεa hn hk u hu hue X hX
    have hmem : a * (n : ℝ) ∈ {v : ℝ |
        ∃ X : Matrix (Fin n) (Fin n) ℝ, Elliptope X ∧ v = frobSq (Qeps y a ε u) X} := by
      refine ⟨allOnes n, allOnes_elliptope n, ?_⟩
      exact (frobSq_Qeps_allOnes hfr a ε u hue hn).symm
    exact le_csSup hbdd hmem

/-! ### Uniqueness of the optimizer -/

/-- The quadratic form of the centring projector. -/
theorem centering_quad (hn : 0 < n) (v : Fin n → ℝ) :
    (∑ i, ∑ j, v i * centering n i j * v j)
      = (∑ i, (v i) ^ 2) - (∑ i, v i) ^ 2 / (n : ℝ) := by
  classical
  have hpt : ∀ i j : Fin n, v i * centering n i j * v j
      = v i * v j * (if i = j then (1 : ℝ) else 0) - (n : ℝ)⁻¹ * (v i * v j) := by
    intro i j; simp only [centering]; ring
  simp only [hpt, Finset.sum_sub_distrib]
  congr 1
  · have hin : ∀ i : Fin n, ∑ j, v i * v j * (if i = j then (1 : ℝ) else 0) = v i * v i := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [if_pos rfl]; ring
      · intro b _ hb; rw [if_neg (fun h : i = b => hb h.symm)]; ring
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [hin, pow_two]
  · rw [show (∑ i, ∑ j, (n : ℝ)⁻¹ * (v i * v j))
        = (n : ℝ)⁻¹ * ∑ i, ∑ j, v i * v j from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]]
    have hsq : (∑ i, ∑ j, v i * v j) = (∑ i, v i) ^ 2 := by
      rw [pow_two, Fintype.sum_mul_sum]
    rw [hsq]; ring

/-- The perturbation matrix is positive semidefinite. -/
theorem rankOneSum_psd (u : Fin m → Fin n → ℝ) : (rankOneSum u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian]
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact (rankOneSum_symm u i j).symm
  · intro v
    rw [dot_mulVec_eq_sum, rankOneSum_quad_eq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The sum along orthonormal rows is an orthogonal projector bounded by the identity. -/
theorem rankOneSum_projection (u : Fin m → Fin n → ℝ)
    (hu : ∀ l l', ∑ i, u l i * u l' i = if l = l' then (1 : ℝ) else 0) :
    rankOneSum u * rankOneSum u = rankOneSum u ∧
      (rankOneSum u).PosSemidef ∧ ((1 : Paper11.Mat n n) - rankOneSum u).PosSemidef := by
  have hpos := rankOneSum_psd u
  refine ⟨?_, hpos, ?_⟩
  · let U : Matrix (Fin m) (Fin n) ℝ := u
    have hgram : rankOneSum u = U.transpose * U := rfl
    have hrows : U * U.transpose = 1 := by
      ext l l'
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact hu l l'
    rw [hgram, Matrix.mul_assoc U.transpose U (U.transpose * U),
      ← Matrix.mul_assoc U U.transpose U, hrows, Matrix.one_mul]
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.sub hpos.isHermitian, fun v => ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dot_mulVec_eq_sum,
      rankOneSum_quad_eq]
    exact sub_nonneg.mpr (by simpa only [star_trivial, dotProduct, pow_two] using bessel u hu v)

/-- **`centering − Σ_l u_l u_lᵀ ⪰ 0`**: this is centred Bessel in matrix form. -/
theorem centering_sub_rankOneSum_psd {u : Fin m → Fin n → ℝ} (hn : 0 < n)
    (hu : ∀ l l', ∑ i, u l i * u l' i = if l = l' then (1 : ℝ) else 0)
    (hue : ∀ l, ∑ i, u l i = 0) :
    (centering n - rankOneSum u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian]
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, centering]
    rw [rankOneSum_symm u j i]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]
  · intro v
    rw [dot_mulVec_eq_sum]
    have hpt : ∀ i j : Fin n, v i * (centering n - rankOneSum u) i j * v j
        = v i * centering n i j * v j - v i * rankOneSum u i j * v j := by
      intro i j; simp only [Matrix.sub_apply]; ring
    simp only [hpt, Finset.sum_sub_distrib]
    rw [centering_quad hn, rankOneSum_quad_eq]
    linarith [bessel_centered u hu hue hn v]

/-- Splitting the certificate into the `a = 1` part, the centring part and the perturbation. -/
theorem dualCertEps_split (y : Fin n → Fin k → ℝ) (a ε : ℝ) (u : Fin m → Fin n → ℝ)
    (hn : 0 < n) (i j : Fin n) :
    dualCertEps y a ε u i j
      = dualCert y 1 i j + (a - 1) * centering n i j - ε * rankOneSum u i j := by
  rw [show dualCertEps y a ε u i j = dualCert y a i j - ε * rankOneSum u i j from by
    simp only [dualCertEps, dualCert, Qeps]; ring]
  rw [dualCert_split y a hn i j]

/-- **Uniqueness**: if a feasible point attains `a n` then it is `eeᵀ`. -/
theorem Qeps_unique {y : Fin n → Fin k → ℝ} (hfr : Frame y) (a ε : ℝ) (ha : 1 < a)
    (hε0 : 0 ≤ ε) (hεa : ε < a - 1) (hn : 0 < n) (hk : 0 < k)
    (u : Fin m → Fin n → ℝ)
    (hu : ∀ l l', ∑ i, u l i * u l' i = if l = l' then (1 : ℝ) else 0)
    (hue : ∀ l, ∑ i, u l i = 0)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : Elliptope X)
    (hval : frobSq (Qeps y a ε u) X = a * (n : ℝ)) : X = allOnes n := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have ha1 : 1 ≤ a := le_of_lt ha
  -- the certificate pairs to zero
  have hA0 : ∑ i, ∑ j, dualCertEps y a ε u i j * X i j = 0 := by
    rw [dualCertEps_inner_eq y a ε u X hX.2, hval]; ring
  -- its decomposition
  have hsplit : ∑ i, ∑ j, dualCertEps y a ε u i j * X i j
      = (∑ i, ∑ j, dualCert y 1 i j * X i j)
        + (a - 1) * (∑ i, ∑ j, centering n i j * X i j)
        - ε * (∑ i, ∑ j, rankOneSum u i j * X i j) := by
    rw [show (∑ i, ∑ j, dualCertEps y a ε u i j * X i j)
        = ∑ i, ∑ j, (dualCert y 1 i j * X i j
            + (a - 1) * (centering n i j * X i j)
            - ε * (rankOneSum u i j * X i j)) from
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [dualCertEps_split y a ε u hn i j]; ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ i, ∑ j, (a - 1) * (centering n i j * X i j))
        = (a - 1) * ∑ i, ∑ j, centering n i j * X i j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    have h2 : (∑ i, ∑ j, ε * (rankOneSum u i j * X i j))
        = ε * ∑ i, ∑ j, rankOneSum u i j * X i j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [h1, h2]
  have hsum0 : (∑ i, ∑ j, dualCert y 1 i j * X i j)
      + (a - 1) * (∑ i, ∑ j, centering n i j * X i j)
      - ε * (∑ i, ∑ j, rankOneSum u i j * X i j) = 0 := by
    rw [← hsplit]; exact hA0
  -- nonnegativity of the three pieces
  have hA1nn : 0 ≤ ∑ i, ∑ j, dualCert y 1 i j * X i j :=
    posSemidef_frob_nonneg (dualCert_psd y hfr 1 le_rfl hk hn) hX.1
  have hPnn : 0 ≤ ∑ i, ∑ j, centering n i j * X i j :=
    posSemidef_frob_nonneg (centering_posSemidef n hn) hX.1
  have hCB : (∑ i, ∑ j, rankOneSum u i j * X i j)
      ≤ ∑ i, ∑ j, centering n i j * X i j := by
    have h := posSemidef_frob_nonneg (centering_sub_rankOneSum_psd hn hu hue) hX.1
    have hpt : ∀ i j : Fin n, (centering n - rankOneSum u) i j * X i j
        = centering n i j * X i j - rankOneSum u i j * X i j := by
      intro i j; simp only [Matrix.sub_apply]; ring
    simp only [hpt, Finset.sum_sub_distrib] at h
    linarith
  -- hence the centring term vanishes
  have hprod : (a - 1 - ε) * (∑ i, ∑ j, centering n i j * X i j) = 0 := by
    have hnn : 0 ≤ (a - 1 - ε) * (∑ i, ∑ j, centering n i j * X i j) :=
      mul_nonneg (by linarith) hPnn
    have h4 : ε * (∑ i, ∑ j, rankOneSum u i j * X i j)
        ≤ ε * (∑ i, ∑ j, centering n i j * X i j) :=
      mul_le_mul_of_nonneg_left hCB hε0
    have hle : (a - 1 - ε) * (∑ i, ∑ j, centering n i j * X i j) ≤ 0 := by
      nlinarith [hsum0, hA1nn, h4]
    linarith
  have hC0 : ∑ i, ∑ j, centering n i j * X i j = 0 := by
    have h6 : 0 < a - 1 - ε := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left h6.ne'
  -- and then `X = eeᵀ`
  have hsum : ∑ i, ∑ j, X i j = (n : ℝ) * (n : ℝ) := by
    have hci := centering_inner n X hX.2
    rw [hci] at hC0
    field_simp at hC0
    linarith
  have hall := all_eq_one_of_sum (fun i j => elliptope_entry_le_one hX i j) hsum
  ext i j
  simpa [allOnes] using hall i j

end SDPFormal.Audit11
