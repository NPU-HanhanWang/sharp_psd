/-
The exact higher-rank construction of Theorem 6.1 and the class-wide infimum of Theorem 6.2.
-/
import Audit11.HighRank.QepsSDP
import Audit11.Geometry.StrictOrbitMaximum

/-!
Module `Audit11.HighRank.SharpRanks`: Sharpness construction at every higher rank.

See `Audit11/HighRank/README.md` for the group layout.
-/

open Finset
open scoped MatrixOrder

noncomputable section

namespace SDPFormal.Audit11

variable {n k m : ℕ}

/-- The all-ones matrix has rank one. -/
theorem allOnes_rank {N : ℕ} (hN : 0 < N) : (allOnes N).rank = 1 := by
  classical
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    linarith
  let M : Matrix (Fin N) (Fin 1) ℝ := fun _ _ => 1
  have hM : allOnes N = M * M.transpose := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [M, Matrix.transpose, allOnes]
    simp
  rw [hM, Matrix.rank_self_mul_transpose, ← Matrix.rank_transpose_mul_self M]
  have hdiag : M.transpose * M = Matrix.diagonal (fun _ : Fin 1 => (N : ℝ)) := by
    ext i j
    fin_cases i
    fin_cases j
    rw [Matrix.mul_apply]
    simp only [M, Matrix.transpose, Matrix.diagonal]
    simp
  rw [hdiag, Matrix.rank_diagonal,
    Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ : Fin 1 => hN0))]
  simp

/-- `Q_ε` is positive semidefinite as a matrix. -/
theorem Qeps_posSemidef {y : Fin n → Fin k → ℝ} (hfr : Frame y) (a ε : ℝ) (ha : 0 < a)
    (hε : 0 ≤ ε) (hn : 0 < n) (u : Fin m → Fin n → ℝ) :
    (Qeps y a ε u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian]
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact (Qeps_symm hfr a ε u i j).symm
  · intro v
    rw [dot_mulVec_eq_sum]
    exact Qeps_quad_nonneg y a ε ha hε hn u v

/-- `Q_ε` as a scalar multiple plus a sum. -/
theorem Qeps_eq_add_smul (y : Fin n → Fin k → ℝ) (a ε : ℝ) (u : Fin m → Fin n → ℝ) :
    Qeps y a ε u = Qa y a + ε • rankOneSum u := by
  ext i j
  simp only [Qeps, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

theorem Qa_matrix_psd {y : Paper11.Mat n k} (hf : Frame y) (hn : 0 < n)
    {a : ℝ} (ha : 0 < a) : (Qa y a).PosSemidef := by
  let u : Fin 0 → Fin n → ℝ := fun l => Fin.elim0 l
  have h := Qeps_posSemidef hf a 0 ha le_rfl hn u
  rwa [Qeps_eq_add_smul y a 0 u, zero_smul, add_zero] at h

/-- The perturbation annihilates the frame. -/
theorem rankOneSum_mul_y {u : Fin m → Fin n → ℝ} {y : Fin n → Fin k → ℝ}
    (huy : ∀ l p, ∑ i, u l i * y i p = 0) (i : Fin n) (p : Fin k) :
    ∑ j, rankOneSum u i j * y j p = 0 := by
  classical
  have hpt : ∀ j : Fin n, rankOneSum u i j * y j p = ∑ l, u l i * (u l j * y j p) := by
    intro j
    simp only [rankOneSum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [hpt]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun l _ => by rw [← Finset.mul_sum, huy l p, mul_zero]

/-- The frame cost `Q_a` is negative definite on the normal space to the orbit. -/
theorem Qa_normal_neg {y : Fin n → Fin k → ℝ} (hf : Frame y) (h3 : ThirdMoment y)
    (h4m : FourthMoment y) (hn : 0 < n) (hk : 2 ≤ k) (a : ℝ) (ha : 1 < a)
    (ha' : a < (k : ℝ) / ((k : ℝ) - 1)) :
    ∀ V, IsTangent y V → Paper11.normalToOrbit y V → V ≠ 0 → hessForm (Qa y a) y V < 0 := by
  have hk' : 0 < k := by omega
  intro V ht horth hv
  rw [frame_hessian hf a hn hk' ht]
  apply Theorem45_strict_neg y hf h3 h4m V a hn hk ha ha' ht
  rintro ⟨b, hb, h⟩
  have hz : ipField V V = 0 := by
    conv_lhs => arg 2; rw [h]
    exact horth b hb
  exact hv ((ipField_self_eq_zero V).mp hz)

/-- `Paper11.valSDP` and `sdp` are the same supremum. -/
theorem valSDP_eq_sdp (q : Matrix (Fin n) (Fin n) ℝ) : Paper11.valSDP q = sdp q := rfl

private theorem valCut_eq_valSDP_of_allOnes {q : Paper11.Mat n n}
    (hopt : frobSq q (allOnes n) = Paper11.valSDP q) :
    Paper11.valCut q = Paper11.valSDP q := by
  rw [valSDP_eq_sdp] at hopt ⊢
  apply le_antisymm (binary_le_sdp q)
  apply le_csSup
  · refine ⟨sdp q, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    have h : frobSq q (outer x) ≤ sdp q :=
      le_csSup (feasible_bounded q) ⟨outer x, outer_elliptope x hx, rfl⟩
    simpa only [frobSq_outer, mul_left_comm, mul_comm, mul_assoc] using h
  · refine ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩
    simpa only [frobSq, allOnes, one_mul, mul_one] using hopt.symm

/-- The explicit full-Hessian gap in equation `eq:mu`. -/
theorem frameTransverseMargin_eq_paper (k : ℕ) (a : ℝ) :
    Paper11.frameTransverseMargin k a =
      min (2 * (1 - a * ((k : ℝ) - 1) / k)) (4 / ((k : ℝ) + 2)) := by
  have hden : 0 < (k : ℝ) + 2 := by positivity
  have hA : -lamA k = 2 / ((k : ℝ) + 2) := by
    unfold lamA
    field_simp [hden.ne']
    ring
  have hle : -lamA k ≤ 1 := by
    rw [hA, div_le_iff₀ hden]
    have hk : 0 ≤ (k : ℝ) := by positivity
    linarith
  rw [Paper11.frameTransverseMargin, min_eq_left hle, mul_min_of_nonneg _ _ (by norm_num), hA,
    lamC]
  congr 1 <;> ring

def highrankWitness (c : ℕ) (a : ℝ) (q : Paper11.Mat n n) (y : Paper11.Mat n k) : Prop :=
    k + c ≤ n ∧ q.PosSemidef ∧ q.rank = k + c ∧
      UnitRows y ∧ Paper11.stationary q y ∧ q * y = y ∧ Dmat q y = 1 ∧ Fval q y = n ∧
      Paper11.valSDP q = a * n ∧ Paper11.valCut q = a * n ∧
      Elliptope (allOnes n) ∧ frobSq q (allOnes n) = Paper11.valSDP q ∧
      (∀ x, Elliptope x → frobSq q x = Paper11.valSDP q → x = allOnes n) ∧
      Paper11.strictMaximum q y ∧ (∃ z : Paper11.Mat n k, UnitRows z ∧ Fval q y < Fval q z) ∧
      Fval q y / Paper11.valSDP q = 1 / a

/-- The frame and perturbing projection can be fixed independently of the parameter. -/
theorem highrank_family (k c : ℕ) (hk : 2 ≤ k) (hc : 1 ≤ c) :
    ∃ (n : ℕ) (y : Paper11.Mat n k) (u : Fin (c - 1) → Fin n → ℝ),
      ∀ a : ℝ, 1 < a → a < (k : ℝ) / ((k : ℝ) - 1) →
        ∃ ε : ℝ, (if c = 1 then ε = 0 else
          0 < ε ∧ ε < min (a - 1) (Paper11.frameTransverseMargin k a / 2)) ∧
          highrankWitness c a (Qeps y a ε u) y := by
  classical
  have hk0 : 0 < k := by omega
  -- the fourth-moment frame, repeated `2c` times: `n = 2c·n₀`
  obtain ⟨n₀, y₀, hn₀_eq, hy₀_unit, hy₀_zero, hy₀_tight, hy₀_third, hy₀_fourth⟩ :=
    exists_moment_frames k hk
  have hn₀_pos : 0 < n₀ := by rw [hn₀_eq]; positivity
  have hfr₀ : Frame y₀ := ⟨hy₀_unit, hy₀_zero, fun p q => by
    rw [hy₀_tight p q]
    by_cases h : p = q <;> simp [h]⟩
  set y := frameRepeat y₀ (2 * c) with hydef
  have hfr : Frame y := by rw [hydef]; exact frameRepeat_frame hfr₀ (2 * c)
  have hthird : ThirdMoment y := by rw [hydef]; exact frameRepeat_third hy₀_third (2 * c)
  have hfourth : FourthMoment y := by rw [hydef]; exact frameRepeat_fourth hy₀_fourth (2 * c)
  have hn_pos : 0 < 2 * c * n₀ := by positivity
  -- `c-1` orthonormal vectors orthogonal to `e` and to the columns of `y`
  obtain ⟨u, _, hu_orth, hue, huy⟩ :=
    exists_ortho_complement (c := c) y₀ hn₀_pos
  have huy' : ∀ l p, ∑ i, u l i * y i p = 0 := by
    intro l p; rw [hydef]; exact huy l p
  refine ⟨2 * c * n₀, y, u, ?_⟩
  intro a ha1 ha_lt
  have ha_pos : 0 < a := by linarith
  -- the perturbation size
  have hQsym : ∀ i j, Qa y a i j = Qa y a j i := by
    intro i j
    simp only [Qa, gram]
    rw [show (∑ p, y i p * y j p) = ∑ p, y j p * y i p from
      Finset.sum_congr rfl fun p _ => by ring]
  have hs : Qa y a * (show Paper11.Mat (2 * c * n₀) k from y) =
      Dmat (Qa y a) y * (show Paper11.Mat (2 * c * n₀) k from y) := by
    ext i p
    exact (Paper11.stationary_Qa y hfr hn_pos hk0 a i p).trans
      (Matrix.diagonal_mul (dval (Qa y a) y) (show Paper11.Mat (2 * c * n₀) k from y) i p).symm
  have hB : rankOneSum u * (show Paper11.Mat (2 * c * n₀) k from y) = 0 := by
    ext i p
    exact rankOneSum_mul_y huy' i p
  have hcontract := (rankOneSum_projection u hu_orth).2.2
  set μ := min (2 * (1 - a * ((k : ℝ) - 1) / k)) (4 / ((k : ℝ) + 2))
  have hμeq : μ = Paper11.frameTransverseMargin k a := (frameTransverseMargin_eq_paper k a).symm
  have hμpos : 0 < μ := by
    rw [hμeq]
    exact Paper11.frameTransverseMargin_pos hn_pos hk a ha_lt
  have hmargin (V : Fin (2 * c * n₀) → Fin k → ℝ) (ht : IsTangent y V)
      (ho : Paper11.normalToOrbit y V) : 2 * hessForm (Qa y a) y V ≤ -μ * nrm2 V := by
    rw [hμeq, nrm2_eq_ipField]
    linarith [Paper11.moment_frame_transverse_bound y hfr hthird hfourth hn_pos hk a ha1 V ht ho]
  set d := if c = 1 then 0 else min ((a - 1) / 2) (μ / 4) with hddef
  have hd0 : 0 ≤ d := by
    rw [hddef]
    split
    · exact le_rfl
    · exact le_min (by linarith) (by linarith)
  have hd_half_a1 : d ≤ (a - 1) / 2 := by
    rw [hddef]
    split
    · linarith
    · exact min_le_left _ _
  have hd_lt_a1 : d < a - 1 := by linarith
  have hd_quarter_μ : d ≤ μ / 4 := by
    rw [hddef]
    split
    · linarith
    · exact min_le_right _ _
  have hd_small : 2 * d < μ := by linarith
  -- the components
  have hmax : Paper11.strictMaximum (Qeps y a d u) y := by
    rw [Qeps_eq_add_smul]
    exact strictMaximum_of_contractive_perturbation hQsym hfr.unit hs hB hcontract hmargin
      hd0 hd_small
  have hpsd : (Qeps y a d u).PosSemidef :=
    Qeps_posSemidef hfr a d ha_pos hd0 hn_pos u
  have hdpos (hc1 : c ≠ 1) : 0 < d := by
    rw [hddef, if_neg hc1]
    exact lt_min (by linarith) (by linarith)
  have hrank : (Qeps y a d u).rank = k + c := by
    by_cases hc1 : c = 1
    · have hd1 : d = 0 := by simp [hddef, hc1]
      rw [Qeps_eq_add_smul, hd1, zero_smul, add_zero, Qa_rank y hfr a ha_pos hn_pos hk0]
      omega
    · rw [Qeps_rank hfr a d ha_pos (hdpos hc1) hn_pos hk0 u hu_orth hue huy']
      omega
  have hFval := Fval_Qeps y hfr a d hk0 hn_pos u huy'
  have hsdp := Qeps_sdp hfr a d ha1.le hd0 hd_lt_a1.le hn_pos hk0 u hu_orth hue
  have hnR : (0 : ℝ) < ((2 * c * n₀ : ℕ) : ℝ) := by exact_mod_cast hn_pos
  have hlt : Fval (Qeps y a d u) y < Paper11.valSDP (Qeps y a d u) := by
    rw [valSDP_eq_sdp, hsdp, hFval]
    nlinarith
  have hfrob : frobSq (Qeps y a d u) (allOnes (2 * c * n₀))
      = Paper11.valSDP (Qeps y a d u) := by
    rw [valSDP_eq_sdp, hsdp, frobSq_Qeps_allOnes hfr a d u hue hn_pos]
  have huniq : ∀ z, Elliptope z → frobSq (Qeps y a d u) z = Paper11.valSDP (Qeps y a d u) →
      z = allOnes (2 * c * n₀) := by
    intro z hz hzv
    rw [valSDP_eq_sdp, hsdp] at hzv
    exact Qeps_unique hfr a d ha1 hd0 hd_lt_a1 hn_pos hk0 u hu_orth hue z hz hzv
  have hnrank : k + c ≤ 2 * c * n₀ := by
    simpa only [hrank, Fintype.card_fin] using (Qeps y a d u).rank_le_card_width
  have hmul : Qeps y a d u * (show Paper11.Mat (2 * c * n₀) k from y) = y := by
    ext i p
    exact Qeps_mul y hfr a d hk0 hn_pos u huy' i p
  have hdval (i : Fin (2 * c * n₀)) : dval (Qeps y a d u) y i = 1 :=
    dval_Qeps y hfr a d hk0 hn_pos u huy' i
  have hD : Dmat (Qeps y a d u) y = 1 := by
    rw [Dmat, funext hdval, Matrix.diagonal_one]
  have hstat : Paper11.stationary (Qeps y a d u) y := by
    intro i p
    rw [hdval i, one_mul]
    exact Qeps_mul y hfr a d hk0 hn_pos u huy' i p
  let p0 : Fin k := ⟨0, hk0⟩
  let z : Paper11.Mat (2 * c * n₀) k := fun _ p => if p = p0 then 1 else 0
  have hz : UnitRows z := by
    intro i
    simp [z, ite_pow]
  have hzgram : gram z = allOnes (2 * c * n₀) := by
    ext i j
    simp [gram, z, allOnes, mul_ite]
  have hzval : Fval (Qeps y a d u) z = Paper11.valSDP (Qeps y a d u) := by
    change frobSq (Qeps y a d u) (gram z) = _
    rwa [hzgram]
  have hdadmissible : if c = 1 then d = 0 else
      0 < d ∧ d < min (a - 1) (Paper11.frameTransverseMargin k a / 2) := by
    split
    · rename_i hc1
      simp [hddef, hc1]
    · rename_i hc1
      exact ⟨hdpos hc1, lt_min hd_lt_a1 (by rw [← hμeq]; linarith)⟩
  refine ⟨d, hdadmissible, hnrank, hpsd, hrank, hfr.unit, hstat, hmul,
    hD, hFval, hsdp, (valCut_eq_valSDP_of_allOnes hfrob).trans hsdp,
    allOnes_elliptope _, hfrob, huniq, hmax, ⟨z, hz, hzval ▸ hlt⟩, ?_⟩
  rw [valSDP_eq_sdp, hsdp, hFval]
  have hNR : ((2 * c * n₀ : ℕ) : ℝ) ≠ 0 := hnR.ne'
  field_simp

/-- Theorem 6.1: for each prescribed `a`, the witnesses satisfy all five paper conclusions. -/
theorem highrank_full (k c : ℕ) (hk : 2 ≤ k) (hc : 1 ≤ c) (a : ℝ)
    (ha1 : 1 < a) (ha_lt : a < (k : ℝ) / ((k : ℝ) - 1)) :
    ∃ (n : ℕ) (q : Paper11.Mat n n) (y : Paper11.Mat n k), highrankWitness c a q y := by
  obtain ⟨n, y, u, h⟩ := highrank_family k c hk hc
  obtain ⟨ε, _, hε⟩ := h a ha1 ha_lt
  exact ⟨n, Qeps y a ε u, y, hε⟩

/-- Rank-one witness form used by earlier clients of the construction. -/
theorem highrank_for_a (k c : ℕ) (hk : 2 ≤ k) (hc : 1 ≤ c) (a : ℝ)
    (ha1 : 1 < a) (ha_lt : a < (k : ℝ) / ((k : ℝ) - 1)) :
    ∃ (n : ℕ) (q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ)
      (x : Matrix (Fin n) (Fin n) ℝ),
      0 < n ∧ q.PosSemidef ∧ q.rank = k + c ∧ Paper11.strictMaximum q y ∧
      Fval q y < Paper11.valSDP q ∧
      x.rank = 1 ∧ Elliptope x ∧ frobSq q x = Paper11.valSDP q ∧
      (∀ z, Elliptope z → frobSq q z = Paper11.valSDP q → z = x) ∧
      Fval q y / Paper11.valSDP q = 1 / a := by
  obtain ⟨n, q, y, hn, hq, hr, _, _, _, _, hval, hsdp, _, hx, hxval, huniq, hmax, _, hratio⟩ :=
    highrank_full k c hk hc a ha1 ha_lt
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hgap : Fval q y < Paper11.valSDP q := by
    rw [hval, hsdp]
    nlinarith [mul_pos (sub_pos.mpr ha1) hnR]
  exact ⟨n, q, y, allOnes n, hn0, hq, hr, hmax, hgap, allOnes_rank hn0, hx, hxval, huniq, hratio⟩

/-- Arbitrarily close higher-rank examples, in the original witness format. -/
theorem sharpRanks_proof : Paper11.sharpRanks := by
  intro k c hk hc ε hε
  obtain ⟨a, ha, ha', hnear⟩ := (Theorem45_infimum hk).2 ε hε
  obtain ⟨n, q, y, x, hn, hq, hr, hmax, hgap, hxr, hx, hxval, huniq, hratio⟩ :=
    highrank_for_a k c hk hc a ha ha'
  refine ⟨n, q, y, x, hn, hq, hr, hmax, hgap, hxr, hx, hxval, huniq, ?_⟩
  rw [hratio]
  exact abs_lt.mpr ⟨by linarith [(Theorem45_infimum hk).1 a ha ha'], by linarith⟩

private theorem localMaximum_ratio_lower {q : Paper11.Mat n n} {y : Paper11.Mat n k}
    (hk : 2 ≤ k) (hq : q.PosSemidef) (hq0 : q ≠ 0) (hy : Paper11.localMaximum q y) :
    ((k : ℝ) - 1) / k ≤ Fval q y / Paper11.valSDP q := by
  classical
  have hsym (i j : Fin n) : q i j = q j i := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      (congrFun (congrFun hq.isHermitian j) i)
  have hcurv := (Paper11.localMaximum_secondOrder q hsym y hy).2
  have hi : Elliptope (1 : Paper11.Mat n n) := ⟨Matrix.PosSemidef.one, by simp⟩
  have htr : frobSq q 1 = q.trace := by
    simp [frobSq, Matrix.trace, Matrix.diag, Matrix.one_apply, mul_ite]
  have htrle : q.trace ≤ Paper11.valSDP q :=
    le_csSup (feasible_bounded q) ⟨1, hi, htr.symm⟩
  have htrpos : 0 < q.trace :=
    lt_of_le_of_ne hq.trace_nonneg (fun h => hq0 (hq.trace_eq_zero_iff.mp h.symm))
  have hbound := curvature_bound hq hy.1 (show (0 : ℝ) ≤ 0 by rfl) hk hcurv
  apply (le_div_iff₀ (htrpos.trans_le htrle)).mpr
  rw [valSDP_eq_sdp]
  simpa only [mul_zero, zero_div, sub_zero] using hbound

/-- Theorem 6.2: the infimum over all strict nonglobal local maxima at cost rank `k+c`. -/
theorem strictMaximum_ratio_infimum (k c : ℕ) (hk : 2 ≤ k) (hc : 1 ≤ c) :
    let ratios : Set ℝ := {r | ∃ (n : ℕ) (q : Paper11.Mat n n) (y : Paper11.Mat n k),
      0 < n ∧ q.PosSemidef ∧ q ≠ 0 ∧ q.rank = k + c ∧ Paper11.strictMaximum q y ∧
      (∃ z : Paper11.Mat n k, UnitRows z ∧ Fval q y < Fval q z) ∧
      r = Fval q y / Paper11.valSDP q}
    sInf ratios = ((k : ℝ) - 1) / k := by
  classical
  intro ratios
  have hclose (b : ℝ) (hb : ((k : ℝ) - 1) / k < b) : ∃ r ∈ ratios, r < b := by
    obtain ⟨a, ha, ha', hnear⟩ :=
      (Theorem45_infimum hk).2 (b - ((k : ℝ) - 1) / k) (sub_pos.mpr hb)
    obtain ⟨n, q, y, hnrank, hq, hr, _, _, _, _, _, _, _, _, _, _, hm, hnonglobal, hratio⟩ :=
      highrank_full k c hk hc a ha ha'
    have hq0 : q ≠ 0 := by
      intro h
      rw [h, Matrix.rank_zero] at hr
      omega
    refine ⟨_, ⟨n, q, y, by omega, hq, hq0, hr, hm, hnonglobal, rfl⟩, ?_⟩
    rw [hratio]
    linarith
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨r, hr, _⟩ := hclose (((k : ℝ) - 1) / k + 1) (by linarith)
    exact ⟨r, hr⟩
  · rintro _ ⟨n, q, y, _, hq, hq0, _, hm, _, rfl⟩
    exact localMaximum_ratio_lower hk hq hq0 hm.1
  · exact hclose

/-- The sharp ratio can be approached with a fixed row count, frame and projection. -/
theorem fixed_frame_ratio_approximation (k c : ℕ) (hk : 2 ≤ k) (hc : 1 ≤ c) :
    ∃ (n : ℕ) (y : Paper11.Mat n k) (u : Fin (c - 1) → Fin n → ℝ),
      ∀ δ : ℝ, 0 < δ → ∃ (a ε : ℝ), highrankWitness c a (Qeps y a ε u) y ∧
        Fval (Qeps y a ε u) y / Paper11.valSDP (Qeps y a ε u) < ((k : ℝ) - 1) / k + δ := by
  obtain ⟨n, y, u, h⟩ := highrank_family k c hk hc
  refine ⟨n, y, u, ?_⟩
  intro δ hδ
  obtain ⟨a, ha, ha', hnear⟩ := (Theorem45_infimum hk).2 δ hδ
  obtain ⟨ε, _, hw⟩ := h a ha ha'
  refine ⟨a, ε, hw, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr⟩ := hw
  rw [hr]
  exact hnear

end SDPFormal.Audit11
