import Audit11.Geometry.OrbitAlignment
import Audit11.Geometry.FrameValue
import Audit11.Foundation.Rank
import Audit11.Geometry.Sharp
import Audit11.Foundation.SingleRow

/-!
Module `Audit11.Geometry.StrictOrbitMaximum`: Strict maxima modulo the orbit.

See `Audit11/Geometry/README.md` for the group layout.
-/

open Finset SDPFormal
open scoped Matrix.Norms.Elementwise

noncomputable section
namespace Paper11

variable {n k : ℕ}

private abbrev Field (n k : ℕ) := Fin n → Fin k → ℝ

private def energyF (v : Field n k) : ℝ := ∑ i, ∑ p, (v i p)^2

private def defect (y v : Field n k) : ℝ := ∑ i, |∑ p, y i p * v i p|

def normalToOrbit (y v : Fin n → Fin k → ℝ) : Prop :=
  ∀ a : Mat k k, (∀ i j, a j i = -a i j) → ipField v (rField y a) = 0

private theorem energyF_eq (v : Field n k) : energyF v = ipField v v := by
  simp [energyF, ipField, ipVec, pow_two]

private theorem energyF_nonneg (v : Field n k) : 0 ≤ energyF v := by
  unfold energyF
  positivity

private theorem energyF_smul (c : ℝ) (v : Field n k) :
    energyF (c • v) = c^2 * energyF v := by
  simp [energyF, Pi.smul_apply, mul_pow, Finset.mul_sum]

private theorem hessForm_smul (q : Mat n n) (y v : Field n k) (c : ℝ) :
    hessForm q y (c • v) = c^2 * hessForm q y v := by
  have h (i : Fin n) (p : Fin k) :
      (c * v i p) * (∑ j, q i j * (c * v j p)) = c^2 * (v i p * ∑ j, q i j * v j p) := by
    rw [show (∑ j, q i j * (c * v j p)) = c * ∑ j, q i j * v j p by
      simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    ring
  simp only [hessForm, Pi.smul_apply, smul_eq_mul, h, ← Finset.mul_sum, mul_pow]
  have hh : (∑ i, dval q y i * (c ^ 2 * ∑ p, v i p ^ 2)) =
      c ^ 2 * ∑ i, dval q y i * ∑ p, v i p ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hh]
  ring

private theorem chord_radial (y z : Field n k) (hy : UnitRows y) (hz : UnitRows z) (i : Fin n) :
    ∑ p, y i p * (z i p - y i p) = -(∑ p, (z i p - y i p)^2) / 2 := by
  have h (p : Fin k) : (z i p)^2 = (y i p)^2 +
      2 * (y i p * (z i p - y i p)) + (z i p - y i p)^2 := by ring
  have hrow := hz i
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hy i] at hrow
  linarith

private theorem defect_normalized_chord (y z : Field n k) (hy : UnitRows y) (hz : UnitRows z)
    (c : ℝ) (hc : 0 ≤ c) : defect y (c • (z - y)) = c * energyF (z - y) / 2 := by
  simp only [defect, energyF, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn : 0 ≤ ∑ p, (z i p - y i p)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [show (∑ p, y i p * (c * (z i p - y i p))) =
      c * ∑ p, y i p * (z i p - y i p) by
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring,
    chord_radial y z hy hz, abs_mul, abs_of_nonneg hc, abs_div, abs_neg,
    abs_of_nonneg hn, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem energyF_one_isCompact : IsCompact {v : Field n k | energyF v = 1} := by
  have he : Continuous (energyF : Field n k → ℝ) := by unfold energyF; fun_prop
  have hc : IsClosed {v : Field n k | energyF v = 1} := isClosed_eq he continuous_const
  apply (isCompact_univ_pi fun _ : Fin n =>
    isCompact_univ_pi fun _ : Fin k => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset hc
  intro v (hv : energyF v = 1)
  refine Set.mem_pi.mpr fun i _ => Set.mem_pi.mpr fun p _ => ?_
  have hp : (v i p)^2 ≤ ∑ j, (v i j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v i j)) (Finset.mem_univ p)
  have hi : (∑ j, (v i j)^2) ≤ energyF v :=
    Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun l _ => sq_nonneg (v j l)) (Finset.mem_univ i)
  rw [hv] at hi
  exact ⟨by nlinarith, by nlinarith⟩

private theorem normalizedBad_isCompact (q : Mat n n) (y : Field n k) :
    IsCompact {v : Field n k | energyF v = 1 ∧ normalToOrbit y v ∧ 0 ≤ hessForm q y v} := by
  have hh : Continuous (hessForm q y) := by unfold hessForm; fun_prop
  have horth : IsClosed {v : Field n k | normalToOrbit y v} := by
    have h (a : Mat k k) : Continuous (fun v : Field n k => ipField v (rField y a)) := by
      unfold ipField ipVec
      fun_prop
    have eq : {v : Field n k | normalToOrbit y v} =
        ⋂ a : Mat k k, ⋂ _ : (∀ i j, a j i = -a i j), {v | ipField v (rField y a) = 0} := by
      ext v
      simp [normalToOrbit]
    rw [eq]
    exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_eq (h a) continuous_const
  exact energyF_one_isCompact.inter_right (horth.inter (isClosed_le continuous_const hh))

private theorem exists_defect_lower_bound (q : Mat n n) (y : Field n k)
    (hneg : ∀ v : Field n k, IsTangent y v → normalToOrbit y v → v ≠ 0 → hessForm q y v < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Field n k, energyF v = 1 → normalToOrbit y v →
      0 ≤ hessForm q y v → δ ≤ defect y v := by
  let S := {v : Field n k | energyF v = 1 ∧ normalToOrbit y v ∧ 0 ≤ hessForm q y v}
  by_cases hs : S.Nonempty
  · have hcont : Continuous (defect y) := by unfold defect; fun_prop
    obtain ⟨v, hv, hmin⟩ := (normalizedBad_isCompact q y).exists_isMinOn hs hcont.continuousOn
    have hpos : 0 < defect y v := by
      obtain ⟨he, hn, hh⟩ := hv
      have hne : v ≠ 0 := by
        intro h; rw [h] at he; simp [energyF] at he
      by_contra! hnonpos
      have ht : IsTangent y v := by
        intro i
        have hi : |∑ p, y i p * v i p| ≤ defect y v :=
          Finset.single_le_sum (fun j _ => abs_nonneg (∑ p, y j p * v j p)) (Finset.mem_univ i)
        exact abs_eq_zero.mp (le_antisymm (hi.trans hnonpos) (abs_nonneg _))
      exact (not_lt_of_ge hh) (hneg v ht hn hne)
    exact ⟨defect y v, hpos, fun w he hn hh => hmin (show w ∈ S from ⟨he, hn, hh⟩)⟩
  · exact ⟨1, one_pos, fun v he hn hh => (hs ⟨v, he, hn, hh⟩).elim⟩

/-- Negative transverse Hessian for an invariant quadratic objective implies strictness modulo
    the orbit, using exact alignment and the second-order size of a feasible chord's normal part. -/
theorem strictMaximum_of_transverse_neg (q : Mat n n) (y : Mat n k)
    (hq : ∀ i j, q i j = q j i) (hy : UnitRows y) (hs : stationary q y)
    (hneg : ∀ v : Field n k, IsTangent y v → normalToOrbit y v → v ≠ 0 → hessForm q y v < 0) :
    strictMaximum q y := by
  obtain ⟨δ, hδ, hlower⟩ := exists_defect_lower_bound q y hneg
  have hf : Continuous (fun x : Mat n k => energyF (fun i p => x i p - y i p)) := by
    unfold energyF
    fun_prop
  have ho : IsOpen {x : Mat n k | energyF (fun i p => x i p - y i p) < (2*δ)^2} :=
    isOpen_lt hf continuous_const
  have hym : y ∈ {x : Mat n k | energyF (fun i p => x i p - y i p) < (2*δ)^2} := by
    simp [energyF]
    positivity
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho y hym
  have hnear (x : Mat n k) (hx : UnitRows x) (hn : dist x y < ε) (hg : Fval q y ≤ Fval q x) :
      Fval q x = Fval q y ∧ orbit y x := by
    obtain ⟨o, ho, hp, halign⟩ := exists_orthogonal_alignment y x
    let z : Mat n k := x * o
    let u : Field n k := fun i p => z i p - y i p
    have hz : UnitRows z := unitRows_mul_orthogonal x hx o ho
    have hfval : Fval q z = Fval q x := by simp only [Fval, z, gram_mul_orthogonal x o ho]
    have he (w : Mat n k) (hw : UnitRows w) :
        energyF (fun i p => w i p - y i p) = 2*n - 2*ipField y w := by
      have hpt (i : Fin n) (p : Fin k) : (w i p - y i p)^2 =
          (w i p)^2 + (y i p)^2 - 2 * (y i p * w i p) := by ring
      have hw' (i : Fin n) : ∑ p, (w i p)^2 = 1 := hw i
      have hy' (i : Fin n) : ∑ p, (y i p)^2 = 1 := hy i
      simp only [energyF, ipField, ipVec, hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw', hy', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hsmall : energyF u < (2*δ)^2 := by
      have hh := hball hn
      change energyF (fun i p => x i p - y i p) < (2*δ)^2 at hh
      rw [he x hx] at hh
      change energyF (fun i p => z i p - y i p) < _
      rw [he z hz]
      linarith
    have hbad : 0 ≤ hessForm q y u := by
      rw [← stationary_gap_eq q hq y z hy hz hs, hfval]
      exact sub_nonneg.mpr hg
    have hu : u = 0 := by
      by_contra hne
      let r := Real.sqrt (energyF u)
      have henergy : energyF u ≠ 0 := by simpa [energyF_eq, ipField_self_eq_zero] using hne
      have hr : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (energyF_nonneg u) henergy.symm)
      have hr2 : r^2 = energyF u := Real.sq_sqrt (energyF_nonneg u)
      let v := r⁻¹ • u
      have hv1 : energyF v = 1 := by
        rw [energyF_smul, ← hr2]; field_simp [hr.ne']
      have hv2 : normalToOrbit y v := by
        intro a ha
        rw [ipField_smul_left]
        have hh : ipField u (rField y a) = 0 := halign a ha
        rw [hh, mul_zero]
      have hv3 : 0 ≤ hessForm q y v := by
        simpa only [v, hessForm_smul q (fun i p => y i p) u r⁻¹] using
          (mul_nonneg (sq_nonneg r⁻¹) hbad)
      have hd := hlower v hv1 hv2 hv3
      have hde : defect y v = r/2 := by
        have hh := defect_normalized_chord y z hy hz r⁻¹ (inv_nonneg.mpr hr.le)
        change defect y v = r⁻¹ * energyF u / 2 at hh
        rw [hh, ← hr2]
        field_simp [hr.ne']
      rw [hde] at hd
      nlinarith
    have hzy : z = y := by
      ext i p
      exact sub_eq_zero.mp (congrFun (congrFun hu i) p)
    refine ⟨hfval.symm.trans (congrArg (Fval q) hzy), o.transpose, ?_, ?_⟩
    · rw [Matrix.transpose_transpose]
      exact mul_eq_one_comm.mp ho
    · rw [← hzy, show z = x*o from rfl, Matrix.mul_assoc, mul_eq_one_comm.mp ho, Matrix.mul_one]
  exact ⟨⟨hy, ε, hε, fun x hx hn => le_of_not_gt fun hg =>
    (ne_of_gt hg) (hnear x hx hn hg.le).1⟩, ε, hε,
    fun x hx hn he => (hnear x hx hn he.ge).2⟩

private theorem Qa_entry_symm (y : Mat n k) (a : ℝ) (i j : Fin n) : Qa y a i j = Qa y a j i := by
  simp only [Qa, gram]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem stationary_Qa (y : Mat n k) (hf : Frame y) (hn : 0 < n) (hk : 0 < k) (a : ℝ) :
    stationary (Qa y a) y := by
  intro i p
  rw [dval_Qa y hf a hk hn i, one_mul]
  exact Qa_mul y hf a hk hn i p

/-- The original moment-frame strict local maximum in the relative product-of-spheres topology. -/
theorem moment_frame_strict_maximum (y : Mat n k) (hf : Frame y) (h3 : ThirdMoment y)
    (h4 : FourthMoment y) (hn : 0 < n) (hk : 2 ≤ k) (a : ℝ) (ha : 1 < a)
    (ha' : a < (k : ℝ) / ((k : ℝ) - 1)) : strictMaximum (Qa y a) y := by
  have hk' : 0 < k := by omega
  apply strictMaximum_of_transverse_neg _ y (Qa_entry_symm y a) hf.unit (stationary_Qa y hf hn hk' a)
  intro v ht horth hv
  rw [SDPFormal.Audit11.frame_hessian hf a hn hk' ht]
  apply Theorem45_strict_neg y hf h3 h4 v a hn hk ha ha' ht
  rintro ⟨b, hb, h⟩
  have hz : ipField v v = 0 := by conv_lhs => arg 2; rw [h]
                                  exact horth b hb
  exact hv ((ipField_self_eq_zero v).mp hz)

theorem moment_frame_sharpness : frameSharpness := by
  intro n k hn hk y ⟨hf, h3, h4⟩
  have hk' : 0 < k := by omega
  constructor
  · intro a ha ha'
    have hratio := Theorem45_ratio y hf a hn hk' ha
    have hcut : valCut (Qa y a) = valSDP (Qa y a) := by
      exact (SDPFormal.Audit11.binary_frame y hf a ha.le hk' hn).trans
        (sdp_Qa y hf a ha.le hk' hn).symm
    refine ⟨moment_frame_strict_maximum y hf h3 h4 hn hk a ha ha', ?_, hratio⟩
    rw [hcut]
    exact hratio
  · intro τ hτ
    change stationary (Qa y (tauCost k τ)) y ∧ _ ∧ _
    obtain ⟨hupper, v, htan, hv, heq⟩ := Theorem45_lambda_max y hf h3 h4 hn hk τ hτ
    refine ⟨stationary_Qa y hf hn hk' _, ⟨?_, ?_⟩, Theorem45_value_equality y hf h3 h4 hn hk τ hτ⟩
    · intro w hw
      rw [SDPFormal.Audit11.frame_hessian hf _ hn hk' hw]
      change ipField w (Lop y w (tauCost k τ)) ≤ τ / 2 * energyF w
      simpa only [← energyF_eq] using hupper w hw
    · intro b (hb : TauConcave (Qa y (tauCost k τ)) y b)
      have hh := hb v htan
      rw [SDPFormal.Audit11.frame_hessian hf _ hn hk' htan, heq, ← energyF_eq] at hh
      have hp : 0 < energyF v := by
        refine lt_of_le_of_ne (energyF_nonneg v) ?_
        exact fun h => hv ((ipField_self_eq_zero v).mp ((energyF_eq v).symm.trans h.symm))
      exact (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mp
        (le_of_mul_le_mul_right hh hp)

/-- The entire class of suboptimal local maxima at cost rank `k+1` has the
    sharp infimum, with either the sign optimum or the SDP as denominator. -/
theorem local_maximum_ratio_infimum (k : ℕ) (hk : 2 ≤ k) (useCut : Bool) :
    let benchmark := fun {n : ℕ} (q : Mat n n) => if useCut then valCut q else valSDP q
    IsGLB {r : ℝ | ∃ (n : ℕ) (q : Mat n n) (y : Mat n k), 0 < n ∧
      q.PosSemidef ∧ q.rank = k + 1 ∧ localMaximum q y ∧
      (∃ z : Mat n k, UnitRows z ∧ Fval q y < Fval q z) ∧
      0 < benchmark q ∧ r = Fval q y / benchmark q} (((k : ℝ) - 1) / k) := by
  classical
  intro benchmark
  have hk' : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk'
  have hc : 0 ≤ ((k : ℝ) - 1) / k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    positivity
  constructor
  · rintro _ ⟨n, q, y, _, hq, _, hm, _, hpos, rfl⟩
    have hsym (i j : Fin n) : q i j = q j i := by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using
        (congrFun (congrFun hq.isHermitian j) i)
    have ht := (localMaximum_secondOrder q hsym y hm).2
    have hbound := SDPFormal.Audit11.curvature_bound hq hm.1 (le_refl (0:ℝ)) hk ht
    change ((k : ℝ) - 1) / k * valSDP q - n * 0 / 2 ≤ Fval q y at hbound
    have hbench : benchmark q ≤ valSDP q := by
      cases useCut
      · exact le_rfl
      · exact SDPFormal.Audit11.binary_le_sdp q
    apply (le_div_iff₀ hpos).mpr
    exact (mul_le_mul_of_nonneg_left hbench hc).trans (by simpa using hbound)
  · intro b hb
    by_contra! hgt
    have hε := sub_pos.mpr hgt
    obtain ⟨a, ha, ha', hratio⟩ := (Theorem45_infimum hk).2 (b - (((k : ℝ) - 1) / k)) hε
    obtain ⟨n, y, hn, hu, hm, hd, h3, h4⟩ := exists_moment_frames k hk
    have hn' : 0 < n := by rw [hn]; positivity
    have hf := Frame_of_moment y hu hm hd
    have hq : (Qa y a).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext i j
        exact Qa_entry_symm y a j i
      · simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using
          Qa_psd y a (by linarith) hn' v
    obtain ⟨hmax, hcut, hsdp⟩ := (moment_frame_sharpness n k hn' hk y ⟨hf, h3, h4⟩).1 a ha ha'
    have hs : valSDP (Qa y a) = a * n := sdp_Qa y hf a ha.le hk' hn'
    have hb' : benchmark (Qa y a) = a * n := by
      cases useCut
      · exact hs
      · exact SDPFormal.Audit11.binary_frame y hf a ha.le hk' hn'
    have hdiv : Fval (Qa y a) y / benchmark (Qa y a) = 1 / a := by
      cases useCut
      · exact hsdp
      · exact hcut
    have hval : ∃ z : Mat n k, UnitRows z ∧ Fval (Qa y a) y < Fval (Qa y a) z :=
      Qa_nonglobal y hf a hn' hk' ha
    have hmem : 1 / a ∈ {r : ℝ | ∃ (n : ℕ) (q : Mat n n) (y : Mat n k), 0 < n ∧
        q.PosSemidef ∧ q.rank = k + 1 ∧ localMaximum q y ∧
        (∃ z : Mat n k, UnitRows z ∧ Fval q y < Fval q z) ∧
        0 < benchmark q ∧ r = Fval q y / benchmark q} := by
      exact ⟨n, Qa y a, y, hn', hq, Qa_rank y hf a (by linarith) hn' hk', hmax.1, hval,
        by rw [hb']; positivity, hdiv.symm⟩
    linarith [hb hmem]

/-- The smallest of the three magnitudes of the negative full-Hessian blocks. -/
def frameTransverseMargin (k : ℕ) (a : ℝ) : ℝ := 2 * min (-lamC a k) (min (-lamA k) 1)

theorem frameTransverseMargin_pos (hn : 0 < n) (hk : 2 ≤ k)
    (a : ℝ) (ha : a < (k : ℝ) / ((k : ℝ) - 1)) : 0 < frameTransverseMargin k a := by
  exact mul_pos (by norm_num) (lt_min (neg_pos.mpr (lamC_neg a hn hk ha))
    (lt_min (neg_pos.mpr (lamA_neg hk)) one_pos))

theorem moment_frame_transverse_bound (y : Mat n k) (hf : Frame y) (h3 : ThirdMoment y)
    (h4 : FourthMoment y) (hn : 0 < n) (hk : 2 ≤ k) (a : ℝ) (ha : 1 < a)
    (v : Fin n → Fin k → ℝ) (ht : IsTangent y v) (horth : normalToOrbit y v) :
    hessForm (Qa y a) y v ≤ -(frameTransverseMargin k a / 2) * ipField v v := by
  let c := cField y (decB y v)
  let b := aField y (decAs y v)
  let r := rField y (decKs y v)
  let z := decZ y v
  have hr : ipField r r = 0 := by
    have h := horth (decKs y v) (decKs_skew y v)
    change ipField v r = 0 at h
    have hh : v = (c + b + r) + z := (dec_add_eq y v).symm
    rw [hh] at h
    simp only [ipField_add_left] at h
    have hcr : ipField c r = 0 := C_orth_R y hf _ _ (decKs_skew y v)
    have hbr : ipField b r = 0 := (ipField_comm b r).trans
      (R_orth_A y hf _ _ (decKs_skew y v) (decAs_sym y v))
    have hzr : ipField z r = 0 := decZ_orth_rField y hf h3 h4 v hn hk ht _
    simpa only [zero_add, add_zero, hcr, hbr, hzr] using h
  have hnorm := ipField_dec_decomposition y hf h3 h4 v hn hk ht
  change ipField v v = ipField c c + ipField b b + ipField r r + ipField z z at hnorm
  rw [hr, add_zero] at hnorm
  have hquad := Lop_quad_decomposition y hf h3 h4 v a hn hk (by linarith) ht
  change ipField v (Lop y v a) = lamC a k * ipField c c + lamA k * ipField b b - ipField z z at hquad
  rw [SDPFormal.Audit11.frame_hessian hf a hn (by omega) ht, hquad, hnorm]
  let m := min (-lamC a k) (min (-lamA k) 1)
  have hc : lamC a k ≤ -m := by simpa using neg_le_neg (min_le_left (-lamC a k) (min (-lamA k) 1))
  have hb : lamA k ≤ -m := by
    have hh : m ≤ -lamA k := (min_le_right _ _).trans (min_le_left _ _)
    simpa using neg_le_neg hh
  have hz : -1 ≤ -m := neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))
  change _ ≤ -(2*m/2) * (ipField c c + ipField b b + ipField z z)
  linarith [mul_le_mul_of_nonneg_right hc (ipField_self_nonneg c),
    mul_le_mul_of_nonneg_right hb (ipField_self_nonneg b),
    mul_le_mul_of_nonneg_right hz (ipField_self_nonneg z)]

private theorem dval_cost_add_scaled (q b : Mat n n) (y : Fin n → Fin k → ℝ) (ε : ℝ) (i : Fin n) :
    dval (q + ε • b) y i = dval q y i + ε * dval b y i := by
  simp only [dval, QYrow, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem hessForm_cost_add_scaled (q b : Mat n n) (y v : Fin n → Fin k → ℝ) (ε : ℝ) :
    hessForm (q + ε • b) y v = hessForm q y v + ε * hessForm b y v := by
  have h (i : Fin n) (p : Fin k) :
      (∑ j, (q + ε • b) i j * v j p) = (∑ j, q i j * v j p) + ε * ∑ j, b i j * v j p := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hv (i : Fin n) (p : Fin k) : v i p * (ε * ∑ j, b i j * v j p) =
      ε * (v i p * ∑ j, b i j * v j p) := by ring
  simp only [hessForm, h, dval_cost_add_scaled, mul_add, hv, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The stability implication of §6.1. `β` may be any nonnegative full-tangent upper bound
    for the half-Hessian perturbation. In particular its least Rayleigh bound suffices. -/
theorem moment_frame_perturbation_strict (y : Mat n k) (hf : Frame y) (h3 : ThirdMoment y)
    (h4 : FourthMoment y) (hn : 0 < n) (hk : 2 ≤ k) (a : ℝ) (ha : 1 < a)
    (b : Mat n n) (hbs : ∀ i j, b i j = b j i) (hby : b * y = 0)
    (ε β : ℝ) (he : 0 ≤ ε) (hmargin : 2*ε*β < frameTransverseMargin k a)
    (hβ : ∀ v : Fin n → Fin k → ℝ, IsTangent y v → hessForm b y v ≤ β * ipField v v) :
    strictMaximum (Qa y a + ε • b) y := by
  have hk' : 0 < k := by omega
  have hzero (i : Fin n) (p : Fin k) : QYrow b y i p = 0 := congrFun (congrFun hby i) p
  have hd (i : Fin n) : dval b y i = 0 := by simp [dval, hzero]
  refine strictMaximum_of_transverse_neg _ y ?_ hf.unit ?_ ?_
  · intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Qa_entry_symm y a i j, hbs i j]
  · intro i p
    have hrow : QYrow (Qa y a + ε • b) y i p = QYrow (Qa y a) y i p + ε * QYrow b y i p := by
      simp only [QYrow, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hrow, dval_cost_add_scaled (Qa y a) b (fun i p => y i p), hd, hzero, mul_zero, add_zero]
    simpa using stationary_Qa y hf hn hk' a i p
  · intro v hv horth hvne
    rw [hessForm_cost_add_scaled (Qa y a) b (fun i p => y i p) v ε]
    have hbase := moment_frame_transverse_bound y hf h3 h4 hn hk a ha v hv horth
    have hbnd := mul_le_mul_of_nonneg_left (hβ v hv) he
    have hnorm : 0 < ipField v v := lt_of_le_of_ne (ipField_self_nonneg v)
      (fun hh => hvne ((ipField_self_eq_zero v).mp hh.symm))
    linarith [mul_neg_of_neg_of_pos (show ε * β - frameTransverseMargin k a / 2 < 0 by linarith) hnorm]

/-- The Rayleigh constant in §6.1 is strictly positive and attained for every nonzero
    positive semidefinite perturbation annihilating the factor. -/
theorem perturbation_rayleigh_max (y : Mat n k) (hy : UnitRows y) (hk : 2 ≤ k)
    (b : Mat n n) (hb : b.PosSemidef) (hbne : b ≠ 0) (hby : b * y = 0) :
    ∃ β : ℝ, 0 < β ∧
      (∀ v : Fin n → Fin k → ℝ, IsTangent y v → hessForm b y v ≤ β * ipField v v) ∧
      (∃ v : Fin n → Fin k → ℝ, IsTangent y v ∧ ipField v v = 1 ∧ hessForm b y v = β) := by
  let S := {v : Field n k | energyF v = 1 ∧ IsTangent y v}
  have hnorm (v : Field n k) (ht : IsTangent y v) (hne : v ≠ 0) :
      ∃ w ∈ S, hessForm b y w = (energyF v)⁻¹ * hessForm b y v := by
    have hp : 0 < energyF v := lt_of_le_of_ne (energyF_nonneg v) (fun h =>
      hne ((ipField_self_eq_zero v).mp ((energyF_eq v).symm.trans h.symm)))
    let c := (Real.sqrt (energyF v))⁻¹
    have hc : c^2 = (energyF v)⁻¹ := by simp [c, inv_pow, Real.sq_sqrt hp.le]
    refine ⟨c • v, ⟨?_, ?_⟩, ?_⟩
    · rw [energyF_smul, hc, inv_mul_cancel₀ hp.ne']
    · intro i
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, ht i, mul_zero]
    · simpa only [hc] using hessForm_smul b (fun i p => y i p) v c
  have hpos : ∃ v : Field n k, IsTangent y v ∧ 0 < hessForm b y v := by
    by_contra! hh
    have hτ : TauConcave b y 0 := by intro v hv; simpa using hh v hv
    have hd (i : Fin n) : dval b y i = 0 := by
      have hrow (p : Fin k) : QYrow b y i p = 0 := congrFun (congrFun hby i) p
      simp [dval, hrow]
    apply hbne
    ext i j
    exact (SDPFormal.Audit11.inactive hb hy hk hτ i (by rw [hd]; exact lt_irrefl _)).2 j
  obtain ⟨v, ht, hvpos⟩ := hpos
  have hvne : v ≠ 0 := by intro hv; simp [hv, hessForm] at hvpos
  obtain ⟨w, hw, hweq⟩ := hnorm v ht hvne
  have hwpos : 0 < hessForm b y w := by
    rw [hweq]
    exact mul_pos (inv_pos.mpr (lt_of_le_of_ne (energyF_nonneg v) (fun h =>
      hvne ((ipField_self_eq_zero v).mp ((energyF_eq v).symm.trans h.symm))))) hvpos
  have hc : IsCompact S := by
    have hclosed : IsClosed {v : Field n k | IsTangent y v} := by
      simp only [IsTangent, Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_eq ?_ continuous_const
      fun_prop
    exact energyF_one_isCompact.inter_right hclosed
  have hcont : Continuous (hessForm b y) := by unfold hessForm; fun_prop
  obtain ⟨u, hu, hmax⟩ := hc.exists_isMaxOn ⟨w, hw⟩ hcont.continuousOn
  refine ⟨hessForm b y u, hwpos.trans_le (hmax hw), ?_, u, hu.2, (energyF_eq u).symm.trans hu.1, rfl⟩
  intro z hz
  by_cases hzero : z = 0
  · simp [hzero, hessForm, ipField, ipVec]
  obtain ⟨x, hx, hxeq⟩ := hnorm z hz hzero
  have h : hessForm b y x ≤ hessForm b y u := hmax hx
  rw [hxeq] at h
  have hp : 0 < energyF z := lt_of_le_of_ne (energyF_nonneg z) (fun hh =>
    hzero ((ipField_self_eq_zero z).mp ((energyF_eq z).symm.trans hh.symm)))
  rw [← energyF_eq]
  exact (div_le_iff₀ hp).mp (by simpa [div_eq_mul_inv, mul_comm] using h)

theorem moment_frame_psd_perturbation_interval (y : Mat n k) (hf : Frame y) (h3 : ThirdMoment y)
    (h4 : FourthMoment y) (hn : 0 < n) (hk : 2 ≤ k) (a : ℝ) (ha : 1 < a)
    (ha' : a < (k : ℝ) / ((k : ℝ) - 1))
    (b : Mat n n) (hb : b.PosSemidef) (hby : b * y = 0) :
    (b = 0 → ∀ ε : ℝ, strictMaximum (Qa y a + ε • b) y) ∧
    (b ≠ 0 → ∃ β : ℝ, 0 < β ∧
      (∀ v : Fin n → Fin k → ℝ, IsTangent y v → hessForm b y v ≤ β * ipField v v) ∧
      (∃ v : Fin n → Fin k → ℝ, IsTangent y v ∧ ipField v v = 1 ∧ hessForm b y v = β) ∧
      ∀ ε : ℝ, 0 < ε → ε < frameTransverseMargin k a / (2*β) →
      strictMaximum (Qa y a + ε • b) y) := by
  constructor
  · intro h ε
    simpa [h] using moment_frame_strict_maximum y hf h3 h4 hn hk a ha ha'
  · intro h
    obtain ⟨β, hp, hu, hw⟩ := perturbation_rayleigh_max y hf.unit hk b hb h hby
    refine ⟨β, hp, hu, hw, fun ε he hε => ?_⟩
    have hs (i j : Fin n) : b i j = b j i := by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using
        (congrFun (congrFun hb.isHermitian j) i)
    apply moment_frame_perturbation_strict y hf h3 h4 hn hk a ha b hs hby ε β he.le _ hu
    have hle := (lt_div_iff₀ (by positivity : 0 < 2*β)).mp hε
    linarith

#print axioms moment_frame_strict_maximum
#print axioms moment_frame_sharpness
#print axioms local_maximum_ratio_infimum
#print axioms moment_frame_perturbation_strict
#print axioms perturbation_rayleigh_max
#print axioms moment_frame_psd_perturbation_interval

end Paper11
