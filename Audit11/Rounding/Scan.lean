import Audit11.Rounding.Circle
import Audit11.Foundation.Core

/-!
Module `Audit11.Rounding.Scan`: Scanning construction.

See `Audit11/Rounding/README.md` for the group layout.
-/

open MeasureTheory Finset
namespace SDPFormal.Audit11

lemma average_off_countable  (f : ℝ → ℝ) (N : Set ℝ) (countable : N.Countable)
    (hf : Integrable f (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) :
    ∃ φ, φ ∉ N ∧ (1 / (2 * Real.pi)) * ∫ x in (0:ℝ)..(2 * Real.pi), f x ≤ f φ := by
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    Real.isFiniteMeasure_restrict_Ioc _ _
  have hconn : ⨍ a, f a ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi)))
      = (1 / (2 * Real.pi)) * ∫ x in (0:ℝ)..(2 * Real.pi), f x := by
    rw [MeasureTheory.average_eq]
    have hreal : (volume.restrict (Set.Ioc 0 (2 * Real.pi))).real Set.univ = 2 * Real.pi := by
      rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring
    have hint : ∫ a, f a ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi)))
        = ∫ x in (0:ℝ)..(2 * Real.pi), f x := by
      rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2 * Real.pi)]
    rw [hreal, hint, smul_eq_mul, one_div]
  have hμ : volume.restrict (Set.Ioc 0 (2 * Real.pi)) ≠ 0 := by
    intro h
    have h0 : (volume.restrict (Set.Ioc 0 (2 * Real.pi))) Set.univ = 0 := by
      rw [h]; simp
    rw [Measure.restrict_apply_univ, Real.volume_Ioc] at h0
    simp only [sub_zero] at h0
    have hpos : (0:ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
    exact (ENNReal.ofReal_ne_zero_iff.mpr hpos) h0
  have hN : (volume.restrict (Set.Ioc 0 (2 * Real.pi))) N = 0 :=
    le_antisymm ((Measure.restrict_le_self N).trans (countable.measure_zero volume).le) bot_le
  obtain ⟨x, hn, hx⟩ := MeasureTheory.exists_notMem_null_average_le hμ hf hN
  exact ⟨x, hn, hconn ▸ hx⟩

theorem scan_lower_bound {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (θ : Fin n → ℝ) (τ : ℝ) (ht : 0≤τ) (hc : TauConcave Q (circleRow θ) τ) :
    ∃ φ, (∀ i, Real.cos (θ i - φ) ≠ 0) ∧
      4/Real.pi^2 * sdp Q - 4*n*τ/Real.pi^2 ≤ cutVal Q θ φ := by
  let N := Set.range (fun p : Fin n × ℤ => θ p.1 - (2*(p.2:ℝ)+1)*Real.pi/2)
  obtain ⟨φ,hn,hφ⟩ := average_off_countable (cutVal Q θ) N (Set.countable_range _)
    (integrable_cutVal Q θ)
  refine ⟨φ,?_,?_⟩
  · intro i hz
    obtain ⟨m,hm⟩ := Real.cos_eq_zero_iff.mp hz
    apply hn
    exact ⟨(i,m), by dsimp; linarith⟩
  · have hcirc := circle_rounding Q (quad_nonneg hQ) θ
    have hbound := curvature_bound hQ (unitRows_circleRow θ) ht (by decide) hc
    have hπ : 0 < 8/Real.pi^2 := by positivity
    have h := mul_le_mul_of_nonneg_left hbound hπ.le
    apply le_trans _ (hcirc.trans hφ)
    convert h using 1
    norm_num
    ring

#print axioms scan_lower_bound
end SDPFormal.Audit11

