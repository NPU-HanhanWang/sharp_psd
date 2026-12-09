import Audit11.Foundation.RangeDuality
import Audit11.Geometry.FrameRepeat
import Audit11.Geometry.StrictOrbitMaximum
import Audit11.HighRank.SharpRanks

/-! Equality in the SDP range bound on the paired fourth-moment frame. -/

open Finset SDPFormal SDPFormal.Audit11
noncomputable section

namespace Paper11

variable {m k : ℕ}

/-- Opposite signs on the two copies of each row. -/
def pairedSigns (m : ℕ) (i : Fin (2 * m)) : ℝ :=
  if (finProdFinEquiv.symm i : Fin 2 × Fin m).1 = 0 then 1 else -1

theorem pairedSigns_isSign (i : Fin (2 * m)) : pairedSigns m i = 1 ∨ pairedSigns m i = -1 := by
  unfold pairedSigns
  split <;> simp

theorem sum_pairedSigns_mul (f : Fin m → ℝ) :
    ∑ i : Fin (2 * m), pairedSigns m i * f (finProdFinEquiv.symm i).2 = 0 := by
  unfold pairedSigns
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin 2 × Fin m => (if p.1 = 0 then (1 : ℝ) else -1) * f p.2)
    (fun _ => rfl), Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [Finset.sum_neg_distrib]

theorem sum_pairedSigns (m : ℕ) : ∑ i, pairedSigns m i = 0 := by
  simpa only [mul_one] using sum_pairedSigns_mul (fun _ : Fin m => 1)

theorem pairedSigns_orthogonal (y : Mat m k) (p : Fin k) :
    ∑ i, pairedSigns m i * frameRepeat y 2 i p = 0 :=
  sum_pairedSigns_mul (fun j => y j p)

theorem Qa_pairedSigns_mulVec (y : Mat m k) (a : ℝ) :
    Matrix.mulVec (Qa (frameRepeat y 2) a) (pairedSigns m) = 0 := by
  funext i
  change ∑ j, Qa (frameRepeat y 2) a i j * pairedSigns m j = 0
  have h (j : Fin (2 * m)) :
      Qa (frameRepeat y 2) a i j * pairedSigns m j =
        (a / ((2 * m : ℕ) : ℝ)) * pairedSigns m j +
          ((k : ℝ) / ((2 * m : ℕ) : ℝ)) *
            ∑ p, frameRepeat y 2 i p * (pairedSigns m j * frameRepeat y 2 j p) := by
    simp only [Qa, gram]
    rw [add_mul, mul_assoc]
    congr 2
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_pairedSigns, mul_zero, zero_add]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, pairedSigns_orthogonal, mul_zero, Finset.sum_const_zero]

theorem paired_frame_lower_value (y : Mat m k) (hf : Frame y) (hm : 0 < m) (a : ℝ)
    (ha : 0 < a) : valLowerSDP (Qa (frameRepeat y 2) a) = 0 := by
  let q := Qa (frameRepeat y 2) a
  have hq : q.PosSemidef := Qa_matrix_psd (frameRepeat_frame hf 2) (by omega) ha
  have hx : Elliptope (outer (pairedSigns m)) := outer_elliptope _ pairedSigns_isSign
  have hzero : frobSq q (outer (pairedSigns m)) = 0 := by
    rw [frobSq_outer]
    apply Finset.sum_eq_zero
    intro i _
    simp only [mul_comm (q i _) (pairedSigns m i), mul_assoc, ← Finset.mul_sum]
    have hi := congrFun (Qa_pairedSigns_mulVec y a) i
    rw [show (∑ j, q i j * pairedSigns m j) = 0 from hi, mul_zero]
  have hle := valLowerSDP_le_frobSq q _ hx
  rw [hzero] at hle
  obtain ⟨x, hx', hv⟩ := valLowerSDP_attained q
  exact le_antisymm hle (hv ▸ posSemidef_frob_nonneg hq hx'.1)

/-- Corollary 5.7: paired-frame witnesses with the exact full Hessian upper edge. -/
theorem sdp_range_equality (k : ℕ) (hk : 2 ≤ k) (τ : ℝ) (ht : 0 ≤ τ) :
    ∃ (m : ℕ) (z : Mat m k), 0 < m ∧ Frame z ∧ ThirdMoment z ∧ FourthMoment z ∧
      let y := frameRepeat z 2
      let q := Qa y (tauCost k τ)
      UnitRows y ∧ stationary q y ∧ TauConcave q y τ ∧
      (∀ b, TauConcave q y b → τ ≤ b) ∧ valLowerSDP q = 0 ∧
      0 < valSDP q - valLowerSDP q ∧
      valSDP q - Fval q y = (valSDP q - valLowerSDP q) / (k : ℝ) + (2 * m : ℕ) * τ / 2 := by
  obtain ⟨m, z, hm, hu, hμ, htight, h3, h4⟩ := exists_moment_frames k hk
  have hm0 : 0 < m := by rw [hm]; positivity
  have hz : Frame z := ⟨hu, hμ, fun p q => by
    rw [htight p q]
    by_cases h : p = q <;> simp [h]⟩
  let y := frameRepeat z 2
  let q := Qa y (tauCost k τ)
  have hf : Frame y := frameRepeat_frame hz 2
  have hn : 0 < 2 * m := by omega
  have ha := tauCost_ge_one hk τ ht
  have hl : valLowerSDP q = 0 := paired_frame_lower_value z hz hm0 _ (by linarith)
  obtain ⟨hs, ⟨hc, hleast⟩, hval⟩ :=
    (moment_frame_sharpness (2 * m) k hn hk y
      ⟨hf, frameRepeat_third h3 2, frameRepeat_fourth h4 2⟩).2 τ ht
  have hv : valSDP q = tauCost k τ * (2 * m : ℕ) :=
    sdp_Qa y hf _ ha (by omega) hn
  have hp : 0 < valSDP q - valLowerSDP q := by
    rw [hl, sub_zero, hv]
    exact mul_pos (by linarith) (by exact_mod_cast hn)
  refine ⟨m, z, hm0, hz, h3, h4, hf.unit, hs, hc, hleast, hl, hp, ?_⟩
  change Fval q y = ((k : ℝ) - 1) / k * valSDP q - (2 * m : ℕ) * τ / 2 at hval
  change valSDP q - Fval q y =
    (valSDP q - valLowerSDP q) / (k : ℝ) + (2 * m : ℕ) * τ / 2
  rw [hl, sub_zero, hval]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  field_simp
  ring

theorem sdp_range_coefficients_sharp (k : ℕ) (hk : 2 ≤ k) (α β : ℝ)
    (h : ∀ (n : ℕ) (q : Mat n n) (y : Mat n k) (τ : ℝ),
      0 < n → q.IsHermitian → UnitRows y → 0 ≤ τ → TauConcave q y τ →
      valSDP q - Fval q y ≤ α * (valSDP q - valLowerSDP q) + β * n * τ) :
    1 / (k : ℝ) ≤ α ∧ (α = 1 / (k : ℝ) → 1 / 2 ≤ β) := by
  have hw (τ : ℝ) (ht : 0 ≤ τ) :
      ∃ (n : ℕ) (r : ℝ), 0 < n ∧ 0 < r ∧
        r / (k : ℝ) + n * τ / 2 ≤ α * r + β * n * τ := by
    obtain ⟨m, z, hm, hf, _, _, hy, _, hc, _, _, hp, he⟩ := sdp_range_equality k hk τ ht
    let y := frameRepeat z 2
    let q := Qa y (tauCost k τ)
    have hq : q.PosSemidef :=
      Qa_matrix_psd (frameRepeat_frame hf 2) (by omega) (by linarith [tauCost_ge_one hk τ ht])
    have hh := h (2 * m) q y τ (by omega) hq.isHermitian hy ht hc
    change valSDP q - Fval q y = _ at he
    rw [he] at hh
    exact ⟨2 * m, valSDP q - valLowerSDP q, by omega, hp, hh⟩
  constructor
  · obtain ⟨n, r, hn, hr, he⟩ := hw 0 le_rfl
    apply le_of_mul_le_mul_right _ hr
    simpa only [one_div, div_eq_mul_inv, mul_comm r, mul_zero, zero_mul, one_mul, add_zero] using he
  · intro hα
    obtain ⟨n, r, hn, hr, he⟩ := hw 1 zero_le_one
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    apply le_of_mul_le_mul_right _ hnR
    rw [hα] at he
    simp only [mul_one, div_eq_mul_inv, one_mul] at he ⊢
    nlinarith

end Paper11
