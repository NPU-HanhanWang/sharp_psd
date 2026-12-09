import Audit11.Geometry.FrameValue
import Audit11.Geometry.Sharp
import Audit11.Foundation.Statements

/-!
Module `Audit11.Foundation.PaperExamples`: Examples appearing in the paper.

See `Audit11/Foundation/README.md` for the group layout.
-/

open Finset SDPFormal
noncomputable section

namespace Paper11

/-- With cost access, the finite exhaustive search in Remark 4.8 attains OPT. -/
theorem exhaustive_sign_optimum (q : Mat n n) :
    ∃ x : Fin n → ℝ, Sign x ∧ (∑ i, ∑ j, x i * q i j * x j) = valCut q := by
  classical
  let f (x : Fin n → Bool) : ℝ := ∑ i, ∑ j, sgn (x i) * q i j * sgn (x j)
  have huniv : (univ : Finset (Fin n → Bool)).Nonempty := ⟨fun _ => true, mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image univ f huniv
  have hrep (z : Fin n → ℝ) (hz : Sign z) :
      ∃ bits : Fin n → Bool, (fun i => sgn (bits i)) = z := by
    refine ⟨fun i => decide (z i = 1), ?_⟩
    funext i
    rcases hz i with h | h <;> norm_num [h, sgn]
  let S := {v : ℝ | ∃ z : Fin n → ℝ, Sign z ∧ v = ∑ i, ∑ j, z i * q i j * z j}
  have hsign : Sign (fun i => sgn (x i)) := by
    intro i
    cases h : x i <;> simp [h, sgn]
  have hm : f x ∈ S := ⟨fun i => sgn (x i), hsign, rfl⟩
  have hub : f x ∈ upperBounds S := by
    rintro v ⟨z, hz, rfl⟩
    obtain ⟨b, rfl⟩ := hrep z hz
    exact hx b (mem_univ b)
  refine ⟨fun i => sgn (x i), hsign, ?_⟩
  change f x = sSup S
  exact le_antisymm (le_csSup ⟨_, hub⟩ hm) (csSup_le ⟨_, hm⟩ hub)

/-- The algebraic identity in Remark 3.5. The spectral and priority claims are separate. -/
theorem critical_cost_identity {n k : ℕ} (y : Fin n → Fin k → ℝ) (hk : 2 ≤ k) :
    ((k : ℝ) - 1) • Qa y ((k : ℝ) / (k - 1 : ℝ)) - (k : ℝ) • (1 : Mat n n) =
      ((k : ℝ) - 1) • (((k : ℝ) / n) • gram y) +
      ((k : ℝ) / n) • allOnes n - (k : ℝ) • (1 : Mat n n) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h : (k : ℝ) - 1 ≠ 0 := by linarith
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Qa, allOnes,
    mul_one]
  field_simp [h]
  ring

theorem angleObjective_derivatives (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos t ^ 2) (-2 * Real.cos θ * Real.sin θ) θ ∧
    HasDerivAt (fun t : ℝ => -2 * Real.cos t * Real.sin t)
      (2 * (Real.sin θ ^ 2 - Real.cos θ ^ 2)) θ := by
  constructor
  · convert (Real.hasDerivAt_cos θ).pow 2 using 1
    ring
  · convert (((Real.hasDerivAt_cos θ).const_mul (-2)).mul (Real.hasDerivAt_sin θ)) using 1
    ring

/-- Remark 6.8, at the two indicated angles in the exact parametrization of the circle. -/
theorem stiefel_circle_counterexamples :
    HasDerivAt (fun t : ℝ => Real.cos t ^ 2) (-Real.sqrt 3 / 2) (Real.pi / 6) ∧
    HasDerivAt (fun t : ℝ => -2 * Real.cos t * Real.sin t) (-1) (Real.pi / 6) ∧
    Real.cos (Real.pi / 6) ^ 2 < Real.cos 0 ^ 2 ∧
    HasDerivAt (fun t : ℝ => Real.cos t ^ 2) 0 (Real.pi / 2) ∧
    HasDerivAt (fun t : ℝ => -2 * Real.cos t * Real.sin t) 2 (Real.pi / 2) ∧
    Real.cos (Real.pi / 2) ^ 2 < Real.cos 0 ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert (angleObjective_derivatives (Real.pi / 6)).1 using 1
    rw [Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  · convert (angleObjective_derivatives (Real.pi / 6)).2 using 1
    rw [Real.cos_pi_div_six, Real.sin_pi_div_six]
    nlinarith
  · rw [Real.cos_pi_div_six, Real.cos_zero]
    nlinarith
  · simpa using (angleObjective_derivatives (Real.pi / 2)).1
  · simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using
      (angleObjective_derivatives (Real.pi / 2)).2
  · simp

/-- A zero-residual direction and an exact positive mode for Remark 7.4. -/
theorem ritz_residual_counterexample :
    ∃ (Q : Mat 3 3) (y : Mat 3 2) (α h : Fin 3 → ℝ),
      Q.PosSemidef ∧ UnitRows y ∧ (∀ i, dval Q y i = 0) ∧
      (∀ v : Fin 3 → ℝ, IsTangent y (fun i => ![0, v i])) ∧
      (∀ v : Fin 3 → ℝ, hessForm Q y (fun i => ![0, v i]) = dotProduct v (Q.mulVec v)) ∧
      α ≠ 0 ∧ Q.mulVec α = 0 ∧ h ≠ 0 ∧ Q.mulVec h = (2 : ℝ) • h ∧
      (∀ v : Fin 3 → ℝ, dotProduct v (Q.mulVec v) ≤ 2 * ∑ i, (v i)^2) := by
  let Q : Mat 3 3 := !![1,-1,0; -1,1,0; 0,0,0]
  let h : Fin 3 → ℝ := ![1,-1,0]
  let α : Fin 3 → ℝ := ![1,1,-2]
  let y : Mat 3 2 := fun _ => ![1,0]
  have qv (v : Fin 3 → ℝ) : dotProduct v (Q.mulVec v) = (v 0 - v 1)^2 := by
    simp [Q, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  have hd (i : Fin 3) : dval Q y i = 0 := by
    fin_cases i <;> norm_num [dval, QYrow, Q, y, Fin.sum_univ_two, Fin.sum_univ_three]
  refine ⟨Q, y, α, h, ?_, ?_, hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.conjTranspose_apply]
    · change 0 ≤ dotProduct v (Q.mulVec v)
      rw [qv]
      positivity
  · intro i
    simp [y, Fin.sum_univ_two]
  · intro v i
    simp [y, Fin.sum_univ_two]
  · intro v
    simp [hessForm, hd, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  · intro hz
    have := congrFun hz 0
    norm_num [α] at this
  · ext i
    fin_cases i <;> norm_num [Q, α, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  · intro hz
    have := congrFun hz 0
    norm_num [h] at this
  · ext i
    fin_cases i <;> norm_num [Q, h, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  · intro v
    rw [qv, Fin.sum_univ_three]
    nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 2)]

/-- Section 8.3's four analytic table rows, realized on a single exact frame. -/
theorem moment_frame_table :
    ∃ y : Mat 120 3, fromMoments y ∧
      ∀ (a value : ℝ), (a = 11/10 ∧ value = 132) ∨ (a = 13/10 ∧ value = 156) ∨
        (a = 29/20 ∧ value = 174) ∨ (a = 149/100 ∧ value = 894/5) →
        (Qa y a).rank = 4 ∧ Fval (Qa y a) y = 120 ∧
          SDPFormal.sdp (Qa y a) = value ∧
          Fval (Qa y a) y / SDPFormal.sdp (Qa y a) = 1 / a := by
  obtain ⟨n, y, hn, hu, hm, ht, h3, h4⟩ := exists_moment_frames 3 (by decide)
  norm_num at hn
  subst n
  have hf := Frame_of_moment y hu hm ht
  refine ⟨y, ⟨hf, h3, h4⟩, fun a value hv => ?_⟩
  have ha : 1 < a := by
    rcases hv with h | h | h | h <;> rw [h.1] <;> norm_num
  have hval : a * 120 = value := by
    rcases hv with h | h | h | h <;> rw [h.1, h.2] <;> norm_num
  exact ⟨Qa_rank y hf a (by linarith) (by decide) (by decide),
    Fval_Qa y hf a (by decide) (by decide),
    (sdp_Qa y hf a ha.le (by decide) (by decide)).trans hval,
    Theorem45_ratio y hf a (by decide) (by decide) ha⟩

end Paper11
