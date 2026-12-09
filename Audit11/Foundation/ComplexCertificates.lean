import Audit11.Rounding.ComplexPhase

/-!
Module `Audit11.Foundation.ComplexCertificates`: Dual certificates with complex phases.

See `Audit11/Foundation/README.md` for the group layout.
-/

open Finset
open scoped ComplexOrder MatrixOrder
noncomputable section

namespace Paper11

variable {n k : ℕ}

theorem FC_sub (q A : CM n n) (v : CM n k) :
    FC (q - A) v = FC q v - FC A v := by
  simp [FC, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]

theorem FC_real_diagonal (d : Fin n → ℝ) (v : CM n k) :
    FC (Matrix.diagonal fun i => (d i : ℂ)) v =
      ∑ i, d i * ∑ p, Complex.normSq (v i p) := by
  unfold FC
  rw [Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  have hdiag (i : Fin n) (p : Fin k) :
      (∑ j, (Matrix.diagonal fun l => (d l : ℂ)) i j * v j p) = d i * v i p := by
    simp [Matrix.diagonal_apply]
  simp only [hdiag]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show star (v i p) * ((d i : ℂ) * v i p) = d i * (v i p * star (v i p)) by ring]
  simp [Complex.mul_conj, Complex.mul_re]

theorem phase_stationary_kernel (q : CM n n) (y : CM n k)
    (h : ∀ i p, (q*y) i p = dC q y i * y i p) :
    (q - Matrix.diagonal (fun i => (dC q y i : ℂ))) * phaseDirection y = 0 := by
  rw [phaseDirection, Matrix.mul_smul, Matrix.sub_mul]
  have h0 : q*y - Matrix.diagonal (fun i => (dC q y i : ℂ)) * y = 0 := by
    ext i p
    simpa using sub_eq_zero.mpr (h i p)
  rw [h0, smul_zero]

theorem complex_second_order_rayleigh_max (hn : 0 < n) (q : CM n n) (y : CM n k)
    (hy : unitC y) (h : concaveC q y 0) : IsLeast {τ | concaveC q y τ} 0 :=
  ⟨h, fun τ hτ => complex_tolerance_nonnegative hn q y hy τ hτ⟩

/-- In the complex model a single imaginary row gives the bound even at width one. -/
theorem complex_single_row (q : CM n n) (y : CM n k) (hy : unitC y)
    (τ : ℝ) (hc : concaveC q y τ) (i : Fin n) :
    (q i i).re - τ/2 ≤ dC q y i := by
  classical
  let z := phaseDirection y
  let v : CM n k := fun j p => if j = i then z i p else 0
  have ht (j : Fin n) : (∑ p, v j p * star (y j p)).re = 0 := by
    by_cases hj : j = i
    · subst j
      simpa [v, z] using phase_is_tangent y i
    · simp [v, hj]
  have hv (j : Fin n) : (∑ p, Complex.normSq (v j p)) = if j = i then 1 else 0 := by
    by_cases hj : j = i
    · subst j
      simpa [v, z] using phase_unit_rows y hy i
    · simp [v, hj]
  have hval : FC q v = (q i i).re := by
    unfold FC
    rw [Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    have hqv (j : Fin n) (p : Fin k) : (∑ l, q j l * v l p) = q j i * z i p := by
      simp [v, mul_ite]
    simp only [hqv, v, apply_ite star, star_zero, ite_mul, zero_mul, apply_ite Complex.re,
      Complex.zero_re, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hterm (p : Fin k) :
        (star (z i p) * (q i i * z i p)).re = (q i i).re * Complex.normSq (z i p) := by
      rw [show star (z i p) * (q i i * z i p) = q i i * (z i p * star (z i p)) by ring]
      simp [Complex.mul_conj, Complex.mul_re]
    simp only [hterm, ← Finset.mul_sum, show (∑ p, Complex.normSq (z i p)) = 1
      from phase_unit_rows y hy i, mul_one]
  have h := hc v ht
  simp [hval, hv, mul_ite] at h
  linarith

private theorem complex_psd_trace_pair {A X : CM n n} (hA : A.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ (A*X).trace.re := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [hB, Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same B).trace_nonneg).1

private theorem complex_diagonal_pair (d : Fin n → ℝ) (X : CM n n) (hX : ∀ i, X i i = 1) :
    ((Matrix.diagonal fun i => (d i : ℂ)) * X).trace.re = ∑ i, d i := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, hX, Complex.re_sum]

theorem complex_dual_error (q : CM n n) (y : CM n k) (hy : unitC y) (η : ℝ)
    (hs : (Matrix.diagonal (fun i => ((dC q y i + η : ℝ) : ℂ)) - q).PosSemidef) :
    FC q y ≤ sdpC q ∧ sdpC q ≤ FC q y + n*η := by
  let X := y * y.conjTranspose
  have hX : X.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose y
  have hd (i : Fin n) : X i i = 1 := by
    change (∑ p, y i p * star (y i p)) = 1
    have h := congrArg Complex.ofReal (hy i)
    simp only [Complex.ofReal_sum, Complex.ofReal_one] at h
    exact (Finset.sum_congr rfl fun p _ => Complex.mul_conj (y i p)).trans h
  have hf : FC q y = (q * X).trace.re := by
    unfold FC X
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm y.conjTranspose (q * y), Matrix.mul_assoc]
  have upper (Z : CM n n) (hz : Z.PosSemidef) (hdz : ∀ i, Z i i = 1) :
      (q*Z).trace.re ≤ FC q y + n*η := by
    have h := complex_psd_trace_pair hs hz
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, complex_diagonal_pair _ Z hdz,
      Finset.sum_add_distrib, complex_trace_multiplier] at h
    simpa using sub_nonneg.mp h
  have hmem : FC q y ∈ {r : ℝ | ∃ Z : CM n n, Z.PosSemidef ∧
        (∀ i, Z i i = 1) ∧ r = (q*Z).trace.re} := ⟨X, hX, hd, hf⟩
  have hub : FC q y + n*η ∈ upperBounds {r : ℝ | ∃ Z : CM n n, Z.PosSemidef ∧
        (∀ i, Z i i = 1) ∧ r = (q*Z).trace.re} := by
    rintro r ⟨Z, hz, hdz, rfl⟩
    exact upper Z hz hdz
  exact ⟨le_csSup ⟨_, hub⟩ hmem, csSup_le ⟨_, hmem⟩ hub⟩

def realLift (x : Mat n k) : CM n k := fun i p => x i p

private theorem realLift_mul {m : ℕ} (x : Mat n k) (z : Mat k m) :
    realLift (x*z) = realLift x * realLift z := by
  ext i j
  change ((∑ l, x i l * z l j : ℝ) : ℂ) = ∑ l, (x i l : ℂ) * (z l j : ℂ)
  push_cast
  rfl

@[simp] theorem dC_realLift (q : Mat n n) (x : Mat n k) (i : Fin n) :
    dC (realLift q) (realLift x) i = SDPFormal.dval q x i := by
  unfold dC
  rw [← realLift_mul]
  simp [realLift, SDPFormal.dval, SDPFormal.QYrow, Matrix.mul_apply, Complex.re_sum, mul_comm]

@[simp] theorem FC_realLift (q : Mat n n) (x : Mat n k) :
    FC (realLift q) (realLift x) = SDPFormal.Fval q x := by
  rw [← complex_trace_multiplier]
  simpa only [dC_realLift, SDPFormal.Fval] using SDPFormal.trace_D_eq_F q x

theorem realLift_unitRows (x : Mat n k) (hx : SDPFormal.UnitRows x) :
    unitC (realLift x) := by
  intro i
  simpa [realLift, Complex.normSq_ofReal, pow_two] using hx i

open SDPFormal in
/-- The positive imaginary constant field rules out complex second-order
criticality of the real sharpness frame at every parameter a > 1. -/
theorem real_frame_not_complex_second_order (y : Mat n k) (hy : Frame y)
    (hn : 0 < n) (hk : 0 < k) (a : ℝ) (ha : 1 < a) :
    ¬ concaveC (realLift (Qa y a)) (realLift y) 0 := by
  classical
  let j₀ : Fin k := ⟨0, hk⟩
  let w : Mat n k := fun _ p => if p = j₀ then 1 else 0
  let v := phaseDirection (realLift w)
  have hw : UnitRows w := by
    intro i
    simp [w, ite_pow]
  have ht (i : Fin n) : (∑ p, v i p * star (realLift y i p)).re = 0 := by
    simp only [Complex.re_sum, v, phaseDirection, Matrix.smul_apply, realLift, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    simp
  have hv (i : Fin n) : (∑ p, Complex.normSq (v i p)) = 1 :=
    phase_unit_rows (realLift w) (realLift_unitRows w hw) i
  have hsum (i : Fin n) : (∑ j, Qa y a i j) = a := by
    have hg : (∑ j, gram y i j) = 0 := by
      unfold gram
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, hy.meanzero]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Qa, Finset.sum_add_distrib, ← Finset.mul_sum, hg, mul_zero, add_zero,
      Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hval : FC (realLift (Qa y a)) v = a*n := by
    change FC (realLift (Qa y a)) (phaseDirection (realLift w)) = a*n
    rw [phase_value, FC_realLift]
    have hgram (i j : Fin n) : gram w i j = 1 := by
      simp [gram, w]
    simp [Fval, hgram, hsum, mul_comm]
  intro h
  have htest := h v ht
  simp [hv, hval, dval_Qa y hy a hk hn] at htest
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith [mul_pos (sub_pos.mpr ha) hnR]

end Paper11
