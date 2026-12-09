import Audit11.Foundation.SphereDerivatives

/-!
Module `Audit11.Geometry.OrbitAlignment`: Orbit alignment.

See `Audit11/Geometry/README.md` for the group layout.
-/

open Finset SDPFormal
open scoped Matrix.Norms.Elementwise

noncomputable section
namespace Paper11

variable {n k : ℕ}

/-- The full orthogonal group as a compact set of matrices. -/
theorem orthogonal_isCompact (k : ℕ) :
    IsCompact {o : Mat k k | o.transpose * o = 1} := by
  have hc : IsClosed {o : Mat k k | o.transpose * o = 1} :=
    isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  apply (isCompact_univ_pi fun _ : Fin k =>
    isCompact_univ_pi fun _ : Fin k => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset hc
  intro o ho
  let O : Mat k k := fun i j => o i j
  have hO : O.transpose * O = 1 := ho
  refine Set.mem_pi.mpr fun i _ => Set.mem_pi.mpr fun j _ => ?_
  have hsum : ∑ t, (o t j)^2 = 1 := by
    have hj := congrArg (fun a : Mat k k => a j j) hO
    change ((O.transpose * O) j j) = (1 : Mat k k) j j at hj
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hj
    change (∑ t, o t j * o t j) = 1 at hj
    simpa only [pow_two] using hj
  have hentry : (o i j)^2 ≤ ∑ t, (o t j)^2 :=
    Finset.single_le_sum (fun t _ => sq_nonneg (o t j)) (Finset.mem_univ i)
  rw [hsum] at hentry
  exact ⟨by nlinarith, by nlinarith⟩

theorem gram_mul_orthogonal (x : Mat n k) (o : Mat k k) (ho : o.transpose * o = 1) :
    gram (x * o) = gram x := by
  change (x * o) * (x * o).transpose = x * x.transpose
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc o, mul_eq_one_comm.mp ho,
    Matrix.one_mul]

theorem unitRows_mul_orthogonal (x : Mat n k) (hx : UnitRows x) (o : Mat k k)
    (ho : o.transpose * o = 1) : UnitRows (x * o) := by
  intro i
  simpa [gram, pow_two] using (congrArg (fun a : Mat n n => a i i)
    (gram_mul_orthogonal x o ho)).trans (show gram x i i = 1 by simpa [gram, pow_two] using hx i)

private theorem elem_exp_derivative (a : Mat k k) (i j : Fin k) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • a) i j) (a i j) 0 := by
  open scoped Matrix.Norms.Frobenius in
  have h := hasDerivAt_exp_smul_const' a (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, mul_one] at h
  exact (((Matrix.entryLinearMap ℝ ℝ i j).mkContinuous 1 (fun x => by
    simpa using Matrix.norm_apply_le_frobenius_norm x i j)).hasFDerivAt.comp_hasDerivAt 0 h)

private theorem exp_orthogonal (a : Mat k k) (ha : a.transpose = -a) (t : ℝ) :
    (NormedSpace.exp (t • a)).transpose * NormedSpace.exp (t • a) = 1 := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, ha, smul_neg,
    ← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl (t • a))), neg_add_cancel,
    NormedSpace.exp_zero]

/-- Right alignment maximizes the Frobenius pairing and kills every rotation component
    of the aligned displacement at the fixed base `y`. -/
theorem exists_orthogonal_alignment (y x : Mat n k) :
    ∃ o : Mat k k, o.transpose * o = 1 ∧
      ipField y x ≤ ipField y (x * o) ∧
      ∀ a : Mat k k, (∀ i j, a j i = -a i j) → ipField (x * o - y) (rField y a) = 0 := by
  let f (o : Mat k k) := ipField y (x * o)
  have cont : Continuous f := by
    dsimp [f, ipField, ipVec, Matrix.mul_apply]
    fun_prop
  obtain ⟨o, ho, hmax⟩ := (orthogonal_isCompact k).exists_isMaxOn
    (⟨1, by simp⟩ : {o : Mat k k | o.transpose * o = 1}.Nonempty) cont.continuousOn
  refine ⟨o, ho, ?_, ?_⟩
  · simpa [f] using hmax (show (1 : Mat k k) ∈ {o : Mat k k | o.transpose * o = 1} by simp)
  intro a ha
  have hat : a.transpose = -a := by ext i j; exact ha i j
  let z := x * o
  let F (t : ℝ) := ipField y (z * NormedSpace.exp (t • a.transpose))
  have hF0 : F 0 = f o := by simp [F, f, z]
  have hloc : IsLocalMax F 0 := by
    apply Filter.Eventually.of_forall
    intro t
    rw [hF0]
    have hmem : o * NormedSpace.exp (t • a.transpose) ∈
        {u : Mat k k | u.transpose * u = 1} := by
      change (o * _).transpose * (o * _) = 1
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc o.transpose, ho, Matrix.one_mul]
      apply exp_orthogonal
      simp [hat]
    simpa [F, f, z, Matrix.mul_assoc] using hmax hmem
  have hF : HasDerivAt F (ipField y (z * a.transpose)) 0 := by
    unfold F ipField ipVec
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun p _ => ?_
    apply HasDerivAt.const_mul
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun j _ => (elem_exp_derivative a.transpose j p).const_mul (z i j)
  have hzero := hloc.deriv_eq_zero
  rw [hF.deriv] at hzero
  have hswap : ipField y (z * a.transpose) = -ipField z (rField y a) := by
    simp only [ipField, ipVec, rField, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ha p j]
    ring
  have hyzero : ipField y (rField y a) = 0 := by
    unfold ipField
    exact Finset.sum_eq_zero fun i _ => skew_ipVec_zero y a ha i
  have hz : ipField z (rField y a) = 0 := by linarith
  change ipField (fun i p => z i p - y i p) (rField y a) = 0
  simp only [ipField, ipVec, sub_mul, Finset.sum_sub_distrib] at hz hyzero ⊢
  rw [hz, hyzero, sub_zero]

end Paper11
