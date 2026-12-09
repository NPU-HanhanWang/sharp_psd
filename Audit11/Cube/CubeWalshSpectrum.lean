import Audit11.Cube.CubeHessian

/-!
Module `Audit11.Cube.CubeWalshSpectrum`: Walsh spectrum computation.

See `Audit11/Cube/README.md` for the group layout.
-/

open Finset SDPFormal
noncomputable section
namespace Paper11

variable {k : ℕ}

/-- The Walsh block obtained after multiplying each output coordinate by its row sign. -/
def signedWalshField (A : Finset (Fin k)) (u : Fin k → ℝ) : CubeField k :=
  fun s i => chi (symmDiff A {i}) s * u i

def signedWalshCoeff (v : CubeField k) (A : Finset (Fin k)) (i : Fin k) : ℝ :=
  coeff v (symmDiff A {i}) i

private theorem signed_field_apply (A : Finset (Fin k)) (u : Fin k → ℝ) (s : Cube k) (i : Fin k) :
    signedWalshField A u s i = chi A s * sgn (s i) * u i := by
  rw [signedWalshField, chi_diff]
  have h : chi ({i} : Finset (Fin k)) s = sgn (s i) := by simp [chi]
  rw [h]

private theorem signed_field_coeff (A B : Finset (Fin k)) (u : Fin k → ℝ) (i : Fin k) :
    coeff (signedWalshField A u) B i = if B = symmDiff A {i} then u i else 0 := by
  change four (fun s => chi (symmDiff A {i}) s * u i) B = _
  rw [show (fun s : Cube k => chi (symmDiff A {i}) s * u i) =
    (fun s => u i * chi (symmDiff A {i}) s) from funext fun _ => mul_comm _ _, four_scale, four_character]
  split <;> ring

theorem signed_walsh_reconstruct (v : CubeField k) :
    v = ∑ A : Finset (Fin k), signedWalshField A (signedWalshCoeff v A) := by
  funext s i
  have h := inversion (fun s => v s i) s
  let e : Equiv.Perm (Finset (Fin k)) :=
    (show Function.Involutive (fun A : Finset (Fin k) => symmDiff A {i}) from fun A =>
      symmDiff_symmDiff_cancel_right {i} A).toPerm _
  have he := Equiv.sum_comp e (fun A => four (fun s => v s i) A * chi A s)
  change (∑ A : Finset (Fin k), four (fun s => v s i) (symmDiff A {i}) * chi (symmDiff A {i}) s) = _ at he
  simp only [Finset.sum_apply, signedWalshField, signedWalshCoeff]
  rw [← h, ← he]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem signed_walsh_synthesis_coeff (u : Finset (Fin k) → Fin k → ℝ) (A : Finset (Fin k)) :
    signedWalshCoeff (∑ B : Finset (Fin k), signedWalshField B (u B)) A = u A := by
  funext i
  change four (fun s => (∑ B : Finset (Fin k), signedWalshField B (u B)) s i) (symmDiff A {i}) = u A i
  simp only [Finset.sum_apply]
  rw [four_sum]
  have h (B : Finset (Fin k)) : symmDiff A {i} = symmDiff B {i} ↔ B = A := by
    constructor
    · intro he
      simpa only [symmDiff_symmDiff_cancel_right] using (congrArg (fun C : Finset (Fin k) => symmDiff C {i}) he).symm
    · rintro rfl
      rfl
  simp [show ∀ B : Finset (Fin k), four (fun s => signedWalshField B (u B) s i) (symmDiff A {i}) =
    if B = A then u B i else 0 from fun B => (signed_field_coeff B (symmDiff A {i}) (u B) i).trans (by simp [h])]

def weightedNormal (p : Fin k → ℝ) (u : Fin k → ℝ) : ℝ := ∑ i, Real.sqrt (p i) * u i

private theorem signed_field_pairing (p : Fin k → ℝ) (A : Finset (Fin k)) (u : Fin k → ℝ) (s : Cube k) :
    ipVec (weighted p s) (signedWalshField A u s) = chi A s * weightedNormal p u := by
  simp only [ipVec, weightedNormal, Finset.mul_sum, signed_field_apply, weighted]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = (sgn (s i))^2 * (chi A s * (Real.sqrt (p i) * u i)) := by ring
    _ = _ := by rw [sgn_square, one_mul]

theorem signed_walsh_tangent_iff (p : Fin k → ℝ) (v : CubeField k) :
    cubeTangentAt (weighted p) v ↔ ∀ A, weightedNormal p (signedWalshCoeff v A) = 0 := by
  constructor
  · intro ht A
    have h (s : Cube k) : (∑ i, Real.sqrt (p i) * (chi {i} s * v s i)) = 0 := by
      simpa only [ipVec, weighted, chi, Finset.prod_singleton, ← mul_assoc,
        mul_comm (Real.sqrt (p _)) (sgn (s _))] using ht s
    have hf : four (fun s => ∑ i, Real.sqrt (p i) * (chi {i} s * v s i)) A = 0 := by
      simp [four, h]
    rw [four_sum] at hf
    simp only [four_scale, four_twist] at hf
    exact hf
  · intro h s
    have he := congrFun (signed_walsh_reconstruct v) s
    rw [he]
    simp only [Finset.sum_apply, ipVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    change (∑ A : Finset (Fin k), ipVec (weighted p s) (signedWalshField A (signedWalshCoeff v A) s)) = 0
    simp [signed_field_pairing, h]

/-- The diagonal of the unprojected half-Hessian on a signed Walsh block. -/
def walshSlack (a : ℝ) (A : Finset (Fin k)) (i : Fin k) : ℝ :=
  let B := symmDiff A {i}
  if B = ∅ then a-1 else if B.card = 1 then 0 else -1

private theorem signed_field_degreeOne (A : Finset (Fin k)) (u : Fin k → ℝ) (s : Cube k) (i : Fin k) :
    degreeOne (signedWalshField A u) s i =
      if (symmDiff A {i}).card = 1 then signedWalshField A u s i else 0 := by
  let B := symmDiff A {i}
  change (∑ j, sgn (s j) * coeff (signedWalshField A u) {j} i) = _
  by_cases h : B.card = 1
  · obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h
    change (∑ l, sgn (s l) * coeff (signedWalshField A u) {l} i) =
      if B.card = 1 then chi B s * u i else 0
    simp [signed_field_coeff, ← show B = symmDiff A {i} from rfl, hj, chi, mul_ite]
  · have hj (j : Fin k) : ({j} : Finset (Fin k)) ≠ B := by
      intro he
      apply h
      simp [← he]
    simp [signed_field_coeff, show ∀ j, ({j} : Finset (Fin k)) ≠ symmDiff A {i} from hj,
      show (symmDiff A {i}).card ≠ 1 from h]

private theorem signed_field_slack (a : ℝ) (A : Finset (Fin k)) (u : Fin k → ℝ) (s : Cube k) (i : Fin k) :
    a * coeff (signedWalshField A u) ∅ i + degreeOne (signedWalshField A u) s i - signedWalshField A u s i =
      signedWalshField A (fun j => walshSlack a A j * u j) s i := by
  let B := symmDiff A {i}
  have h₁ := signed_field_coeff A ∅ u i
  have h₂ := signed_field_degreeOne A u s i
  rw [h₁,h₂]
  change a*(if (∅ : Finset (Fin k)) = B then u i else 0) +
    (if B.card = 1 then chi B s*u i else 0) - chi B s*u i =
    chi B s * ((if B = ∅ then a-1 else if B.card = 1 then 0 else -1)*u i)
  by_cases h : B = ∅
  · simp [h, chi]
    ring
  · by_cases hB : B.card = 1 <;> simp [h, Ne.symm h, hB]

/-- Orthogonal compression of the Walsh diagonal to the common row-normal hyperplane. -/
def walshHessianBlock (p : Fin k → ℝ) (a : ℝ) (A : Finset (Fin k)) (u : Fin k → ℝ) (i : Fin k) : ℝ :=
  2 * (walshSlack a A i * u i - Real.sqrt (p i) * weightedNormal p (fun j => walshSlack a A j * u j))

theorem cube_weighted_walsh_hessian (p : Fin k → ℝ) (a : ℝ) (A : Finset (Fin k)) (u : Fin k → ℝ) :
    cubeFullHessianAt (weighted p) a (signedWalshField A u) = signedWalshField A (walshHessianBlock p a A u) := by
  let w : Fin k → ℝ := fun i => walshSlack a A i * u i
  have h : (fun s i => a * coeff (signedWalshField A u) ∅ i +
    degreeOne (signedWalshField A u) s i - signedWalshField A u s i) = signedWalshField A w := by
    funext s i
    exact signed_field_slack a A u s i
  rw [cubeFullHessianAt, h]
  funext s i
  simp only [Pi.smul_apply, smul_eq_mul, cubeRowProjectionAt, signed_field_pairing]
  simp only [signed_field_apply, weighted, walshHessianBlock, w]
  ring

def weightedNormalPairing (p : Fin k → ℝ) : (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun := weightedNormal p
  map_add' u v := by simp [weightedNormal, mul_add, Finset.sum_add_distrib]
  map_smul' r u := by
    simp only [weightedNormal, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

abbrev weightedNormalSpace (p : Fin k → ℝ) := LinearMap.ker (weightedNormalPairing p)

def weightedCubeTangentSpace (p : Fin k → ℝ) : Submodule ℝ (CubeField k) where
  carrier := {v | cubeTangentAt (weighted p) v}
  zero_mem' := by intro s; simp [ipVec]
  add_mem' {u v} hu hv := by
    intro s
    have hu' := (show cubeTangentAt (weighted p) u from hu) s
    have hv' := (show cubeTangentAt (weighted p) v from hv) s
    simp only [ipVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    change ipVec (weighted p s) (u s) + ipVec (weighted p s) (v s) = 0
    rw [hu', hv', add_zero]
  smul_mem' r u hu := by
    intro s
    have h : ipVec (weighted p s) (u s) = 0 := hu s
    have hh : ipVec (weighted p s) ((r • u) s) = r * ipVec (weighted p s) (u s) := by
      simp only [ipVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hh, h, mul_zero]

def signedWalshEquiv (p : Fin k → ℝ) : weightedCubeTangentSpace p ≃ₗ[ℝ]
    (Finset (Fin k) → weightedNormalSpace p) where
  toFun v A := ⟨signedWalshCoeff v.val A,
    LinearMap.mem_ker.mpr ((signed_walsh_tangent_iff p v.val).mp v.property A)⟩
  invFun u := ⟨∑ A : Finset (Fin k), signedWalshField A (u A).val, by
    apply (signed_walsh_tangent_iff p _).mpr
    intro A
    rw [signed_walsh_synthesis_coeff (fun A => (u A).val)]
    exact LinearMap.mem_ker.mp (u A).property⟩
  left_inv v := Subtype.ext (signed_walsh_reconstruct v.val).symm
  right_inv u := funext fun A => Subtype.ext (signed_walsh_synthesis_coeff (fun A => (u A).val) A)
  map_add' v w := by
    funext A
    apply Subtype.ext
    funext i
    exact four_add (fun s => v.val s i) (fun s => w.val s i) (symmDiff A {i})
  map_smul' r v := by
    funext A
    apply Subtype.ext
    funext i
    exact four_scale r (fun s => v.val s i) (symmDiff A {i})

private theorem weighted_normal_sq (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    weightedNormal p (fun i => Real.sqrt (p i)) = 1 := by
  simpa only [weightedNormal, Real.mul_self_sqrt (hp _)] using hsum

def weightedNormalProjection (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    (Fin k → ℝ) →ₗ[ℝ] weightedNormalSpace p where
  toFun u := ⟨fun i => u i - Real.sqrt (p i) * weightedNormal p u, LinearMap.mem_ker.mpr (by
    change (∑ i, Real.sqrt (p i) * (u i - Real.sqrt (p i) * weightedNormal p u)) = 0
    rw [show (∑ i, Real.sqrt (p i) * (u i - Real.sqrt (p i) * weightedNormal p u)) =
      weightedNormal p u - weightedNormal p (fun i => Real.sqrt (p i)) * weightedNormal p u by
      simp only [weightedNormal, Finset.sum_mul, ← Finset.sum_sub_distrib];
      exact Finset.sum_congr rfl fun _ _ => by ring,
      weighted_normal_sq p hp hsum, one_mul, sub_self])⟩
  map_add' u v := by
    apply Subtype.ext
    funext i
    change u i+v i - Real.sqrt (p i) * weightedNormal p (u+v) =
      (u i - Real.sqrt (p i) * weightedNormal p u) + (v i - Real.sqrt (p i) * weightedNormal p v)
    rw [show weightedNormal p (u+v) = weightedNormal p u+weightedNormal p v from (weightedNormalPairing p).map_add _ _]
    ring
  map_smul' r u := by
    apply Subtype.ext
    funext i
    change r*u i - Real.sqrt (p i)*weightedNormal p (r • u) = r*(u i - Real.sqrt (p i)*weightedNormal p u)
    rw [show weightedNormal p (r • u) = r*weightedNormal p u from (weightedNormalPairing p).map_smul _ _]
    ring

def compressedDiagonalBlock (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (d : Fin k → ℝ) : Module.End ℝ (weightedNormalSpace p) :=
  (weightedNormalProjection p hp hsum).comp (LinearMap.pi fun i => (d i) • (LinearMap.proj i).comp
    (weightedNormalSpace p).subtype)

theorem compressedDiagonalBlock_apply (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (d : Fin k → ℝ) (v : weightedNormalSpace p) (i : Fin k) :
    (compressedDiagonalBlock p hp hsum d v).val i = d i * v.val i -
      Real.sqrt (p i) * weightedNormal p (fun j => d j * v.val j) := rfl

def walshBlockMap (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (a : ℝ) (A : Finset (Fin k)) : Module.End ℝ (weightedNormalSpace p) :=
  (2:ℝ) • compressedDiagonalBlock p hp hsum (walshSlack a A)

def walshBlockProduct (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (a : ℝ) :
    Module.End ℝ (Finset (Fin k) → weightedNormalSpace p) :=
  LinearMap.pi fun A => (walshBlockMap p hp hsum a A).comp (LinearMap.proj A)

def weightedCubeHessianOperator (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (a : ℝ) : Module.End ℝ (weightedCubeTangentSpace p) :=
  (signedWalshEquiv p).symm.conj (walshBlockProduct p hp hsum a)

theorem weighted_cube_hessian_operator_apply (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (a : ℝ) (v : weightedCubeTangentSpace p) :
    (weightedCubeHessianOperator p hp hsum a v).val = cubeFullHessianAt (weighted p) a v.val := by
  let e := signedWalshEquiv p
  change (e.symm.conj (walshBlockProduct p hp hsum a) v).val = _
  rw [LinearEquiv.conj_apply_apply]
  change (∑ A : Finset (Fin k), signedWalshField A (walshHessianBlock p a A (signedWalshCoeff v.val A))) = _
  let H : Module.End ℝ (CubeField k) :=
    {toFun := cubeFullHessianAt (weighted p) a, map_add' := cubeFullHessianAt_add _ a,
      map_smul' := fun r x => cubeFullHessianAt_smul _ a r x}
  conv_rhs => change H v.val; rw [signed_walsh_reconstruct v.val, map_sum]
  exact Finset.sum_congr rfl fun A _ => (cube_weighted_walsh_hessian p a A (signedWalshCoeff v.val A)).symm

#print axioms signed_walsh_tangent_iff
#print axioms cube_weighted_walsh_hessian
#print axioms weighted_cube_hessian_operator_apply

end Paper11
