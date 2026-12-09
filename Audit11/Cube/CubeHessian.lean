import Audit11.Cube.CubeDispersion

/-!
Module `Audit11.Cube.CubeHessian`: Hessian computation on the cube.

See `Audit11/Cube/README.md` for the group layout.
-/

open Finset SDPFormal
noncomputable section
namespace Paper11

variable {k : ℕ}

abbrev CubeField (k : ℕ) := Cube k → Fin k → ℝ

def cubeTangentAt (y v : CubeField k) : Prop := ∀ s, ipVec (y s) (v s) = 0

abbrev cubeTangent (v : CubeField k) : Prop := cubeTangentAt (balanced k) v

def cubeRowProjectionAt (y v : CubeField k) : CubeField k :=
  fun s p => v s p - y s p * ipVec (y s) (v s)

abbrev cubeRowProjection (v : CubeField k) : CubeField k := cubeRowProjectionAt (balanced k) v

def cubeProjectedConstant (b : Fin k → ℝ) : CubeField k := cubeRowProjection (fun _ => b)

theorem cube_projection_tangent_at (y v : CubeField k) (hy : sphere y) :
    cubeTangentAt y (cubeRowProjectionAt y v) := by
  intro s
  have hys : (∑ p, (y s p)^2) = 1 := hy s
  have h (p : Fin k) : y s p * cubeRowProjectionAt y v s p =
      y s p * v s p - (ipVec (y s) (v s)) * (y s p)^2 := by
    unfold cubeRowProjectionAt
    ring
  simp only [ipVec, h, Finset.sum_sub_distrib, ← Finset.mul_sum, hys, mul_one, sub_self]

private theorem cube_projection_tangent (hk : 0 < k) (v : CubeField k) :
    cubeTangent (cubeRowProjection v) := cube_projection_tangent_at _ v (balanced_is_sphere hk)

private theorem cube_projection_eq (v : CubeField k) (ht : cubeTangent v) : cubeRowProjection v = v := by
  funext s p
  simp [cubeRowProjectionAt, ht s]

theorem cube_cost_action (a : ℝ) (v : CubeField k) (s : Cube k) (p : Fin k) :
    (∑ t, cubeCost a s t * v t p) = a * coeff v ∅ p + degreeOne v s p := by
  have h (t : Cube k) : cubeCost a s t * v t p =
      a * (v t p / (2:ℝ)^k) + ((∑ j, sgn (s j)*sgn (t j))/(2:ℝ)^k) * v t p := by
    unfold cubeCost
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, cube_projector_action,
    coeff, chi, Finset.prod_empty, one_mul]

theorem cube_stationary_of_degreeOne (a : ℝ) (y : CubeField k) (hmean : coeff y ∅ = 0)
    (hlinear : degreeOne y = y) (s : Cube k) (p : Fin k) :
    (∑ t, cubeCost a s t * y t p) = y s p := by
  rw [cube_cost_action, hmean, hlinear]
  simp

theorem balanced_cube_stationary (a : ℝ) (s : Cube k) (p : Fin k) :
    (∑ t, cubeCost a s t * balanced k t p) = balanced k s p :=
  cube_stationary_of_degreeOne a _ (balanced_mean_zero k) (balanced_degreeOne k) s p

theorem flat_cube_stationary (a : ℝ) (y : CubeField k) (h : flat y) (s : Cube k) (p : Fin k) :
    (∑ t, cubeCost a s t * y t p) = y s p :=
  cube_stationary_of_degreeOne a _ (flat_mean_zero y h) (flat_degreeOne y h) s p

/-- Full projected Hessian at a stationary cube factor with row multipliers one. -/
def cubeFullHessianAt (y : CubeField k) (a : ℝ) (v : CubeField k) : CubeField k :=
  (2:ℝ) • cubeRowProjectionAt y (fun s p => a*coeff v ∅ p + degreeOne v s p - v s p)

abbrev cubeFullHessian (a : ℝ) (v : CubeField k) : CubeField k := cubeFullHessianAt (balanced k) a v

theorem cube_full_hessian_action (y : CubeField k) (a : ℝ) (v : CubeField k) :
    cubeFullHessianAt y a v = (2:ℝ) • cubeRowProjectionAt y (fun s j =>
      (∑ t, cubeCost a s t * v t j) - v s j) := by
  simp only [cube_cost_action, cubeFullHessianAt]

private theorem coeff_add_rows (v w : CubeField k) (T : Finset (Fin k)) :
    coeff (v+w) T = coeff v T + coeff w T := by
  funext p
  exact four_add (fun s => v s p) (fun s => w s p) T

private theorem coeff_smul_rows (v : CubeField k) (c : ℝ) (T : Finset (Fin k)) :
    coeff (c • v) T = c • coeff v T := by
  funext p
  exact four_scale c (fun s => v s p) T

theorem cubeFullHessianAt_add (y : CubeField k) (a : ℝ) (v w : CubeField k) :
    cubeFullHessianAt y a (v+w) = cubeFullHessianAt y a v + cubeFullHessianAt y a w := by
  funext s p
  simp only [cubeFullHessianAt, cubeRowProjectionAt, ipVec, coeff_add_rows, degreeOne, Pi.smul_apply,
    smul_eq_mul, Pi.add_apply, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem cubeFullHessianAt_smul (y : CubeField k) (a c : ℝ) (v : CubeField k) :
    cubeFullHessianAt y a (c • v) = c • cubeFullHessianAt y a v := by
  funext s p
  have h (j : Fin k) : (∑ i, sgn (s i) * (c * coeff v {i} j)) =
      c * (∑ i, sgn (s i) * coeff v {i} j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [cubeFullHessianAt, cubeRowProjectionAt, ipVec, coeff_smul_rows, degreeOne, Pi.smul_apply,
    smul_eq_mul, h]
  have hproj : (∑ j, y s j * (a*(c*coeff v ∅ j) + c*(∑ i, sgn (s i)*coeff v {i} j) - c*v s j)) =
      c * ∑ j, y s j * (a*coeff v ∅ j + (∑ i, sgn (s i)*coeff v {i} j) - v s j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hproj]
  ring

theorem cubeFullHessian_add (a : ℝ) (v w : CubeField k) :
    cubeFullHessian a (v+w) = cubeFullHessian a v + cubeFullHessian a w := cubeFullHessianAt_add _ a v w

theorem cubeFullHessian_smul (a c : ℝ) (v : CubeField k) :
    cubeFullHessian a (c • v) = c • cubeFullHessian a v := cubeFullHessianAt_smul _ a c v

private theorem projected_pairing (y v w : CubeField k) (ht : cubeTangentAt y v) (s : Cube k) :
    ipVec (v s) (cubeRowProjectionAt y w s) = ipVec (v s) (w s) := by
  have h (p : Fin k) : v s p * cubeRowProjectionAt y w s p = v s p * w s p -
      ipVec (y s) (w s) * (y s p * v s p) := by
    unfold cubeRowProjectionAt
    ring
  simp only [ipVec, h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change _ - _ * ipVec (y s) (v s) = _
  rw [ht s, mul_zero, sub_zero]

theorem cube_hessian_energy (y : CubeField k) (a : ℝ) (v : CubeField k) (ht : cubeTangentAt y v) :
    (∑ s, ipVec (v s) (cubeFullHessianAt y a v s))/(2*(2:ℝ)^k) =
      (a-1)*energy (coeff v ∅) - higher v := by
  let w : CubeField k := fun s p => a*coeff v ∅ p + degreeOne v s p - v s p
  have hpart (s : Cube k) : ipVec (v s) (cubeFullHessianAt y a v s) = 2 * ipVec (v s) (w s) := by
    calc
      _ = 2 * ipVec (v s) (cubeRowProjectionAt y w s) := by
        simp only [cubeFullHessianAt, Pi.smul_apply, ipVec, smul_eq_mul, Finset.mul_sum, w]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [projected_pairing y v w ht s]
  have hw (s : Cube k) : ipVec (v s) (w s) =
      (∑ t, cubeCost a s t * ∑ p, v s p*v t p) - energy (v s) := by
    have h (p : Fin k) : w s p = (∑ t, cubeCost a s t*v t p)-v s p := by
      rw [cube_cost_action]
    simp only [ipVec, h, mul_sub, Finset.sum_sub_distrib, energy, pow_two]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h₁ := energy_parseval v
  rw [split_degrees] at h₁
  change (∑ s, energy (v s))/(2:ℝ)^k = energy (coeff v ∅) +
    (∑ j, energy (coeff v {j})) + higher v at h₁
  have h₂ : (∑ s, ipVec (v s) (cubeFullHessianAt y a v s)) =
      2*(cubeObjective a v - ∑ s, energy (v s)) := by
    simp only [hpart, hw, ← Finset.mul_sum, Finset.sum_sub_distrib, cubeObjective]
  rw [h₂, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0), sub_div, cubeObjective_eq,
    mul_div_cancel_left₀ _ (by positivity : (2:ℝ)^k ≠ 0), h₁, cubeValue]
  ring

theorem balanced_cube_hessian_energy (a : ℝ) (v : CubeField k) (ht : cubeTangent v) :
    (∑ s, ipVec (v s) (cubeFullHessian a v s))/(2*(2:ℝ)^k) =
      (a-1)*energy (coeff v ∅) - higher v := cube_hessian_energy _ a v ht

private theorem four_balanced_product (A : Finset (Fin k)) (p j : Fin k) :
    four (fun s => balanced k s p * balanced k s j) A =
      (1/(k:ℝ)) * (if A = symmDiff {p} {j} then 1 else 0) := by
  have hs (s : Cube k) : balanced k s p * balanced k s j =
      (1/(k:ℝ))*chi (symmDiff {p} {j}) s := by
    rw [chi_diff]
    simp only [balanced, weighted, chi, Finset.prod_singleton]
    calc
      _ = (Real.sqrt (1/(k:ℝ)))^2 * (sgn (s p)*sgn (s j)) := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  simp only [hs, four_scale, four_character]

private theorem projected_constant_coeff (b : Fin k → ℝ) (A : Finset (Fin k)) (p : Fin k) :
    coeff (cubeProjectedConstant b) A p = (if A = ∅ then b p else 0) -
      (1/(k:ℝ)) * ∑ j : Fin k, if A = symmDiff {p} {j} then b j else 0 := by
  change four (fun s => b p - balanced k s p * ∑ j, balanced k s j * b j) A = _
  rw [four_sub]
  have hc : four (fun _ => b p) A = if A = ∅ then b p else 0 := by
    simpa [four_one, mul_ite] using four_scale (b p) (fun _ => 1) A
  rw [hc]
  have he : (fun s : Cube k => balanced k s p * ∑ j, balanced k s j * b j) =
      fun s => ∑ j, b j * (balanced k s p * balanced k s j) := by
    funext s
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he, four_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by
    rw [four_scale, four_balanced_product]
    split <;> ring

theorem cube_projected_constant_mean (hk : 0 < k) (b : Fin k → ℝ) :
    coeff (cubeProjectedConstant b) ∅ = (((k:ℝ)-1)/k) • b := by
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  funext p
  rw [projected_constant_coeff]
  have h (j : Fin k) : (∅ : Finset (Fin k)) = symmDiff {p} {j} ↔ j = p := by
    rw [eq_comm]
    change symmDiff ({p} : Finset (Fin k)) {j} = ⊥ ↔ j = p
    rw [symmDiff_eq_bot]
    simp [eq_comm]
  simp only [↓reduceIte, h, Finset.sum_ite_eq', mem_univ, Pi.smul_apply, smul_eq_mul]
  field_simp

private theorem singleton_ne_diff_singletons (i p j : Fin k) :
    ({i} : Finset (Fin k)) ≠ symmDiff {p} {j} := by
  by_cases hp : p = j
  · simp [hp]
  intro h
  have hj : j ∈ symmDiff ({p} : Finset (Fin k)) {j} := by simp [Finset.mem_symmDiff, Ne.symm hp]
  have hpp : p ∈ symmDiff ({p} : Finset (Fin k)) {j} := by simp [Finset.mem_symmDiff, hp]
  rw [← h, Finset.mem_singleton] at hj hpp
  exact hp (hpp.trans hj.symm)

theorem projected_constant_degreeOne_zero (b : Fin k → ℝ) : degreeOne (cubeProjectedConstant b) = 0 := by
  funext s p
  simp [degreeOne, projected_constant_coeff, singleton_ne_diff_singletons]

private theorem projected_constant_eigen_of_mean (y : CubeField k) (hy : sphere y)
    (b : Fin k → ℝ) (a c : ℝ)
    (hm : coeff (cubeRowProjectionAt y (fun _ => b)) ∅ = c • b)
    (h0 : degreeOne (cubeRowProjectionAt y (fun _ => b)) = 0) :
    cubeFullHessianAt y a (cubeRowProjectionAt y (fun _ => b)) =
      (2*(a*c-1)) • cubeRowProjectionAt y (fun _ => b) := by
  let v := cubeRowProjectionAt y (fun _ => b)
  have hv : cubeTangentAt y v := cube_projection_tangent_at y _ hy
  funext s p
  have h (j : Fin k) : a*(c*b j) - v s j = (a*c-1)*v s j + (a*c) * (y s j * ipVec (y s) b) := by
    unfold v cubeRowProjectionAt
    ring
  have hw : (∑ j, y s j * v s j) = 0 := hv s
  have hys : (∑ j, (y s j)^2) = 1 := hy s
  have hn (j : Fin k) : y s j * ((a*c-1)*v s j + a*c*(y s j*ipVec (y s) b)) =
        (a*c-1)*(y s j*v s j) + (a*c*ipVec (y s) b)*(y s j)^2 := by ring
  change cubeFullHessianAt y a v s p = (2*(a*c-1))*v s p
  change coeff v ∅ = c • b at hm
  change degreeOne v = 0 at h0
  simp only [cubeFullHessianAt, Pi.smul_apply, smul_eq_mul, cubeRowProjectionAt, hm, h0,
    Pi.zero_apply, add_zero, ipVec]
  simp only [show ipVec (y s) b = ∑ j, y s j*b j from rfl] at h hn
  simp only [h, hn, Finset.sum_add_distrib, ← Finset.mul_sum, hw, hys, mul_zero, zero_add, mul_one]
  ring

/-- The projected constant fields are eigenvectors for every value of the cost parameter. -/
theorem cube_projected_constant_eigen (a : ℝ) (hk : 0 < k) (b : Fin k → ℝ) :
    cubeFullHessian a (cubeProjectedConstant b) =
      (2*(a*((k:ℝ)-1)/k-1)) • cubeProjectedConstant b := by
  have h := projected_constant_eigen_of_mean (balanced k) (balanced_is_sphere hk) b a (((k:ℝ)-1)/k)
    (cube_projected_constant_mean hk b) (projected_constant_degreeOne_zero b)
  rw [← mul_div_assoc] at h
  exact h

theorem weighted_cube_stationary (p : Fin k → ℝ) (a : ℝ) (s : Cube k) (j : Fin k) :
    (∑ t, cubeCost a s t * weighted p t j) = weighted p s j :=
  cube_stationary_of_degreeOne a _ (weighted_mean_zero p) (weighted_degreeOne p) s j

theorem weighted_cube_multiplier (p : Fin k → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1)
    (a : ℝ) (s : Cube k) :
    (∑ j, weighted p s j * (∑ t, cubeCost a s t * weighted p t j)) = 1 := by
  simp only [weighted_cube_stationary]
  simp only [← pow_two]
  change energy (weighted p s) = 1
  rw [weighted_energy p hp, hsum]

def weightedProjectedAxis (p : Fin k → ℝ) (i : Fin k) : CubeField k :=
  cubeRowProjectionAt (weighted p) (fun _ => axis i)

private theorem weighted_axis_apply (p : Fin k → ℝ) (i j : Fin k) (s : Cube k) :
    weightedProjectedAxis p i s j = axis i j - weighted p s j * weighted p s i := by
  simp [weightedProjectedAxis, cubeRowProjectionAt, ipVec, axis, mul_ite]

private theorem weighted_axis_coeff (p : Fin k → ℝ) (i j : Fin k) (A : Finset (Fin k)) :
    coeff (weightedProjectedAxis p i) A j = (if A = ∅ then axis i j else 0) -
      (Real.sqrt (p j) * Real.sqrt (p i)) * (if A = symmDiff {j} {i} then 1 else 0) := by
  have he : (fun s : Cube k => weightedProjectedAxis p i s j) = fun s => axis i j -
      (Real.sqrt (p j) * Real.sqrt (p i)) * chi (symmDiff {j} {i}) s := by
    funext s
    rw [weighted_axis_apply, chi_diff]
    simp only [weighted, chi, Finset.prod_singleton]
    ring
  change four (fun s => weightedProjectedAxis p i s j) A = _
  rw [he, four_sub, four_scale, four_character]
  congr 1
  simpa [four_one, mul_ite] using four_scale (axis i j) (fun _ => 1) A

theorem weighted_axis_mean (p : Fin k → ℝ) (hp : ∀ j, 0 ≤ p j) (i : Fin k) :
    coeff (weightedProjectedAxis p i) ∅ = (1-p i) • axis i := by
  funext j
  rw [weighted_axis_coeff]
  have h : (∅ : Finset (Fin k)) = symmDiff {j} {i} ↔ j = i := by
    rw [eq_comm]
    change symmDiff ({j} : Finset (Fin k)) {i} = ⊥ ↔ j = i
    simp
  by_cases hj : j = i
  · subst j
    simp [axis, Real.mul_self_sqrt (hp i)]
  · simp [h, hj, axis]

theorem weighted_axis_degreeOne_zero (p : Fin k → ℝ) (i : Fin k) :
    degreeOne (weightedProjectedAxis p i) = 0 := by
  funext s j
  simp [degreeOne, weighted_axis_coeff, singleton_ne_diff_singletons]

theorem weighted_projected_axis_eigen (p : Fin k → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1)
    (a : ℝ) (i : Fin k) : cubeFullHessianAt (weighted p) a (weightedProjectedAxis p i) =
      (2*(a*(1-p i)-1)) • weightedProjectedAxis p i := by
  have hy : sphere (weighted p) := fun s => (weighted_energy p hp s).trans hsum
  exact projected_constant_eigen_of_mean (weighted p) hy (axis i) a (1-p i)
    (weighted_axis_mean p hp i) (weighted_axis_degreeOne_zero p i)

private def cubeHessianMap (a : ℝ) : Module.End ℝ (CubeField k) where
  toFun := cubeFullHessian a
  map_add' := cubeFullHessian_add a
  map_smul' c v := cubeFullHessian_smul a c v

private def pureDegreeOne (v : CubeField k) : Prop := coeff v ∅ = 0 ∧ higher v = 0

private theorem pureDegreeOne_hessian (a : ℝ) (v : CubeField k) (hv : pureDegreeOne v) :
    cubeFullHessian a v = 0 := by
  obtain ⟨hb, hh⟩ := hv
  have hl : degreeOne v = v := by
    funext s p
    simpa only [hb, Pi.zero_apply, zero_add] using (affine_of_higher_zero v hh s p).symm
  funext s p
  simp [cubeFullHessianAt, cubeRowProjectionAt, ipVec, hb, hl]

/-- The fields `s ↦ (A+D)yₛ`, with `A` skew and `D` diagonal trace-free. -/
def cubeRotationAndDiagonal (v : CubeField k) : Prop :=
  ∃ U : Mat k k, (∀ i j, i ≠ j → U i j = -U j i) ∧ (∑ i, U i i = 0) ∧
    ∀ s p, v s p = ∑ l, U p l * balanced k s l

private theorem cube_linear_coeff (v : CubeField k) (u : Fin k → Fin k → ℝ)
    (h : ∀ s p, v s p = ∑ l, sgn (s l)*u l p) (A : Finset (Fin k)) (p : Fin k) :
    coeff v A p = ∑ l, if A = {l} then u l p else 0 := by
  change four (fun s => v s p) A = _
  rw [show (fun s => v s p) = fun s => ∑ l, u l p * chi {l} s from funext fun s => by simp [h, chi, mul_comm],
    four_sum]
  simp only [four_scale, four_character, mul_ite, mul_one, mul_zero]

private theorem pureDegreeOne_of_rotationDiagonal (v : CubeField k) (hv : cubeRotationAndDiagonal v) :
    pureDegreeOne v := by
  obtain ⟨U, _, _, hU⟩ := hv
  let u : Fin k → Fin k → ℝ := fun l p => U p l * Real.sqrt (1/(k:ℝ))
  have hf (s : Cube k) (p : Fin k) : v s p = ∑ l, sgn (s l)*u l p := by
    simp only [hU, balanced, weighted, u]
    exact Finset.sum_congr rfl fun l _ => by ring
  refine ⟨?_, higher_zero_of_affine v 0 u (fun s p => by simpa using hf s p)⟩
  funext p
  have hne (l : Fin k) : (∅ : Finset (Fin k)) ≠ {l} := by simp
  simp [cube_linear_coeff v u hf, hne]

private theorem rotationDiagonal_of_pureDegreeOne (hk : 0 < k) (v : CubeField k)
    (ht : cubeTangent v) (hv : pureDegreeOne v) : cubeRotationAndDiagonal v := by
  let u := fun l : Fin k => coeff v {l}
  let c := Real.sqrt (1/(k:ℝ))
  have hc : 0 < c := by
    have h : (0:ℝ) < k := by exact_mod_cast hk
    dsimp [c]
    positivity
  have htr : ∑ i, u i i = 0 := by
    have h := cube_tangent_walsh v hk ht ∅
    have hem (l : Fin k) : symmDiff (∅ : Finset (Fin k)) {l} = {l} := bot_symmDiff _
    simpa only [hem, u] using h
  have hsk (i j : Fin k) (hij : i ≠ j) : u j i = -u i j := by
    have h := cube_tangent_walsh v hk ht {i,j}
    have hp (l : Fin k) : coeff v (symmDiff {i,j} {l}) l =
        (if l = i then u j i else 0) + (if l = j then u i j else 0) := by
      rw [symmDiff_comm, singleton_diff_pair i j l hij]
      by_cases hi : l = i
      · subst l; simp [u, hij]
      · by_cases hj : l = j
        · subst l; simp [u, Ne.symm hij]
        · have hz : coeff v {i,j,l} = 0 := (higher_zero_iff v).mp hv.2 _ (by simp [hij, Ne.symm hi, Ne.symm hj])
          simp [hi, hj, hz]
    simp only [hp, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true] at h
    linarith
  refine ⟨fun i j => u j i/c, ?_, ?_, ?_⟩
  · intro i j hij
    change u j i/c = -(u i j/c)
    rw [hsk i j hij, neg_div]
  · change (∑ i, u i i/c) = 0
    rw [← Finset.sum_div, htr, zero_div]
  · intro s p
    have h := affine_of_higher_zero v hv.2 s p
    rw [hv.1, Pi.zero_apply, zero_add, degreeOne] at h
    rw [h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change sgn (s l) * u l p = u l p/c*(sgn (s l)*c)
    field_simp [hc.ne']

private theorem hess_zero_energy (a : ℝ) (v : CubeField k) (ht : cubeTangent v)
    (hz : cubeFullHessian a v = 0) : (a-1)*energy (coeff v ∅) - higher v = 0 := by
  simpa [hz, ipVec] using (balanced_cube_hessian_energy a v ht).symm

theorem cube_hessian_subcritical_kernel (hk : 2 ≤ k) (a : ℝ) (ha : a < (k:ℝ)/((k:ℝ)-1))
    (v : CubeField k) (ht : cubeTangent v) :
    cubeFullHessian a v = 0 ↔ cubeRotationAndDiagonal v := by
  constructor
  · intro h
    have hs := hess_zero_energy a v ht h
    have hd := balanced_cube_tangent_dispersion v hk ht
    have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hk1 : 0 < (k:ℝ)-1 := by linarith
    have ha' := (lt_div_iff₀ hk1).mp ha
    have hb : energy (coeff v ∅) = 0 := by
      by_contra hn
      have hp : 0 < energy (coeff v ∅) := lt_of_le_of_ne (energy_nonneg _) (Ne.symm hn)
      have hlt : ((k:ℝ)-1)*(a-1) < 1 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right hlt hp, congrArg (fun t : ℝ => ((k:ℝ)-1)*t) hs]
    have hh : higher v = 0 := by rw [hb, mul_zero] at hs; linarith
    exact rotationDiagonal_of_pureDegreeOne (by omega) v ht ⟨(energy_zero_iff _).mp hb, hh⟩
  · intro h
    exact pureDegreeOne_hessian a v (pureDegreeOne_of_rotationDiagonal v h)

theorem cube_hessian_critical_kernel (hk : 2 ≤ k) (v : CubeField k) (ht : cubeTangent v) :
    cubeFullHessian ((k:ℝ)/((k:ℝ)-1)) v = 0 ↔
    ∃ (w : CubeField k) (b : Fin k → ℝ), cubeRotationAndDiagonal w ∧
      v = w + cubeProjectedConstant b := by
  let a := (k:ℝ)/((k:ℝ)-1)
  let c := ((k:ℝ)-1)/k
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : 0 < (k:ℝ)-1 := by linarith
  have hkp : (0:ℝ) < k := by linarith
  have hc : 0 < c := div_pos hk1 hkp
  have hzero (b : Fin k → ℝ) : cubeFullHessian a (cubeProjectedConstant b) = 0 := by
    rw [cube_projected_constant_eigen a (by omega)]
    have h : a*((k:ℝ)-1)/k = 1 := by dsimp [a]; field_simp
    rw [h, sub_self, mul_zero, zero_smul]
  constructor
  · intro hz
    let b := c⁻¹ • coeff v ∅
    let w := v - cubeProjectedConstant b
    have hpm : coeff (cubeProjectedConstant b) ∅ = coeff v ∅ := by
      rw [cube_projected_constant_mean (by omega)]
      change c • (c⁻¹ • coeff v ∅) = _
      rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    have hw0 : coeff w ∅ = 0 := by
      funext p
      change four (fun s => v s p - cubeProjectedConstant b s p) ∅ = 0
      rw [four_sub]
      change coeff v ∅ p - coeff (cubeProjectedConstant b) ∅ p = 0
      rw [hpm, sub_self]
    have hwt : cubeTangent w := by
      intro s
      have hproj := cube_projection_tangent (by omega : 0 < k) (fun _ => b) s
      change ipVec (balanced k s) (cubeProjectedConstant b s) = 0 at hproj
      simp only [w, ipVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr ((ht s).trans hproj.symm)
    have hwz : cubeFullHessian a w = 0 := by
      change cubeHessianMap a (v-cubeProjectedConstant b) = 0
      rw [map_sub]
      change cubeFullHessian a v - cubeFullHessian a (cubeProjectedConstant b) = 0
      rw [hz, hzero, sub_zero]
    have h := hess_zero_energy a w hwt hwz
    have hwh : higher w = 0 := by simp [hw0, energy] at h; exact h
    refine ⟨w, b, rotationDiagonal_of_pureDegreeOne (by omega) w hwt ⟨hw0,hwh⟩, ?_⟩
    simp [w]
  · rintro ⟨w,b,hw,he⟩
    rw [he, cubeFullHessian_add, pureDegreeOne_hessian a w (pureDegreeOne_of_rotationDiagonal w hw),
      hzero, add_zero]

private theorem balanced_antipode (s : Cube k) (p : Fin k) : balanced k (antipode s) p = -balanced k s p := by
  change sgn (!(s p)) * _ = -(sgn (s p) * _)
  cases s p <;> simp [sgn]

theorem cube_rotationDiagonal_odd (v : CubeField k) (h : cubeRotationAndDiagonal v) : oddRows v := by
  obtain ⟨U, _, _, hU⟩ := h
  intro s p
  simp only [hU, balanced_antipode, mul_neg, Finset.sum_neg_distrib]

theorem cube_projectedConstant_even (b : Fin k → ℝ) (s : Cube k) (p : Fin k) :
    cubeProjectedConstant b (antipode s) p = cubeProjectedConstant b s p := by
  simp [cubeProjectedConstant, cubeRowProjectionAt, ipVec, balanced_antipode, neg_mul, Finset.sum_neg_distrib]

theorem cube_critical_blocks_orthogonal (w : CubeField k) (hw : cubeRotationAndDiagonal w) (b : Fin k → ℝ) :
    ∑ s, ipVec (w s) (cubeProjectedConstant b s) = 0 := by
  have h := Equiv.sum_comp (antipode (k := k)) (fun s => ipVec (w s) (cubeProjectedConstant b s))
  change (∑ s, ipVec (w (antipode s)) (cubeProjectedConstant b (antipode s))) = _ at h
  have ho (s : Cube k) (p : Fin k) : w (antipode s) p = -w s p := cube_rotationDiagonal_odd w hw s p
  simp only [ipVec, ho, cube_projectedConstant_even, neg_mul,
    Finset.sum_neg_distrib] at h ⊢
  linarith

def projectedConstantFieldMap (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] CubeField k where
  toFun := cubeProjectedConstant
  map_add' b d := by
    funext s p
    simp only [cubeProjectedConstant, cubeRowProjectionAt, ipVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c b := by
    funext s p
    simp only [cubeProjectedConstant, cubeRowProjectionAt, ipVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h : (∑ j, balanced k s j*(c*b j)) = c * ∑ j, balanced k s j*b j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h]
    ring

private theorem projectedConstantFieldMap_injective (hk : 2 ≤ k) :
    Function.Injective (projectedConstantFieldMap k) := by
  intro b d h
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hc : ((k:ℝ)-1)/k ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
  have hh : cubeProjectedConstant b = cubeProjectedConstant d := h
  have he := congrArg (fun v : CubeField k => coeff v ∅) hh
  rw [cube_projected_constant_mean (by omega), cube_projected_constant_mean (by omega)] at he
  funext p
  exact mul_left_cancel₀ hc (congrFun he p)

theorem cube_projected_constant_dimension (hk : 2 ≤ k) :
    Module.finrank ℝ (LinearMap.range (projectedConstantFieldMap k)) = k := by
  rw [LinearMap.finrank_range_of_inj (projectedConstantFieldMap_injective hk),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem cube_critical_decomposition_unique (hk : 2 ≤ k)
    (w₁ w₂ : CubeField k) (h₁ : cubeRotationAndDiagonal w₁) (h₂ : cubeRotationAndDiagonal w₂)
    (b₁ b₂ : Fin k → ℝ) (he : w₁ + cubeProjectedConstant b₁ = w₂ + cubeProjectedConstant b₂) :
    w₁ = w₂ ∧ b₁ = b₂ := by
  have h := congrArg (fun v => coeff v ∅) he
  rw [coeff_add_rows, coeff_add_rows, (pureDegreeOne_of_rotationDiagonal w₁ h₁).1,
    (pureDegreeOne_of_rotationDiagonal w₂ h₂).1, zero_add, zero_add,
    cube_projected_constant_mean (by omega), cube_projected_constant_mean (by omega)] at h
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hc : ((k:ℝ)-1)/k ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
  have hb : b₁ = b₂ := by
    funext p
    exact mul_left_cancel₀ hc (congrFun h p)
  exact ⟨add_right_cancel (hb ▸ he), hb⟩

theorem balanced_cube_tangent_dispersion_sharp (hk : 2 ≤ k) :
    ∃ v : CubeField k, cubeTangent v ∧ 0 < energy (coeff v ∅) ∧
      energy (coeff v ∅) = ((k:ℝ)-1) * higher v := by
  let p : Fin k := ⟨0, by omega⟩
  let b : Fin k → ℝ := fun j => if j = p then 1 else 0
  let v := cubeProjectedConstant b
  have hv : cubeTangent v := cube_projection_tangent (by omega) _
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : 0 < (k:ℝ)-1 := by linarith
  have hkp : 0 < (k:ℝ) := by linarith
  have hc : 0 < ((k:ℝ)-1)/k := div_pos hk1 hkp
  have hb : 0 < energy (coeff v ∅) := by
    apply lt_of_le_of_ne (energy_nonneg _)
    intro h
    have hp := congrFun ((energy_zero_iff _).mp h.symm) p
    change coeff (cubeProjectedConstant b) ∅ p = 0 at hp
    rw [cube_projected_constant_mean (by omega)] at hp
    simp [b, hc.ne'] at hp
  let a := (k:ℝ)/((k:ℝ)-1)
  have he := cube_projected_constant_eigen a (by omega) b
  have haq : a*((k:ℝ)-1)/k = 1 := by dsimp [a]; field_simp
  rw [haq, sub_self, mul_zero, zero_smul] at he
  have h := hess_zero_energy a v hv he
  have hA : a-1 = 1/((k:ℝ)-1) := by dsimp [a]; field_simp; ring
  rw [hA, one_div_mul_eq_div, sub_eq_zero] at h
  exact ⟨v,hv,hb, (div_eq_iff hk1.ne').mp h |>.trans (mul_comm _ _)⟩

#print axioms balanced_cube_hessian_energy
#print axioms cube_projected_constant_eigen
#print axioms cube_hessian_subcritical_kernel
#print axioms cube_hessian_critical_kernel
#print axioms balanced_cube_tangent_dispersion_sharp

end Paper11
