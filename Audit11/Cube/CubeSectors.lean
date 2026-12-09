import Audit11.Cube.CubeGeometry

/-!
Module `Audit11.Cube.CubeSectors`: Sector decomposition of the cube.

See `Audit11/Cube/README.md` for the group layout.
-/

open Finset
namespace Paper11
noncomputable section
variable {k : ℕ}

theorem value_nonneg (x : Cube k → Fin k → ℝ) {a : ℝ} (ha : 0≤a) : 0≤cubeValue a x :=
  add_nonneg (mul_nonneg ha (energy_nonneg _)) (Finset.sum_nonneg fun _ _ => energy_nonneg _)

theorem mass_split (x : Cube k → Fin k → ℝ) (hx : sphere x) :
    energy (coeff x ∅) + (∑ i, energy (coeff x {i})) + higher x = 1 := by
  have entire := energy_parseval x
  change (∀ s, energy (x s)=1) at hx
  rw [split_degrees] at entire
  simpa [hx,Fintype.card_pi,higher] using entire.symm

theorem value_upper (x : Cube k → Fin k → ℝ) (hx : sphere x) (a : ℝ) :
    cubeValue a x ≤ max 1 a := by
  have hm := mass_split x hx
  have hB := energy_nonneg (coeff x ∅)
  have hH := higher_nonneg x
  have hE : 0≤∑ i, energy (coeff x {i}) := Finset.sum_nonneg fun _ _ => energy_nonneg _
  unfold cubeValue
  rcases le_total a 1 with h|h
  · rw [max_eq_left h]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hB]
  · rw [max_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hE hH)]

theorem extremal_spectral_support (x : Cube k → Fin k → ℝ) (hx : sphere x) (a : ℝ) :
    (a<1 → (cubeValue a x=1 ↔ energy (coeff x ∅)=0 ∧ higher x=0)) ∧
    (1<a → (cubeValue a x=a ↔ (∑ i, energy (coeff x {i}))=0 ∧ higher x=0)) ∧
    (cubeValue 1 x=1 ↔ higher x=0) := by
  have h := mass_split x hx
  have b := energy_nonneg (coeff x ∅)
  have c := higher_nonneg x
  have e : 0≤∑ i, energy (coeff x {i}) := sum_nonneg fun _ _ => energy_nonneg _
  unfold cubeValue
  refine ⟨fun ha => ?_,fun ha => ?_,?_⟩
  · constructor
    · intro eq
      have zeroB : energy (coeff x ∅)=0 := by
        by_contra! hn
        nlinarith [mul_pos (sub_pos.mpr ha) (lt_of_le_of_ne b (Ne.symm hn))]
      rw [zeroB,mul_zero,zero_add] at eq
      exact ⟨zeroB,by linarith⟩
    · rintro ⟨hb,hH⟩
      rw [hb,mul_zero,zero_add]
      linarith
  · constructor
    · intro eq
      have bnd : energy (coeff x ∅)≤1 := by linarith
      have sumZero : (∑ i, energy (coeff x {i})) + higher x=0 := by
        by_contra! hne
        have pos : 0 < (∑ i, energy (coeff x {i})) + higher x :=
          lt_of_le_of_ne (add_nonneg e c) (Ne.symm hne)
        nlinarith [mul_pos (sub_pos.mpr ha) pos]
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨he,hc⟩
      have hb : energy (coeff x ∅)=1 := by linarith
      simp [hb,he]
  · simp only [one_mul]
    constructor <;> intro hh <;> linarith

def characterRows (A : Finset (Fin k)) (j₀ : Fin k) (s : Cube k) (j : Fin k) :=
  if j=j₀ then chi A s else 0

theorem chi_square (A : Finset (Fin k)) (s : Cube k) : chi A s^2=1 := by
  unfold chi
  rw [← Finset.prod_pow]
  simp [sgn_square]

theorem characterRows_sphere (A : Finset (Fin k)) (j₀ : Fin k) :
    sphere (characterRows A j₀) := by
  intro s
  simp [energy,characterRows,ite_pow,chi_square]

theorem characterRows_energy (A B : Finset (Fin k)) (j₀ : Fin k) :
    energy (coeff (characterRows A j₀) B) = if B=A then 1 else 0 := by
  have e (j : Fin k) : coeff (characterRows A j₀) B j =
      if j=j₀ then (if B=A then 1 else 0) else 0 := by
    by_cases hj : j=j₀
    · simpa [hj,characterRows,four,coeff] using four_character B A
    · simp [hj,characterRows,coeff]
  simp only [energy,e]
  by_cases h : B=A <;> simp [h,ite_pow]

theorem global_cube_range (hk : 2≤k) (a : ℝ) (ha : 0<a) :
    IsLeast {v | ∃ x : Cube k → Fin k → ℝ, sphere x ∧ v=cubeValue a x} 0 ∧
    IsGreatest {v | ∃ x : Cube k → Fin k → ℝ, sphere x ∧ v=cubeValue a x} (max 1 a) := by
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have ne : i≠j := by intro h; have e := congrArg Fin.val h; simp [i,j] at e
  have smaller : ({i,j} : Finset (Fin k)).card=2 := by simp [ne]
  constructor
  · refine ⟨⟨characterRows {i,j} i,characterRows_sphere _ _,?_⟩,?_⟩
    · have not0 : (∅ : Finset (Fin k)) ≠ {i,j} := by intro e; rw [← e] at smaller; simp at smaller
      have not1 (l : Fin k) : ({l} : Finset (Fin k)) ≠ {i,j} := by intro e; rw [← e] at smaller; simp at smaller
      simp [cubeValue,characterRows_energy,not0,not1]
    · rintro v ⟨x,_,rfl⟩
      exact value_nonneg x ha.le
  · refine ⟨?_,?_⟩
    · rcases le_total a 1 with h|h
      · refine ⟨characterRows {i} i,characterRows_sphere _ _,?_⟩
        simp [cubeValue,characterRows_energy,max_eq_left h]
      · refine ⟨characterRows ∅ i,characterRows_sphere _ _,?_⟩
        simp [cubeValue,characterRows_energy,max_eq_right h]
    · rintro v ⟨x,hx,rfl⟩
      exact value_upper x hx a

def antipode : Equiv.Perm (Cube k) where
  toFun s i := !(s i)
  invFun s i := !(s i)
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

def oddRows (x : Cube k → Fin k → ℝ) := ∀ s j, x (antipode s) j = -x s j

theorem odd_mean (x : Cube k → Fin k → ℝ) (hx : oddRows x) : coeff x ∅=0 := by
  funext j
  have sum := Equiv.sum_comp (antipode (k:=k)) (fun s => x s j)
  change (∑ s, x (antipode s) j) = ∑ s, x s j at sum
  simp only [show (fun s => x (antipode s) j) = (fun s => -x s j) from funext fun s => hx s j,
    Finset.sum_neg_distrib] at sum
  have h : ∑ s, x s j=0 := by linarith
  simp [coeff,chi,h]

theorem odd_value (x : Cube k → Fin k → ℝ) (hx : sphere x) (ho : oddRows x) (a : ℝ) :
    cubeValue a x = 1-higher x := by
  rw [value_dispersion x hx,odd_mean x ho]
  simp [energy]

#print axioms global_cube_range
#print axioms extremal_spectral_support
#print axioms odd_value
theorem energy_zero_iff (v : Fin k → ℝ) : energy v=0 ↔ v=0 := by
  constructor
  · intro h
    have e := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (i : Fin k) (_ : i ∈ univ) => sq_nonneg (v i))).mp h
    funext i
    exact sq_eq_zero_iff.mp (e i (mem_univ i))
  · rintro rfl
    simp [energy]

theorem higher_zero_iff (x : Cube k → Fin k → ℝ) :
    higher x=0 ↔ ∀ A : Finset (Fin k), 2≤A.card → coeff x A=0 := by
  classical
  unfold higher
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun A (_ : A ∈ univ) => by
    split
    · exact energy_nonneg _
    · rfl)]
  simp only [mem_univ,true_implies]
  constructor
  · intro h A hA
    apply (energy_zero_iff _).1
    simpa [hA] using h A
  · intro h A
    by_cases hA : 2≤A.card <;> simp [hA,h,energy]

theorem affine_of_higher_zero (x : Cube k → Fin k → ℝ) (hz : higher x=0) :
    ∀ s j, x s j = coeff x ∅ j + degreeOne x s j := by
  intro s j
  have e := inversion (fun s => x s j) s
  change (∑ A, coeff x A j * chi A s) = x s j at e
  rw [split_degrees] at e
  have vanish : ∀ A : Finset (Fin k),
      (if 2≤A.card then coeff x A j * chi A s else 0)=0 := by
    intro A
    split
    · rename_i h
      simp [(higher_zero_iff x).1 hz A h]
    · rfl
  simp only [vanish,Finset.sum_const_zero,add_zero] at e
  have e0 : chi (∅ : Finset (Fin k)) s=1 := by simp [chi]
  have e1 : (∑ i, coeff x {i} j*chi {i} s) = degreeOne x s j := by
    unfold degreeOne
    exact Finset.sum_congr rfl fun i _ => by simp [chi,mul_comm]
  rw [e0,mul_one,e1] at e
  exact e.symm

theorem higher_zero_of_affine (x : Cube k → Fin k → ℝ)
    (b : Fin k → ℝ) (u : Fin k → Fin k → ℝ)
    (hx : ∀ s j, x s j = b j + ∑ i, sgn (s i)*u i j) : higher x=0 := by
  classical
  refine (higher_zero_iff x).2 fun A hA => ?_
  funext j
  have ne0 : A≠∅ := by rintro rfl; simp at hA
  have ne1 (i : Fin k) : A≠{i} := by rintro rfl; simp at hA
  have exact : (fun s => x s j) =
      fun s => b j*chi ∅ s + ∑ i, u i j*chi {i} s := by
    funext s
    simp [hx,chi,mul_comm]
  change four (fun s => x s j) A = 0
  rw [exact,four_add,four_scale,four_character,four_sum]
  simp only [four_scale,four_character,ne0,ne1,ite_false,mul_zero,Finset.sum_const_zero,add_zero]

theorem odd_unit_row_trajectory (y v : Cube k → Fin k → ℝ) (hy : oddRows y)
    (hv : oddRows v) (t : ℝ) :
    oddRows (fun s j =>
      let r := Real.sqrt (energy (v s))
      Real.cos (r*t)*y s j + (if r=0 then t else Real.sin (r*t)/r)*v s j) := by
  intro s j
  have eq : energy (v (antipode s)) = energy (v s) := by
    simp [energy,show ∀ l, v (antipode s) l = -v s l from hv s]
  simp only [eq,hy s j,hv s j,mul_neg,neg_add_rev]
  ring

#print axioms affine_of_higher_zero
#print axioms higher_zero_of_affine
#print axioms odd_unit_row_trajectory
def rowGeodesic (y v : Cube k → Fin k → ℝ) (t : ℝ) (s : Cube k) (j : Fin k) :=
  let r := Real.sqrt (energy (v s))
  Real.cos (r*t)*y s j + (if r=0 then t else Real.sin (r*t)/r)*v s j

theorem rowGeodesic_sphere (y v : Cube k → Fin k → ℝ) (hy : sphere y)
    (hv : ∀ s, ∑ j, y s j*v s j=0) (t : ℝ) : sphere (rowGeodesic y v t) := by
  intro s
  let r := Real.sqrt (energy (v s))
  have rsq : r^2=energy (v s) := Real.sq_sqrt (energy_nonneg _)
  have hY : ∑ j, (y s j)^2=1 := hy s
  by_cases e : r=0
  · have ez : energy (v s)=0 := by rw [← rsq,e]; simp
    have vz := (energy_zero_iff _).mp ez
    have rows : rowGeodesic y v t s = y s := by
      funext j
      change Real.cos (r*t)*y s j + (if r=0 then t else Real.sin (r*t)/r)*v s j = _
      have vj := congrFun vz j
      simp [e,vj]
    rw [rows]
    exact hy s
  · let c := Real.cos (r*t)
    let d := Real.sin (r*t)/r
    have point (j : Fin k) : (rowGeodesic y v t s j)^2 =
        c^2*(y s j)^2+(2*c*d)*(y s j*v s j)+d^2*(v s j)^2 := by
      unfold rowGeodesic
      change (c*y s j+(if r=0 then t else d)*v s j)^2 = _
      rw [if_neg e]
      ring
    simp only [energy,point,sum_add_distrib,← Finset.mul_sum,hY,hv,mul_one,mul_zero,add_zero]
    change c^2+d^2*energy (v s)=1
    rw [← rsq,← mul_pow,show d*r = Real.sin (r*t) from div_mul_cancel₀ _ e]
    exact Real.cos_sq_add_sin_sq _

theorem odd_geodesic_nonascent (hk : 0<k) (v : Cube k → Fin k → ℝ)
    (ho : oddRows v) (ht : ∀ s, ∑ j, balanced k s j*v s j=0) (a t : ℝ) :
    cubeValue a (rowGeodesic (balanced k) v t) ≤ 1 := by
  have oddBase : oddRows (balanced k) := by
    intro s j
    change sgn (!(s j))*_ = -(sgn (s j)*_)
    cases s j <;> simp [sgn]
  have hh := rowGeodesic_sphere (balanced k) v (balanced_is_sphere hk) ht t
  rw [odd_value _ hh (odd_unit_row_trajectory _ _ oddBase ho t)]
  linarith [higher_nonneg (rowGeodesic (balanced k) v t)]

#print axioms odd_geodesic_nonascent
end
end Paper11
