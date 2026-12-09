import Audit11.Cube.CubeObjective
import Audit11.Cube.CubeCritical

/-!
Module `Audit11.Cube.CubeGeometry`: Geometry of the cube.

See `Audit11/Cube/README.md` for the group layout.
-/

open Finset
namespace Paper11
noncomputable section
variable {k : ℕ}

theorem balanced_is_sphere (hk : 0<k) : sphere (balanced k) := by
  intro s
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [balanced,weighted_energy _ (fun _ => by positivity)]
  simp [hk']

theorem cubeCost_eq_projectors (hk : 0<k) (a : ℝ) (s t : Cube k) :
    cubeCost a s t = a/(2:ℝ)^k + (k:ℝ)/(2:ℝ)^k * ∑ j, balanced k s j*balanced k t j := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hs := Real.sq_sqrt (show 0≤1/(k:ℝ) by positivity)
  have prod (j : Fin k) :
      balanced k s j*balanced k t j = (1/(k:ℝ))*(sgn (s j)*sgn (t j)) := by
    simp only [balanced,weighted]
    calc _ = (Real.sqrt (1/(k:ℝ)))^2*(sgn (s j)*sgn (t j)) := by ring
      _ = _ := by rw [hs]
  simp only [cubeCost,prod,← Finset.mul_sum]
  field_simp

def residual (x : Cube k → Fin k → ℝ) (s : Cube k) (j : Fin k) :=
  x s j-degreeOne x s j

theorem four_sub (f g : Cube k → ℝ) (A : Finset (Fin k)) :
    four (fun s => f s-g s) A = four f A-four g A := by
  simp [four,mul_sub,Finset.sum_sub_distrib,sub_div]

theorem four_sum {ι : Type*} (S : Finset ι) (f : ι → Cube k → ℝ) (A : Finset (Fin k)) :
    four (fun s => ∑ i ∈ S, f i s) A = ∑ i ∈ S, four (f i) A := by
  simp only [four,← Finset.sum_div,Finset.mul_sum]
  exact congrArg (fun t : ℝ => t/(2:ℝ)^k) Finset.sum_comm

theorem degreeOne_coeff (x : Cube k → Fin k → ℝ) (A : Finset (Fin k)) (j : Fin k) :
    coeff (degreeOne x) A j = if A.card=1 then coeff x A j else 0 := by
  classical
  change four (fun s => ∑ i, sgn (s i)*coeff x {i} j) A = _
  rw [four_sum]
  have e (i : Fin k) : four (fun s => sgn (s i)*coeff x {i} j) A =
      if A={i} then coeff x {i} j else 0 := by
    rw [show (fun s => sgn (s i)*coeff x {i} j) = fun s => coeff x {i} j*chi {i} s from
      funext fun s => by simp [chi,mul_comm]]
    rw [four_scale,four_character,mul_ite,mul_one,mul_zero]
  simp only [e]
  by_cases h : A.card=1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    simp
  · have noEq (i : Fin k) : A ≠ {i} := by rintro rfl; simp at h
    simp [noEq,h]

theorem residual_coeff (x : Cube k → Fin k → ℝ) (A : Finset (Fin k)) (j : Fin k) :
    coeff (residual x) A j = if A.card=1 then 0 else coeff x A j := by
  change four (fun s => x s j-degreeOne x s j) A = _
  rw [four_sub,show four (fun s => degreeOne x s j) A = _ from degreeOne_coeff x A j]
  change coeff x A j - _ = _
  split <;> simp_all

theorem energy_parseval (x : Cube k → Fin k → ℝ) :
    (∑ s, energy (x s))/(2:ℝ)^k = ∑ A : Finset (Fin k), energy (coeff x A) := by
  unfold energy
  rw [Finset.sum_comm (f:=fun s j => x s j^2),Finset.sum_comm (f:=fun A j => coeff x A j^2),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [pow_two,four,coeff] using (parseval_pair (fun s => x s j) (fun s => x s j)).symm

theorem residual_energy (x : Cube k → Fin k → ℝ) :
    (∑ s, energy (residual x s))/(2:ℝ)^k = energy (coeff x ∅) + higher x := by
  rw [energy_parseval,split_degrees]
  have e (A : Finset (Fin k)) : energy (coeff (residual x) A) =
      if A.card=1 then 0 else energy (coeff x A) := by
    simp only [energy,residual_coeff]
    split <;> simp_all
  simp only [e,Finset.card_empty,Finset.card_singleton,zero_ne_one,ite_false,ite_true,
    Finset.sum_const_zero,add_zero,higher]
  congr 1
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : 2≤A.card
  · simp [h,show A.card ≠ 1 by omega]
  · simp [h]

theorem cube_value_dispersion_full (x : Cube k → Fin k → ℝ) (hx : sphere x) (a : ℝ) :
    (cubeObjective a x ≤ (2:ℝ)^k) ↔
    ((2:ℝ)^k * (energy (coeff x ∅) + higher x) ≥
      (2:ℝ)^k*a*energy (coeff x ∅)) := by
  have hN : 0<(2:ℝ)^k := by positivity
  rw [cubeObjective_eq]
  have normed : ((2:ℝ)^k * cubeValue a x ≤ (2:ℝ)^k) ↔ cubeValue a x ≤ 1 := by
    simpa only [mul_one] using
      (mul_le_mul_iff_of_pos_left hN : (2:ℝ)^k * cubeValue a x ≤ (2:ℝ)^k * 1 ↔ _)
  rw [normed,dispersion_iff x hx,mul_assoc]
  change _ ↔ (2:ℝ)^k * (a * energy (coeff x ∅)) ≤ (2:ℝ)^k * (energy (coeff x ∅) + higher x)
  rw [mul_le_mul_iff_of_pos_left hN]
  constructor <;> intro h <;> linarith

#print axioms cubeCost_eq_projectors
#print axioms residual_energy
#print axioms cube_value_dispersion_full
theorem energy_nonneg (v : Fin k → ℝ) : 0≤energy v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem higher_nonneg (x : Cube k → Fin k → ℝ) : 0≤higher x := by
  unfold higher
  apply Finset.sum_nonneg
  intro A _
  split
  · exact energy_nonneg _
  · rfl

theorem no_common_subcritical_neighborhood (hk : 2≤k) (ε : ℝ) (hε : 0<ε) :
    ∃ a : ℝ, 1<a ∧ a<(k:ℝ)/((k:ℝ)-1) ∧
      ∃ x : Cube k → Fin k → ℝ, sphere x ∧ nearCube ε x (balanced k) ∧ 1<cubeValue a x := by
  let ac := (k:ℝ)/((k:ℝ)-1)
  have kr : (2:ℝ)≤k := by exact_mod_cast hk
  have ac1 : 1<ac := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  let j₀ : Fin k := ⟨0,by omega⟩
  obtain ⟨x,_,hx,_,near,_,hi,_⟩ := endpoint_saddle hk j₀ ε hε
  let B := energy (coeff x ∅)
  let H := higher x
  have changeVal (a : ℝ) : cubeValue a x = 1+(a-1)*B-H := value_dispersion x hx a
  have margin : H<(ac-1)*B := by
    change 1<cubeValue ac x at hi
    rw [changeVal] at hi
    linarith
  have H0 : 0≤H := higher_nonneg x
  have B0 : 0<B := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ac1.le) h))
      (H0.trans_lt margin)
  let ratio := 1+H/B
  have r1 : 1≤ratio := by dsimp [ratio]; linarith [div_nonneg H0 B0.le]
  have rc : ratio<ac := by
    have h := (div_lt_iff₀ B0).2 margin
    dsimp [ratio]
    linarith
  let a := (ratio+ac)/2
  have ah : ratio<a := by dsimp [a]; linarith
  refine ⟨a,r1.trans_lt ah,by dsimp [a]; linarith,x,hx,near,?_⟩
  have ha : H < (a-1)*B := (div_lt_iff₀ B0).1 (by dsimp [ratio] at ah; linarith)
  rw [changeVal]
  linarith

theorem endpoint_saddle_matrix (hk : 2≤k) (ε : ℝ) (hε : 0<ε) :
    ∃ plus minus : Cube k → Fin k → ℝ, sphere plus ∧ sphere minus ∧
      nearCube ε plus (balanced k) ∧ nearCube ε minus (balanced k) ∧
      (2:ℝ)^k < cubeObjective ((k:ℝ)/((k:ℝ)-1)) plus ∧
      cubeObjective ((k:ℝ)/((k:ℝ)-1)) minus < (2:ℝ)^k := by
  obtain ⟨plus,minus,hp,hm,hpn,hmn,hi,lo⟩ :=
    endpoint_saddle hk ⟨0,by omega⟩ ε hε
  have hN : 0<(2:ℝ)^k := by positivity
  refine ⟨plus,minus,hp,hm,hpn,hmn,?_,?_⟩
  · rw [cubeObjective_eq]
    simpa using mul_lt_mul_of_pos_left hi hN
  · rw [cubeObjective_eq]
    simpa using mul_lt_mul_of_pos_left lo hN

theorem critical_path_objective (hk : 2≤k) (j₀ : Fin k) {v : ℝ} (hv : |v|<1) :
    cubeObjective ((k:ℝ)/((k:ℝ)-1)) (criticalPath j₀ v) - (2:ℝ)^k =
      (2:ℝ)^k/((k:ℝ)-1)*v*(Real.sin v)^2 := by
  rw [cubeObjective_eq,← mul_sub_one]
  rw [(critical_path_exact hk j₀ hv).2]
  ring

theorem acute_counterexample_matrix (hk : 2≤k) (a : ℝ) (ha : 1<a) :
    ∃ x : Cube k → Fin k → ℝ, sphere x ∧
      (∀ s, 0 < ∑ j, balanced k s j*x s j) ∧ (2:ℝ)^k < cubeObjective a x := by
  obtain ⟨x,hx,hAcute,hxv⟩ := acute_counterexample hk ⟨0,by omega⟩ a ha
  refine ⟨x,hx,hAcute,?_⟩
  rw [cubeObjective_eq]
  simpa using mul_lt_mul_of_pos_left hxv (show 0<(2:ℝ)^k by positivity)

#print axioms critical_path_objective
#print axioms endpoint_saddle_matrix
#print axioms acute_counterexample_matrix
#print axioms no_common_subcritical_neighborhood
theorem mean_energy (x : Cube k → Fin k → ℝ) :
    energy (fun j => ∑ s, x s j) = ((2:ℝ)^k)^2 * energy (coeff x ∅) := by
  have hn : (2:ℝ)^k ≠ 0 := by positivity
  have c (j : Fin k) : (∑ s, x s j) = (2:ℝ)^k * coeff x ∅ j := by
    simp only [coeff,chi,prod_empty,one_mul]
    field_simp
  unfold energy
  have terms (j : Fin k) : (∑ s, x s j)^2 = ((2:ℝ)^k)^2*(coeff x ∅ j)^2 := by rw [← mul_pow,← c]
  simp only [terms,Finset.mul_sum]

theorem degreeOne_is_projection (x : Cube k → Fin k → ℝ) :
    degreeOne (degreeOne x) = degreeOne x := by
  funext s j
  change (∑ i, sgn (s i)*coeff (degreeOne x) {i} j) = ∑ i, sgn (s i)*coeff x {i} j
  apply Finset.sum_congr rfl
  intro i _
  rw [degreeOne_coeff]
  simp

theorem matrix_dispersion_iff (x : Cube k → Fin k → ℝ) (hx : sphere x) (a : ℝ) :
    (cubeObjective a x ≤ (2:ℝ)^k) ↔
      (a/(2:ℝ)^k)*energy (fun j => ∑ s, x s j) ≤ ∑ s, energy (residual x s) := by
  rw [cube_value_dispersion_full x hx, mean_energy]
  have hn : (2:ℝ)^k ≠ 0 := by positivity
  have hr : (∑ s, energy (residual x s)) = (2:ℝ)^k*(energy (coeff x ∅)+higher x) := by
    rw [mul_comm]
    exact (div_eq_iff hn).mp (residual_energy x)
  rw [hr]
  change (2:ℝ)^k*a*energy (coeff x ∅) ≤ _ ↔ _
  have same : a / (2:ℝ)^k * (((2:ℝ)^k)^2 * energy (coeff x ∅)) =
      (2:ℝ)^k * a * energy (coeff x ∅) := by field_simp
  rw [same]

#print axioms mean_energy
#print axioms degreeOne_is_projection
#print axioms matrix_dispersion_iff
end
end Paper11
