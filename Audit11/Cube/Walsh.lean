import Audit11.Foundation.Statements

/-!
Module `Audit11.Cube.Walsh`: Walsh basis and expansions.

See `Audit11/Cube/README.md` for the group layout.
-/

open Finset
namespace Paper11
noncomputable section
variable {k : ℕ}

def four (f : Cube k → ℝ) (A : Finset (Fin k)) := (∑ s, chi A s * f s)/(2:ℝ)^k

theorem character_kernel (s t : Cube k) :
    ∑ A : Finset (Fin k), chi A s * chi A t = if s=t then (2:ℝ)^k else 0 := by
  classical
  have h := Finset.prod_one_add (f := fun j => sgn (s j)*sgn (t j)) (Finset.univ : Finset (Fin k))
  have sets : (Finset.univ : Finset (Fin k)).powerset = Finset.univ := by ext; simp
  rw [sets] at h
  simp only [Finset.prod_mul_distrib] at h
  unfold chi
  rw [← h]
  by_cases eq : s=t
  · subst t
    have one (j : Fin k) : 1+sgn (s j)*sgn (s j) = 2 := by cases s j <;> norm_num [sgn]
    simp [one]
  · obtain ⟨i,hi⟩ : ∃ i, s i ≠ t i := by
      by_contra! hall
      exact eq (funext hall)
    rw [if_neg eq]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases a : s i <;> cases b : t i <;> simp_all [sgn]

theorem inversion (f : Cube k → ℝ) (t : Cube k) :
    ∑ A : Finset (Fin k), four f A * chi A t = f t := by
  classical
  have expand (A : Finset (Fin k)) : four f A * chi A t =
      (∑ s, (chi A s * chi A t)*f s)/(2:ℝ)^k := by
    simp only [four,div_mul_eq_mul_div,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    ring
  simp only [expand,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,character_kernel,ite_mul,zero_mul]
  simp

theorem parseval_pair (f g : Cube k → ℝ) :
    ∑ A : Finset (Fin k), four f A * four g A = (∑ s, f s * g s)/(2:ℝ)^k := by
  have expand (A : Finset (Fin k)) : four f A * four g A =
      (∑ s, (four f A * chi A s)*g s)/(2:ℝ)^k := by
    change four f A * ((∑ s, chi A s * g s)/(2:ℝ)^k) = _
    rw [← mul_div_assoc,Finset.mul_sum]
    simp only [mul_assoc]
  simp only [expand,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,inversion]

theorem chi_prod (A : Finset (Fin k)) (s : Cube k) : chi A s = ∏ i, (if i ∈ A then sgn (s i) else 1) := (Fintype.prod_ite_mem A _).symm

theorem chi_diff (A T : Finset (Fin k)) (s : Cube k) :
    chi (symmDiff A T) s = chi A s * chi T s := by
  classical
  simp only [chi_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases ha : j ∈ A <;> by_cases ht : j ∈ T <;> cases hs : s j <;>
    simp [Finset.mem_symmDiff,ha,ht,sgn,hs]

theorem four_twist (f : Cube k → ℝ) (A T : Finset (Fin k)) :
    four (fun s => chi T s * f s) A = four f (symmDiff A T) := by
  simp only [four,chi_diff,mul_assoc]

theorem convolution_energy (x : Cube k → Fin k → ℝ) (T : Finset (Fin k)) :
    (∑ A : Finset (Fin k), ∑ j, coeff x A j * coeff x (symmDiff A T) j) =
      four (fun s => energy (x s)) T := by
  rw [Finset.sum_comm]
  have comp (j : Fin k) : (∑ A : Finset (Fin k), coeff x A j * coeff x (symmDiff A T) j) =
      (∑ s, chi T s * (x s j)^2)/(2:ℝ)^k := by
    change (∑ A, four (fun s => x s j) A * four (fun s => x s j) (symmDiff A T)) = _
    simp only [← four_twist,parseval_pair]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    ring
  simp only [comp,← Finset.sum_div,four,energy,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem four_one (T : Finset (Fin k)) :
    four (fun _ => 1) T = if T=∅ then 1 else 0 := by
  classical
  by_cases h : T=∅
  · subst T
    simp [four,chi,Fintype.card_pi]
  · rw [if_neg h]
    unfold four
    simp only [mul_one,chi_prod]
    rw [show (∑ s : Cube k, ∏ i, (if i ∈ T then sgn (s i) else 1)) =
        ∏ i, ∑ b : Bool, (if i ∈ T then sgn b else 1) from
      (Fintype.prod_sum (fun i (b : Bool) => if i ∈ T then sgn b else 1)).symm]
    obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj,sgn,Fintype.sum_bool])]
    simp

theorem sphere_iff_coefficients (x : Cube k → Fin k → ℝ) :
    sphere x ↔ ∀ T : Finset (Fin k),
      (∑ A : Finset (Fin k), ∑ j, coeff x A j * coeff x (symmDiff A T) j) =
      if T=∅ then 1 else 0 := by
  simp only [convolution_energy,← four_one]
  constructor
  · intro hx
    rw [show (fun s => energy (x s)) = fun _ => 1 from funext hx]
    exact fun _ => rfl
  · intro h s
    rw [← inversion (fun s => energy (x s)) s]
    simpa only [h] using inversion (k:=k) (fun _ => 1) s

#print axioms inversion
#print axioms parseval_pair
#print axioms sphere_iff_coefficients
theorem split_degrees (f : Finset (Fin k) → ℝ) :
    ∑ A, f A = f ∅ + (∑ j, f {j}) + ∑ A, (if 2 ≤ A.card then f A else 0) := by
  classical
  have split (A : Finset (Fin k)) : f A =
      (if A=∅ then f ∅ else 0) + (∑ j, if A={j} then f {j} else 0) +
      (if 2 ≤ A.card then f A else 0) := by
    by_cases e : A=∅
    · subst A
      have hne (j : Fin k) : (∅ : Finset (Fin k)) ≠ {j} := by simp
      simp [hne]
    by_cases h : A.card=1
    · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp h
      simp
    · have large : 2 ≤ A.card := by
        have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr e)
        omega
      have ne (j : Fin k) : A ≠ {j} := by rintro rfl; simp at h
      simp [e,ne,large]
  calc ∑ A, f A = ∑ A, ((if A=∅ then f ∅ else 0) + (∑ j, if A={j} then f {j} else 0) +
          (if 2 ≤ A.card then f A else 0)) := Finset.sum_congr rfl fun A _ => split A
       _ = _ := by
         rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
         rw [Finset.sum_comm (f:=fun (A : Finset (Fin k)) (j : Fin k) => if A={j} then f {j} else 0)]
         simp

theorem value_dispersion (x : Cube k → Fin k → ℝ) (hx : sphere x) (a : ℝ) :
    cubeValue a x = 1 + (a-1)*energy (coeff x ∅) - higher x := by
  have h := (sphere_iff_coefficients x).mp hx ∅
  have total : ∑ A : Finset (Fin k), energy (coeff x A) = 1 := by
    have emptyDiff (A : Finset (Fin k)) : symmDiff A ∅ = A := by ext; simp [Finset.mem_symmDiff]
    simpa [energy,pow_two,emptyDiff] using h
  rw [split_degrees] at total
  unfold cubeValue higher
  linarith

theorem dispersion_iff (x : Cube k → Fin k → ℝ) (hx : sphere x) (a : ℝ) :
    cubeValue a x ≤ 1 ↔ (a-1)*energy (coeff x ∅) ≤ higher x := by
  rw [value_dispersion x hx a]
  constructor <;> intro h <;> linarith

#print axioms value_dispersion
#print axioms dispersion_iff
end
end Paper11


