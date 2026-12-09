import Audit11.Cube.CubeSectors

/-!
Module `Audit11.Rounding.Dirichlet`: Dirichlet kernel example.

See `Audit11/Rounding/README.md` for the group layout.
-/

open Finset
namespace Paper11
noncomputable section
variable {k : ℕ}

def flip (j : Fin k) : Equiv.Perm (Cube k) where
  toFun s i := if i=j then !(s i) else s i
  invFun s i := if i=j then !(s i) else s i
  left_inv s := by funext i; by_cases e : i=j <;> simp [e]
  right_inv s := by funext i; by_cases e : i=j <;> simp [e]

theorem chi_flip (A : Finset (Fin k)) (j : Fin k) (s : Cube k) :
    chi A (flip j s) = if j∈A then -chi A s else chi A s := by
  classical
  by_cases h : j∈A
  · have sign : sgn (!(s j)) = -sgn (s j) := by cases s j <;> norm_num [sgn]
    rw [if_pos h]
    unfold chi
    rw [← Finset.prod_erase_mul _ _ h,← Finset.prod_erase_mul _ _ h]
    have E : (∏ i ∈ A.erase j, sgn (flip j s i)) = ∏ i ∈ A.erase j, sgn (s i) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [flip,Finset.ne_of_mem_erase hi]
    rw [E]
    simp [flip,sign]
  · simp only [if_neg h,chi]
    apply Finset.prod_congr rfl
    intro i hi
    have e : i≠j := by rintro rfl; exact h hi
    simp [flip,e]

theorem four_flip (f : Cube k → ℝ) (A : Finset (Fin k)) (j : Fin k) :
    four (fun s => f (flip j s)) A = if j∈A then -four f A else four f A := by
  classical
  have eq := Equiv.sum_comp (flip j) (fun s => chi A s*f (flip j s))
  have flipflip (s : Cube k) : flip j (flip j s)=s := (flip j).left_inv s
  simp only [Function.comp_apply,flipflip] at eq
  simp only [four,← eq,chi_flip]
  by_cases h : j∈A <;> simp [h,Finset.sum_neg_distrib,neg_div]

theorem diff_flip_coeff (x : Cube k → Fin k → ℝ) (A : Finset (Fin k)) (j l : Fin k) :
    coeff (fun s i => x s i-x (flip j s) i) A l = if j∈A then 2*coeff x A l else 0 := by
  change four (fun s => x s l-x (flip j s) l) A = _
  rw [four_sub,four_flip (fun s => x s l) A j]
  change coeff x A l - (if j∈A then -coeff x A l else coeff x A l) = _
  by_cases h : j∈A <;> simp [h]; ring

theorem dirichlet_identity (x : Cube k → Fin k → ℝ) :
    (1/4:ℝ) * (∑ j, (∑ s, energy (fun i => x s i-x (flip j s) i))/(2:ℝ)^k) =
      ∑ A : Finset (Fin k), (A.card:ℝ)*energy (coeff x A) := by
  have square (A : Finset (Fin k)) (j : Fin k) :
      energy (coeff (fun s i => x s i-x (flip j s) i) A) =
        if j∈A then 4*energy (coeff x A) else 0 := by
    classical
    simp only [energy,diff_flip_coeff]
    by_cases h : j∈A <;> simp [h,mul_pow,← Finset.mul_sum]
    norm_num
  simp only [energy_parseval,square]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  rw [← Finset.sum_filter]
  simp [Finset.sum_const,nsmul_eq_mul]
  ring

#print axioms dirichlet_identity
end
end Paper11
