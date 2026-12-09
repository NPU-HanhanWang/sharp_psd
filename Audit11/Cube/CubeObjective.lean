import Audit11.Cube.Walsh

/-!
Module `Audit11.Cube.CubeObjective`: Objective value on the cube.

See `Audit11/Cube/README.md` for the group layout.
-/

open Finset
namespace Paper11
noncomputable section
variable {k : ℕ}

def cubeCost (a : ℝ) : Matrix (Cube k) (Cube k) ℝ :=
  fun s t => (a + ∑ j, sgn (s j)*sgn (t j))/(2:ℝ)^k

def cubeObjective (a : ℝ) (x : Cube k → Fin k → ℝ) :=
  ∑ s, ∑ t, cubeCost (k:=k) a s t * ∑ j, x s j*x t j

def degreeOne (x : Cube k → Fin k → ℝ) (s : Cube k) (j : Fin k) :=
  ∑ i, sgn (s i)*coeff x {i} j

theorem cube_projector_action (x : Cube k → Fin k → ℝ) (s : Cube k) (l : Fin k) :
    (∑ t : Cube k, (∑ j, sgn (s j)*sgn (t j))/(2:ℝ)^k*x t l) = degreeOne x s l := by
  simp only [degreeOne,coeff,chi,Finset.prod_singleton,div_mul_eq_mul_div,← mul_div_assoc,← Finset.sum_div]
  simp only [Finset.sum_mul,mul_assoc,Finset.mul_sum]
  exact congrArg (fun u : ℝ => u/(2:ℝ)^k) Finset.sum_comm

theorem character_quadratic (x : Cube k → Fin k → ℝ) (A : Finset (Fin k)) :
    (∑ s, ∑ t, chi A s * chi A t * ∑ j, x s j*x t j) =
      ∑ j, (∑ s, chi A s*x s j)^2 := by
  simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
  have swap : (∑ s : Cube k, ∑ t : Cube k, ∑ i : Fin k,
      chi A s*chi A t*(x s i*x t i)) =
      ∑ i : Fin k, ∑ t : Cube k, ∑ s : Cube k, chi A s*chi A t*(x s i*x t i) := by
    have e (s : Cube k) : (∑ t : Cube k, ∑ i : Fin k, chi A s*chi A t*(x s i*x t i)) =
        ∑ i : Fin k, ∑ t : Cube k, chi A s*chi A t*(x s i*x t i) := Finset.sum_comm
    simp only [e]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [swap]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem cubeObjective_eq (a : ℝ) (x : Cube k → Fin k → ℝ) :
    cubeObjective a x = (2:ℝ)^k * cubeValue a x := by
  let N : ℝ := (2:ℝ)^k
  have Nne : N ≠ 0 := by dsimp [N]; positivity
  have expand (s t : Cube k) :
      cubeCost a s t * (∑ j, x s j*x t j) =
       (a*(chi ∅ s*chi ∅ t*(∑ j, x s j*x t j)) +
         ∑ i, chi {i} s * chi {i} t * (∑ j, x s j*x t j))/N := by
    simp only [cubeCost,chi,Finset.prod_empty,Finset.prod_singleton,one_mul,N,
      div_mul_eq_mul_div,add_mul,Finset.sum_mul]
  simp only [cubeObjective,expand,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum]
  have singles :
      (∑ s : Cube k, ∑ t : Cube k, ∑ i, chi {i} s*chi {i} t * ∑ j, x s j*x t j) =
      ∑ i, ∑ j, (∑ s, chi {i} s*x s j)^2 := by
    have e (s : Cube k) : (∑ t : Cube k, ∑ i : Fin k, chi {i} s*chi {i} t * ∑ j, x s j*x t j) =
      ∑ i : Fin k, ∑ t : Cube k, chi {i} s*chi {i} t * ∑ j, x s j*x t j := Finset.sum_comm
    simp only [e]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => character_quadratic x {i}
  rw [character_quadratic,singles]
  have coeff_energy (A : Finset (Fin k)) : energy (coeff x A) =
      (∑ j, (∑ s, chi A s*x s j)^2)/N^2 := by
    simp only [energy,coeff,N,div_pow,← Finset.sum_div]
  simp only [cubeValue,coeff_energy,← Finset.sum_div]
  change _ = N * _
  field_simp

#print axioms cube_projector_action
#print axioms cubeObjective_eq
end
end Paper11
