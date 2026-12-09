/-
Dimension of the tangent space `T_Y M_k`, the first ingredient of `dim 𝒵`
(paper Proposition `prop:spec`).

`T_Y M_k = {V : y_i · v_i = 0 for all i}` is the kernel of the linear map

  `Φ_y(V)_i = y_i · v_i`,      `Φ_y : (Fin n → Fin k → ℝ) →ₗ (Fin n → ℝ)`,

which is onto whenever the rows of `y` are unit vectors: the preimage of `w` is
`V_i = w_i · y_i`. Rank–nullity then gives `dim T_Y = nk − n = n(k−1)`.
-/
import Audit11.Geometry.RiemHess

/-!
Module `Audit11.Geometry.TangDim`: Dimension of the tangent space.

See `Audit11/Geometry/README.md` for the group layout.
-/

open Finset

noncomputable section

namespace SDPFormal.Audit11

variable {n k : ℕ}

/-- The map `V ↦ (y_i · v_i)_i`, whose kernel is the tangent space. -/
def tangentMap (y : Fin n → Fin k → ℝ) : (Fin n → Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun V := fun i => ∑ p, y i p * V i p
  map_add' V W := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c V := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring

theorem tangentMap_apply (y V : Fin n → Fin k → ℝ) (i : Fin n) :
    tangentMap y V i = ∑ p, y i p * V i p := rfl

/-- `IsTangent` is membership in the kernel of `tangentMap`. -/
theorem isTangent_iff_mem_ker (y V : Fin n → Fin k → ℝ) :
    IsTangent y V ↔ V ∈ LinearMap.ker (tangentMap y) := by
  simp only [IsTangent, LinearMap.mem_ker, tangentMap_apply, funext_iff, Pi.zero_apply]

/-- The tangent space as a submodule. -/
def tangentSub (y : Fin n → Fin k → ℝ) : Submodule ℝ (Fin n → Fin k → ℝ) :=
  LinearMap.ker (tangentMap y)

theorem mem_tangentSub {y V : Fin n → Fin k → ℝ} :
    V ∈ tangentSub y ↔ IsTangent y V :=
  (isTangent_iff_mem_ker y V).symm

/-- `tangentMap` is onto for unit rows: `w` is hit by `V_i = w_i · y_i`. -/
theorem range_tangentMap (y : Fin n → Fin k → ℝ) (hy : UnitRows y) :
    LinearMap.range (tangentMap y) = ⊤ := by
  refine eq_top_iff.mpr fun w _ => ?_
  refine ⟨fun i p => w i * y i p, ?_⟩
  funext i
  simp only [tangentMap_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have hpt : ∀ p : Fin k, y i p * (w i * y i p) = w i * (y i p) ^ 2 := fun p => by ring
  simp only [hpt]
  rw [← Finset.mul_sum, hy i, mul_one]

/-- **`dim T_Y = n(k−1)`** (paper Proposition `prop:spec`). -/
theorem finrank_tangent (y : Fin n → Fin k → ℝ) (hy : UnitRows y) :
    Module.finrank ℝ (tangentSub y) = n * (k - 1) := by
  have h := LinearMap.finrank_range_add_finrank_ker (tangentMap y)
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ (Fin n → ℝ)) = n := by
    rw [finrank_top, Module.finrank_pi_fintype]
    simp
  have hdom : Module.finrank ℝ (Fin n → Fin k → ℝ) = n * k := by
    simp [Module.finrank_pi_fintype]
  rw [range_tangentMap y hy, htop, hdom] at h
  have hmul : n * (k - 1) = n * k - n := by
    rw [Nat.mul_sub_left_distrib]
    simp
  have h1 : Module.finrank ℝ (tangentSub y) + n = n * k := by
    rw [← h, Nat.add_comm]
    rfl
  have h2 : Module.finrank ℝ (tangentSub y) = n * k - n := Nat.eq_sub_of_add_eq h1
  rw [h2, ← hmul]

end SDPFormal.Audit11
