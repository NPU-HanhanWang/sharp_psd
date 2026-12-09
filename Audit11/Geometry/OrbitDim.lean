/-
The spaces `ℛ` and `𝒜` of tangent fields, realised as submodules, together with their
dimensions (paper Proposition `prop:spec`).

* `ℛ = {(A y_i)_i : Aᵀ = −A}` is the image of `skewSub k` under `rField`, an injection
  (`rField_injective`), hence `dim ℛ = k(k−1)/2` (`finrank_skew`).
* `𝒜 = {(P_i A y_i)_i : Aᵀ = A, tr A = 0}` is the image of the traceless symmetric matrices,
  an injection (`aField_injective`), hence `dim 𝒜 = k(k+1)/2 − 1` (`finrank_traceless`).
-/
import Audit11.Geometry.TangDim
import Audit11.Geometry.OrbitAlignment

/-!
Module `Audit11.Geometry.OrbitDim`: Submodule models of ℛ and 𝒜.

See `Audit11/Geometry/README.md` for the group layout.
-/

open Finset

noncomputable section

namespace SDPFormal.Audit11

variable {n k : ℕ}

/-- `ℛ` as the image of the skew-symmetric matrices under `rField`. -/
def rFieldLM (y : Fin n → Fin k → ℝ) : skewSub k →ₗ[ℝ] (Fin n → Fin k → ℝ) where
  toFun A := rField y A.1
  map_add' A B := by
    funext i p
    simp only [rField, Submodule.coe_add, Matrix.add_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' c A := by
    funext i p
    simp only [rField, Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
      RingHom.id_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring

/-- The orbit space `ℛ` as a submodule. -/
def orbitSub (y : Fin n → Fin k → ℝ) : Submodule ℝ (Fin n → Fin k → ℝ) :=
  LinearMap.range (rFieldLM y)

/-- **`dim ℛ = k(k−1)/2`** (paper Proposition `prop:spec`). -/
theorem finrank_orbitSub (y : Fin n → Fin k → ℝ) (hfr : Frame y) (hn : 0 < n) (hk : 0 < k) :
    Module.finrank ℝ (orbitSub y) = k * (k - 1) / 2 := by
  have hinj : Function.Injective (rFieldLM y) := by
    intro A B h
    refine Subtype.ext (rField_injective y hfr hn hk A.1 B.1 ?_)
    exact h
  rw [orbitSub, LinearMap.finrank_range_of_inj hinj, finrank_skew]

/-- `𝒜` as the image of the traceless symmetric matrices under `aField`. -/
def aFieldLM (y : Fin n → Fin k → ℝ) :
    LinearMap.ker (traceLM k) →ₗ[ℝ] (Fin n → Fin k → ℝ) where
  toFun A := aField y A.1.1
  map_add' A B := by
    funext i p
    simp only [aField, Submodule.coe_add, Matrix.add_apply, Pi.add_apply, add_mul, mul_add,
      Finset.sum_add_distrib]
  map_smul' c A := by
    funext i p
    simp only [aField, Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
      RingHom.id_apply]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring

/-- The space `𝒜` of tangent fields as a submodule. -/
def tracelessFieldSub (y : Fin n → Fin k → ℝ) : Submodule ℝ (Fin n → Fin k → ℝ) :=
  LinearMap.range (aFieldLM y)

/-- **`dim 𝒜 = k(k+1)/2 − 1`** (paper Proposition `prop:spec`). -/
theorem finrank_tracelessFieldSub (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h4m : FourthMoment (n := n) y) (hn : 0 < n) (hk : 0 < k) :
    Module.finrank ℝ (tracelessFieldSub y) = k * (k + 1) / 2 - 1 := by
  have hinj : Function.Injective (aFieldLM y) := by
    intro A B h
    have hsub : A.1.1 = B.1.1 := by
      refine aField_injective y hfr h4m hn hk A.1.1 B.1.1 ?_ ?_ ?_ ?_ ?_
      · intro a c
        exact A.1.2 a c
      · intro a c
        exact B.1.2 a c
      · show trMat A.1.1 = 0
        have hA : traceLM k A.1 = 0 := A.2
        simpa only [traceLM_apply, trMat] using hA
      · show trMat B.1.1 = 0
        have hB : traceLM k B.1 = 0 := B.2
        simpa only [traceLM_apply, trMat] using hB
      · exact h
    exact Subtype.ext (Subtype.ext hsub)
  rw [tracelessFieldSub, LinearMap.finrank_range_of_inj hinj, finrank_traceless k hk]

end SDPFormal.Audit11
