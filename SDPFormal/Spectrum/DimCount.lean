/-
Prop 4.4 的维数记账。

论文断言
  dim 𝒞 = k,  dim ℛ = k(k-1)/2,  dim 𝒜 = k(k+1)/2 - 1,
  dim 𝒵 = n(k-1) - k² - k + 1.

策略：把 𝒞/ℛ/𝒜 实现为参数空间在对应线性映射下的像，
用已证的单射性把「像的维数」归约为「参数空间维数」。
-/
import SDPFormal.Spectrum.PropFourFourComplete
import SDPFormal.Frames.Moment4

/-!
Module `SDPFormal.Spectrum.DimCount`: Dimension bookkeeping for Prop 4.4.

See `SDPFormal/Spectrum/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

/-! ### `𝒞` 的维数 -/

/-- `𝒞` 的参数化 `b ↦ (Pᵢ b)ᵢ` 作为线性映射。 -/
noncomputable def cFieldLM (y : Fin n → Fin k → ℝ) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin n → Fin k → ℝ) where
  toFun := cField y
  map_add' := by
    intro b1 b2
    funext i p
    simp [cField, Finset.sum_add_distrib, mul_add]
  map_smul' := by
    intro c b
    funext i p
    simp only [cField, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [RingHom.id_apply]
    ring

/-- **`dim 𝒞 = k`**。 -/
theorem finrank_C (y : Fin n → Fin k → ℝ) (hfr : Frame y) (hn : 0 < n) (hk : 1 < k) :
    Module.finrank ℝ (LinearMap.range (cFieldLM y)) = k := by
  have hinj : Function.Injective (cFieldLM y) := by
    intro b1 b2 h
    exact cField_injective y hfr hn hk b1 b2 h
  rw [LinearMap.finrank_range_of_inj hinj]
  rw [Module.finrank_pi_fintype]
  simp

end SDPFormal
