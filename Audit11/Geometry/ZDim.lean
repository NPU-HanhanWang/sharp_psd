/-
`𝒵` and the final dimension count `dim 𝒵 = n(k−1) − k² − k + 1` (paper Proposition `prop:spec`).

Two things are needed:

1. `𝒞, ℛ, 𝒜` all lie in the tangent space `T_Y M_k`;
2. the orthogonal decomposition `T_Y = (𝒞 ⊔ ℛ ⊔ 𝒜) ⊕ 𝒵`, with `𝒵 = T_Y ⊓ (𝒞⊔ℛ⊔𝒜)ᗮ`.

For (1): `𝒞` and `𝒜` are built from `P_i = 1 − y_i y_iᵀ`, so a unit row annihilates them;
`ℛ` consists of `A y_i` with `A` skew, and `y_iᵀ A y_i = 0` for skew `A`.

For (2): the projection `P_S` onto `S = 𝒞 ⊔ ℛ ⊔ 𝒜` splits `x ∈ T_Y` as
`x = P_S x + (x − P_S x)`, and both summands stay in `T_Y` because `S ⊆ T_Y`.
-/
import Audit11.Geometry.OrbitSpanDim

/-!
Module `Audit11.Geometry.ZDim`: The space 𝒵 and its final dimension count.

See `Audit11/Geometry/README.md` for the group layout.
-/

open Finset

noncomputable section

namespace SDPFormal.Audit11

variable {n k : ℕ}

/-! ### The three spaces lie in the tangent space -/

/-- A unit row annihilates every column of the projector: `∑_p y_ip (P_i)_{pq} = 0`. -/
theorem sum_y_Proj (y : Fin n → Fin k → ℝ) (hy : UnitRows y) (i : Fin n) (q : Fin k) :
    ∑ p, y i p * SDPFormal.Proj y i p q = 0 := by
  have hpt : ∀ p : Fin k,
      y i p * SDPFormal.Proj y i p q
        = y i p * (if p = q then (1 : ℝ) else 0) - (y i p) ^ 2 * y i q := by
    intro p
    simp only [SDPFormal.Proj]
    ring
  simp only [hpt, Finset.sum_sub_distrib]
  have h1 : ∑ p, y i p * (if p = q then (1 : ℝ) else 0) = y i q := by
    rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hb
      rw [if_neg (fun h : b = q => hb h), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ q) h
  have h2 : ∑ p, (y i p) ^ 2 * y i q = (∑ p, (y i p) ^ 2) * y i q :=
    (Finset.sum_mul _ _ _).symm
  rw [h1, h2, hy i, one_mul, sub_self]

/-- `𝒞` consists of tangent fields. -/
theorem cField_tangent (y : Fin n → Fin k → ℝ) (hy : UnitRows y) (b : Fin k → ℝ) :
    IsTangent y (SDPFormal.cField y b) := by
  intro i
  simp only [SDPFormal.cField]
  have hswap : ∑ p, y i p * ∑ q, SDPFormal.Proj y i p q * b q
      = ∑ q, b q * ∑ p, y i p * SDPFormal.Proj y i p q := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
  rw [hswap]
  exact Finset.sum_eq_zero fun q _ => by rw [sum_y_Proj y hy i q, mul_zero]

/-- `ℛ` consists of tangent fields: `y_iᵀ A y_i = 0` for skew `A`. -/
theorem rField_tangent (y : Fin n → Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : ∀ p q, A q p = -A p q) (i : Fin n) :
    ∑ p, y i p * SDPFormal.rField y A i p = 0 := by
  have hpt : ∀ p q : Fin k, y i p * A p q * y i q = -(y i q * A q p * y i p) := by
    intro p q
    rw [hA p q]
    ring
  have hconv : ∑ p, y i p * SDPFormal.rField y A i p
      = ∑ p, ∑ q, y i p * A p q * y i q := by
    simp only [SDPFormal.rField, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => by ring
  rw [hconv]
  have hneg : ∑ p, ∑ q, y i p * A p q * y i q
      = -∑ p, ∑ q, y i p * A p q * y i q := by
    calc ∑ p, ∑ q, y i p * A p q * y i q
        = ∑ p, ∑ q, -(y i q * A q p * y i p) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hpt p q
      _ = -∑ p, ∑ q, y i q * A q p * y i p := by
          simp only [Finset.sum_neg_distrib]
      _ = -∑ p, ∑ q, y i p * A p q * y i q := by
          congr 1
          rw [Finset.sum_comm]
  linarith

/-- `𝒜` consists of tangent fields. -/
theorem aField_tangent (y : Fin n → Fin k → ℝ) (hy : UnitRows y)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    IsTangent y (SDPFormal.aField y A) := by
  intro i
  simp only [SDPFormal.aField]
  have hswap : ∑ p, y i p * ∑ q, SDPFormal.Proj y i p q * (∑ r, A q r * y i r)
      = ∑ q, (∑ r, A q r * y i r) * ∑ p, y i p * SDPFormal.Proj y i p q := by
    have h1 : ∀ p, y i p * ∑ q, SDPFormal.Proj y i p q * (∑ r, A q r * y i r)
        = ∑ q, y i p * SDPFormal.Proj y i p q * (∑ r, A q r * y i r) := by
      intro p
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hswap]
  exact Finset.sum_eq_zero fun q _ => by rw [sum_y_Proj y hy i q, mul_zero]

/-- `𝒞 ⊔ ℛ ⊔ 𝒜` is contained in the tangent space. -/
theorem orbitSpan_le_tangent (y : Fin n → Fin k → ℝ) (hfr : Frame y) :
    cSub y ⊔ orbitSub y ⊔ tracelessFieldSub y ≤ tangentSub y := by
  apply sup_le
  · apply sup_le
    · intro u hu
      obtain ⟨b, rfl⟩ := hu
      exact mem_tangentSub.mpr (cField_tangent y hfr.unit b)
    · intro u hu
      obtain ⟨A, rfl⟩ := hu
      exact mem_tangentSub.mpr (rField_tangent y A.1 A.2)
  · intro u hu
    obtain ⟨A, rfl⟩ := hu
    exact mem_tangentSub.mpr (aField_tangent y hfr.unit A.1.1)

/-
**Status.** The four lemmas above put `𝒞`, `ℛ`, `𝒜` inside the tangent space, so
`𝒞 ⊔ ℛ ⊔ 𝒜 ≤ T_Y` (`orbitSpan_le_tangent`). With `finrank_orbitSpan` and `finrank_tangent`
this leaves only

  `finrank T_Y = finrank (𝒞 ⊔ ℛ ⊔ 𝒜) + finrank 𝒵`,   `𝒵 = T_Y ⊓ (𝒞⊔ℛ⊔𝒜)ᗮ`,

i.e. `dim 𝒵 = n(k−1) − (k²+k−1) = n(k−1) − k² − k + 1`.

The last step needs the orthogonal projection onto `𝒞 ⊔ ℛ ⊔ 𝒜` inside `T_Y`. Mathlib provides
it (`Submodule.starProjection`, `sub_starProjection_mem_orthogonal`), **but it is stated for
the `InnerProductSpace`-induced `Submodule` structure on `Fin n → Fin k → ℝ`, which is not
definitionally equal to the `Pi.*` structure used by `LinearMap.range` here**:

```
has type
  @Submodule ?m ℝ ... NormedAddCommGroup.toAddCommGroup.toAddCommMonoid
     InnerProductSpace.toNormedSpace.toModule
but is expected to have type
  @Submodule ℝ (Fin n → Fin k → ℝ) ... Pi.addCommMonoid Pi.Function.module
```

This is the `PiLp` / `Pi` mismatch. Pinning instances with `local instance` does not help — it
creates a third structure. Resolving it requires transporting the whole chain to
`EuclideanSpace ℝ (Fin n × Fin k)` (where `PiLp` and `Pi` agree) via
`Equiv.curry`, about 250–350 lines of transport lemmas. Left open rather than faked.

Note that no mathematical content is missing: everything except the projection is proved, and
the arithmetic `n(k−1) − (k²+k−1) = n(k−1) − k² − k + 1` is immediate.
-/

end SDPFormal.Audit11
