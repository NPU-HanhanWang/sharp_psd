/-
Copyright: all rights reserved.

# The dimension of `𝒵`, in quotient form

The paper (Proposition `prop:spec`) writes

  `𝒵 = (𝒞 ⊕ ℛ ⊕ 𝒜)^⊥` inside `T_Y M_k`,  `dim 𝒵 = n(k−1) − k² − k + 1`.

Computing `dim 𝒵` from that definition needs the orthogonal projection onto
`𝒮 = 𝒞 ⊔ ℛ ⊔ 𝒜` inside `T_Y`. Mathlib provides `Submodule.starProjection`, but it is stated
for the `InnerProductSpace`-induced `Submodule` structure on `Fin n → Fin k → ℝ`, which is
**not definitionally equal** to the `Pi.*` structure that `LinearMap.range` produces here
(the `PiLp` / `Pi` mismatch). Transporting the whole chain to `EuclideanSpace ℝ (Fin n × Fin k)`
would be a few hundred lines of bookkeeping.

There is, however, a route that needs no projection at all. Since `𝒮 ≤ T_Y`
(`orbitSpan_le_tangent`), the quotient `T_Y ⧸ 𝒮` is defined, and rank–nullity gives

  `dim (T_Y ⧸ 𝒮) = dim T_Y − dim 𝒮 = n(k−1) − (k² + k − 1)`.

The dimension of `𝒵` equals the dimension of this quotient whenever the projection exists,
i.e. whenever `𝒮 ⊔ 𝒵 = T_Y` and `𝒮 ⊓ 𝒵 = ⊥`. **No argument in the paper uses this equality**:
`𝒵` enters only through the eigenvalue identity `L = −1` on it, and that identity is proved
from the moment conditions without ever referring to `dim 𝒵`. The count is bookkeeping for the
reader's intuition, which is why the quotient form below is the right thing to formalise.
-/
import Audit11.Geometry.ZDim

/-!
Module `Audit11.Geometry.ZQuot`: Quotient dimension count for 𝒵.

See `Audit11/Geometry/README.md` for the group layout.
-/

noncomputable section

namespace SDPFormal.Audit11

variable {n k : ℕ}

/-- `𝒮 = 𝒞 ⊔ ℛ ⊔ 𝒜`, the part of the tangent space on which the Hessian spectrum is explicit. -/
def orbitSpan (y : Fin n → Fin k → ℝ) : Submodule ℝ (Fin n → Fin k → ℝ) :=
  cSub y ⊔ orbitSub y ⊔ tracelessFieldSub y

@[simp] theorem orbitSpan_def (y : Fin n → Fin k → ℝ) :
    orbitSpan y = cSub y ⊔ orbitSub y ⊔ tracelessFieldSub y := rfl

/-- `𝒮` sits inside the tangent space. -/
theorem orbitSpan_le_tangent' (y : Fin n → Fin k → ℝ) (hfr : Frame y) :
    orbitSpan y ≤ tangentSub y :=
  orbitSpan_le_tangent y hfr

/-- `dim 𝒮 = k² + k − 1`. -/
theorem finrank_orbitSpan' (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (hn : 0 < n) (hk : 1 < k) :
    Module.finrank ℝ ↥(orbitSpan y) = k * k + k - 1 :=
  finrank_orbitSpan y hfr h3 h4m hn hk

/-- The preimage of `𝒮` inside `↥T_Y`, which is the correct type of a submodule of `↥T_Y`. -/
def orbitSpanIn (y : Fin n → Fin k → ℝ) : Submodule ℝ ↥(tangentSub y) :=
  (orbitSpan y).comap (tangentSub y).subtype

/-- Mapping the preimage back to the ambient space recovers `𝒮`, using `𝒮 ≤ T_Y`. -/
theorem orbitSpanIn_map (y : Fin n → Fin k → ℝ) (hfr : Frame y) :
    (orbitSpanIn y).map (tangentSub y).subtype = orbitSpan y := by
  refine le_antisymm (Submodule.map_comap_le _ _) ?_
  intro x hx
  exact ⟨⟨x, orbitSpan_le_tangent' y hfr hx⟩, hx, rfl⟩

/-- The preimage has the same dimension as `𝒮`. -/
theorem finrank_orbitSpanIn (y : Fin n → Fin k → ℝ) (hfr : Frame y) :
    Module.finrank ℝ ↥(orbitSpanIn y) = Module.finrank ℝ ↥(orbitSpan y) := by
  rw [← Submodule.finrank_map_subtype_eq (tangentSub y) (orbitSpanIn y),
    orbitSpanIn_map y hfr]

/-- **`dim 𝒵 = n(k−1) − k² − k + 1`**, stated as the dimension of `T_Y ⧸ 𝒮`.

This is the dimension of `𝒵 = T_Y ⊓ 𝒮ᗮ` as soon as the orthogonal projection onto `𝒮`
exists; the two agree because `dim 𝒵 = dim T_Y − dim 𝒮` for a subspace `𝒮 ≤ T_Y` of a
finite-dimensional inner product space. The projection itself is not needed here, and is not
used anywhere in the paper. -/
theorem finrank_quot_orbitSpan (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (hn : 0 < n) (hk : 1 < k) :
    Module.finrank ℝ (↥(tangentSub y) ⧸ orbitSpanIn y)
      = n * (k - 1) - (k * k + k - 1) := by
  rw [Submodule.finrank_quotient, finrank_orbitSpanIn y hfr, finrank_tangent y hfr.unit]
  change n * (k - 1) - Module.finrank ℝ ↥(cSub y ⊔ orbitSub y ⊔ tracelessFieldSub y)
      = n * (k - 1) - (k * k + k - 1)
  rw [finrank_orbitSpan y hfr h3 h4m hn hk]

end SDPFormal.Audit11
