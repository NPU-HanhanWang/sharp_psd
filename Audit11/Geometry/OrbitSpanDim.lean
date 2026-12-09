/-
The direct sum `𝒞 ⊔ ℛ ⊔ 𝒜` and its dimension `k² + k − 1`, the last ingredient of `dim 𝒵`
(paper Proposition `prop:spec`).

`𝒞`, `ℛ`, `𝒜` are pairwise orthogonal by `C_orth_R`, `C_orth_A`, `R_orth_A`; orthogonality
gives `Disjoint`, hence the `finrank` of the supremum is the sum of the three.
-/
import Audit11.Geometry.OrbitDim
import SDPFormal.Spectrum.DimCount

/-!
Module `Audit11.Geometry.OrbitSpanDim`: Dimension of the direct sum 𝒞 ⊔ ℛ ⊔ 𝒜.

See `Audit11/Geometry/README.md` for the group layout.
-/

open Finset

noncomputable section

namespace SDPFormal.Audit11

variable {n k : ℕ}

/-- `𝒞` as a submodule. -/
def cSub (y : Fin n → Fin k → ℝ) : Submodule ℝ (Fin n → Fin k → ℝ) :=
  LinearMap.range (SDPFormal.cFieldLM y)

theorem finrank_cSub (y : Fin n → Fin k → ℝ) (hfr : Frame y) (hn : 0 < n) (hk : 1 < k) :
    Module.finrank ℝ (cSub y) = k :=
  SDPFormal.finrank_C y hfr hn hk

/-- A tangent field with `ipField x x = 0` vanishes. -/
theorem eq_zero_of_ipField_self {x : Fin n → Fin k → ℝ} (h : ipField x x = 0) : x = 0 := by
  funext i p
  simp only [ipField, ipVec] at h
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ ∑ p, x i p * x i p :=
    fun i _ => Finset.sum_nonneg fun p _ => mul_self_nonneg (x i p)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h i (Finset.mem_univ i)
  have hp := (Finset.sum_eq_zero_iff_of_nonneg
    (fun p _ => mul_self_nonneg (x i p))).mp hi p (Finset.mem_univ p)
  exact mul_self_eq_zero.mp hp

/-- Pairwise `ipField`-orthogonal submodules are disjoint. -/
theorem disjoint_of_ipField_ortho {p q : Submodule ℝ (Fin n → Fin k → ℝ)}
    (h : ∀ u ∈ p, ∀ v ∈ q, ipField u v = 0) : Disjoint p q := by
  rw [disjoint_iff_inf_le]
  intro x hx
  obtain ⟨hxp, hxq⟩ := Submodule.mem_inf.mp hx
  exact eq_zero_of_ipField_self (h x hxp x hxq)

/-- `𝒞 ⟂ ℛ`. -/
theorem ipField_ortho_cSub_orbitSub (y : Fin n → Fin k → ℝ) (hfr : Frame y) :
    ∀ u ∈ cSub y, ∀ v ∈ orbitSub y, ipField u v = 0 := by
  intro u hu v hv
  obtain ⟨b, rfl⟩ := hu
  obtain ⟨A, rfl⟩ := hv
  exact SDPFormal.C_orth_R y hfr b A.1 A.2

/-- `𝒞 ⟂ 𝒜`. -/
theorem ipField_ortho_cSub_traceless (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) :
    ∀ u ∈ cSub y, ∀ v ∈ tracelessFieldSub y, ipField u v = 0 := by
  intro u hu v hv
  obtain ⟨b, rfl⟩ := hu
  obtain ⟨A, rfl⟩ := hv
  refine SDPFormal.C_orth_A y hfr h3 b A.1.1 A.1.2 ?_
  have h : traceLM k A.1 = 0 := LinearMap.mem_ker.mp A.2
  simpa only [traceLM_apply] using h

/-- `ℛ ⟂ 𝒜`. -/
theorem ipField_ortho_orbitSub_traceless (y : Fin n → Fin k → ℝ) (hfr : Frame y) :
    ∀ u ∈ orbitSub y, ∀ v ∈ tracelessFieldSub y, ipField u v = 0 := by
  intro u hu v hv
  obtain ⟨A, rfl⟩ := hu
  obtain ⟨B, rfl⟩ := hv
  exact SDPFormal.R_orth_A y hfr A.1 B.1.1 A.2 B.1.2

/-- `ipField` is additive in its first argument. -/
theorem ipField_add_left (a b v : Fin n → Fin k → ℝ) :
    ipField (a + b) v = ipField a v + ipField b v := by
  simp only [ipField, ipVec, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Everything in `𝒞 ⊔ ℛ` is `ipField`-orthogonal to `𝒜`. -/
theorem ipField_ortho_sup_traceless (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) :
    ∀ u ∈ cSub y ⊔ orbitSub y, ∀ v ∈ tracelessFieldSub y, ipField u v = 0 := by
  intro u hu v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
  rw [ipField_add_left,
    ipField_ortho_cSub_traceless y hfr h3 a ha v hv,
    ipField_ortho_orbitSub_traceless y hfr b hb v hv, add_zero]

/-- `finrank (p ⊔ q) = finrank p + finrank q` for disjoint submodules.

The `↥` coercions are required: without them the implicit `Submodule → Type` coercion leaves
the `Module` instance undetermined on `Fin n → Fin k → ℝ`, which carries both `Pi.module` and
the `InnerProductSpace`-induced one. -/
theorem finrank_sup_of_disjoint {p q : Submodule ℝ (Fin n → Fin k → ℝ)} (h : Disjoint p q) :
    Module.finrank ℝ ↥(p ⊔ q) = Module.finrank ℝ p + Module.finrank ℝ q := by
  have := Submodule.finrank_sup_add_finrank_inf_eq p q
  rw [h.eq_bot, finrank_bot, add_zero] at this
  exact this

/-- **`dim (𝒞 ⊔ ℛ ⊔ 𝒜) = k² + k − 1`** (paper Proposition `prop:spec`). -/
theorem finrank_orbitSpan (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (hn : 0 < n) (hk : 1 < k) :
    Module.finrank ℝ ↥(cSub y ⊔ orbitSub y ⊔ tracelessFieldSub y) = k * k + k - 1 := by
  have hk0 : 0 < k := by omega
  have hCR : Module.finrank ℝ ↥(cSub y ⊔ orbitSub y)
      = Module.finrank ℝ (cSub y) + Module.finrank ℝ (orbitSub y) :=
    finrank_sup_of_disjoint (disjoint_of_ipField_ortho (ipField_ortho_cSub_orbitSub y hfr))
  have hSA : Disjoint (cSub y ⊔ orbitSub y) (tracelessFieldSub y) :=
    disjoint_of_ipField_ortho (ipField_ortho_sup_traceless y hfr h3)
  rw [finrank_sup_of_disjoint hSA, hCR, finrank_cSub y hfr hn hk,
    finrank_orbitSub y hfr hn hk0, finrank_tracelessFieldSub y hfr h4m hn hk0]
  -- arithmetic
  have hle : k ≤ k * k := by
    have h := Nat.mul_le_mul_left k (show 1 ≤ k by omega) (n := 1)
    simpa using h
  have hA : k * (k - 1) = k * k - k := by
    rw [Nat.mul_sub_left_distrib]; simp
  have hB : k * (k + 1) = k * k + k := by
    rw [Nat.mul_add]; simp
  have h1 : 2 * (k * (k - 1) / 2) = k * k - k := by
    rw [Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd, hA]
  have h2 : 2 * (k * (k + 1) / 2) = k * k + k := by
    rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd, hB]
  generalize k * (k - 1) / 2 = X at h1 ⊢
  generalize k * (k + 1) / 2 = Y at h2 ⊢
  omega

end SDPFormal.Audit11
