/-
Dimension count for the orbit space `ℛ`, paper Proposition `prop:spec`.

`ℛ = {(A y_i)_i : Aᵀ = −A}` is the image of the skew-symmetric matrices under `rField`,
which is injective (`rField_injective`). So `dim ℛ = dim {A : Aᵀ = −A} = k(k−1)/2`.

The dimension is computed by exhibiting a linear equivalence between the skew-symmetric
matrices and arbitrary data on the strict upper triangle, whose cardinality is `k(k−1)/2`.
-/
import Audit11.HighRank.SharpRanks

/-!
Module `Audit11.Geometry.SkewDim`: Dimension of the orbit space ℛ.

See `Audit11/Geometry/README.md` for the group layout.
-/

open Finset

noncomputable section

namespace SDPFormal.Audit11

variable {k : ℕ}

/-- The strict upper triangle of a `k × k` matrix. -/
abbrev StrictUpper (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}

/-- The subspace of skew-symmetric matrices. -/
def skewSub (k : ℕ) : Submodule ℝ (Matrix (Fin k) (Fin k) ℝ) where
  carrier := {A | ∀ p q, A q p = -A p q}
  zero_mem' := by intro p q; simp
  add_mem' := by
    intro A B hA hB p q
    simp only [Matrix.add_apply, hA p q, hB p q]
    ring
  smul_mem' := by
    intro c A hA p q
    simp only [Matrix.smul_apply, hA p q, smul_neg]

/-- Reconstruct a skew-symmetric matrix from its strict upper triangle. -/
def skewOfFun (f : StrictUpper k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun p q => if h : p < q then f ⟨(p, q), h⟩
    else if h' : q < p then -f ⟨(q, p), h'⟩ else 0

theorem skewOfFun_skew (f : StrictUpper k → ℝ) (p q : Fin k) :
    skewOfFun f q p = -skewOfFun f p q := by
  unfold skewOfFun
  by_cases h : p < q
  · have h' : ¬ (q < p) := by omega
    simp only [dif_neg h', dif_pos h]
  · by_cases h' : q < p
    · rw [dif_pos h', dif_neg h, dif_pos h']
      ring
    · have hpq : p = q := by omega
      subst hpq
      rw [dif_neg h, dif_neg h]
      ring

theorem skewOfFun_toFun (A : skewSub k) :
    skewOfFun (fun p : StrictUpper k => A.1 p.1.1 p.1.2) = A.1 := by
  funext p q
  unfold skewOfFun
  by_cases h : p < q
  · rw [dif_pos h]
  · by_cases h' : q < p
    · rw [dif_neg h, dif_pos h']
      have hA := A.2 p q
      linarith
    · have hpq : p = q := by omega
      subst hpq
      rw [dif_neg h, dif_neg h]
      ring
      have hA := A.2 p p
      linarith

theorem toFun_skewOfFun (f : StrictUpper k → ℝ) :
    (fun p : StrictUpper k => skewOfFun f p.1.1 p.1.2) = f := by
  funext p
  obtain ⟨⟨a, b⟩, hab⟩ := p
  simp only [skewOfFun, dif_pos hab]

/-- Skew-symmetric matrices are linearly equivalent to their strict upper triangle. -/
def skewEquiv (k : ℕ) : skewSub k ≃ₗ[ℝ] (StrictUpper k → ℝ) where
  toFun A := fun p => A.1 p.1.1 p.1.2
  invFun f := ⟨skewOfFun f, skewOfFun_skew f⟩
  left_inv A := Subtype.ext (skewOfFun_toFun A)
  right_inv f := toFun_skewOfFun f
  map_add' A B := by funext p; rfl
  map_smul' c A := by funext p; rfl

/-- The strict upper triangle is the sigma type of the elements above a fixed row. -/
def strictUpperEquiv (k : ℕ) :
    StrictUpper k ≃ Σ a : Fin k, {b : Fin k // a < b} where
  toFun p := ⟨p.1.1, p.1.2, p.2⟩
  invFun x := ⟨(x.1, x.2.1), x.2.2⟩
  left_inv p := by obtain ⟨⟨a, b⟩, h⟩ := p; rfl
  right_inv x := by obtain ⟨a, ⟨b, h⟩⟩ := x; rfl

/-- Cardinality of the strict upper triangle. -/
theorem card_strictUpper (k : ℕ) :
    Fintype.card (StrictUpper k) = k * (k - 1) / 2 := by
  rw [Fintype.card_congr (strictUpperEquiv k), Fintype.card_sigma]
  have h2 : ∀ a : Fin k, Fintype.card {b : Fin k // a < b} = k - 1 - a.val := by
    intro a
    rw [Fintype.card_subtype]
    have hset : (Finset.univ.filter (fun b : Fin k => a < b)) = Finset.Ioi a := by
      ext b
      simp [Finset.mem_Ioi]
    rw [hset, Fin.card_Ioi]
  simp only [h2]
  rw [Fin.sum_univ_eq_sum_range (fun i => k - 1 - i) k]
  rw [Finset.sum_range_reflect (fun i : ℕ => i) k]
  exact Finset.sum_range_id k

/-- **`dim ℛ = k(k−1)/2`** (paper Proposition `prop:spec`). -/
theorem finrank_skew (k : ℕ) : Module.finrank ℝ (skewSub k) = k * (k - 1) / 2 := by
  rw [(skewEquiv k).finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact card_strictUpper k

end SDPFormal.Audit11
