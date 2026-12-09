/-
Dimension count for the symmetric traceless space `𝒜`, paper Proposition `prop:spec`.

`𝒜 = {(P_i A y_i)_i : Aᵀ = A, tr A = 0}` and `aField_injective` makes it a copy of the
traceless symmetric matrices. So

  `dim 𝒜 = dim {A : Aᵀ = A} − 1 = k(k+1)/2 − 1`,

the `−1` coming from `trace : Sym → ℝ` being onto.
-/
import Audit11.Geometry.SkewDim

/-!
Module `Audit11.Geometry.SymDim`: Dimension of the symmetric traceless space 𝒜.

See `Audit11/Geometry/README.md` for the group layout.
-/

open Finset

noncomputable section

namespace SDPFormal.Audit11

variable {k : ℕ}

/-- The upper triangle including the diagonal. -/
abbrev UpperDiag (k : ℕ) := {p : Fin k × Fin k // p.1 ≤ p.2}

/-- The subspace of symmetric matrices. -/
def symSub (k : ℕ) : Submodule ℝ (Matrix (Fin k) (Fin k) ℝ) where
  carrier := {A | ∀ p q, A p q = A q p}
  zero_mem' := by intro p q; simp
  add_mem' := by
    intro A B hA hB p q
    simp only [Matrix.add_apply, hA p q, hB p q]
  smul_mem' := by
    intro c A hA p q
    simp only [Matrix.smul_apply, hA p q]

/-- Reconstruct a symmetric matrix from its upper triangle. -/
def symOfFun (f : UpperDiag k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun p q => if h : p ≤ q then f ⟨(p, q), h⟩ else f ⟨(q, p), le_of_lt (lt_of_not_ge h)⟩

theorem symOfFun_symm (f : UpperDiag k → ℝ) (p q : Fin k) :
    symOfFun f p q = symOfFun f q p := by
  unfold symOfFun
  rcases lt_trichotomy p q with h | h | h
  · have h1 : p ≤ q := le_of_lt h
    have h2 : ¬ q ≤ p := by omega
    rw [dif_pos h1, dif_neg h2]
  · subst h
    rw [dif_pos (le_refl p)]
  · have h1 : ¬ p ≤ q := by omega
    have h2 : q ≤ p := le_of_lt h
    rw [dif_neg h1, dif_pos h2]

theorem symOfFun_toFun (A : symSub k) :
    symOfFun (fun p : UpperDiag k => A.1 p.1.1 p.1.2) = A.1 := by
  funext p q
  unfold symOfFun
  rcases lt_trichotomy p q with h | h | h
  · rw [dif_pos (le_of_lt h)]
  · subst h
    rw [dif_pos (le_refl p)]
  · have h1 : ¬ p ≤ q := by omega
    rw [dif_neg h1]
    exact (A.2 p q).symm

theorem toFun_symOfFun (f : UpperDiag k → ℝ) :
    (fun p : UpperDiag k => symOfFun f p.1.1 p.1.2) = f := by
  funext p
  obtain ⟨⟨a, b⟩, hab⟩ := p
  simp only [symOfFun, dif_pos hab]

/-- Symmetric matrices are linearly equivalent to their upper triangle. -/
def symEquiv (k : ℕ) : symSub k ≃ₗ[ℝ] (UpperDiag k → ℝ) where
  toFun A := fun p => A.1 p.1.1 p.1.2
  invFun f := ⟨symOfFun f, symOfFun_symm f⟩
  left_inv A := Subtype.ext (symOfFun_toFun A)
  right_inv f := toFun_symOfFun f
  map_add' A B := by funext p; rfl
  map_smul' c A := by funext p; rfl

/-- `(p, q)` with `p ≤ q` corresponds to `(p, q+1)` with `p < q+1`. -/
def upperDiagEquiv (k : ℕ) : UpperDiag k ≃ StrictUpper (k + 1) where
  toFun p := ⟨(⟨p.1.1.val, by have := p.1.1.isLt; omega⟩,
      ⟨p.1.2.val + 1, by have := p.1.2.isLt; omega⟩), by
    have := p.2
    show p.1.1.val < p.1.2.val + 1
    omega⟩
  invFun q := ⟨(⟨q.1.1.val, by
      have h := q.2
      have := q.1.2.isLt
      omega⟩,
    ⟨q.1.2.val - 1, by
      have h := q.2
      have := q.1.2.isLt
      omega⟩), by
    have h := q.2
    show q.1.1.val ≤ q.1.2.val - 1
    omega⟩
  left_inv p := by
    obtain ⟨⟨a, b⟩, hab⟩ := p
    refine Subtype.ext ?_
    refine Prod.ext (Fin.ext rfl) (Fin.ext ?_)
    simp
  right_inv q := by
    obtain ⟨⟨a, b⟩, hab⟩ := q
    refine Subtype.ext ?_
    refine Prod.ext (Fin.ext rfl) (Fin.ext ?_)
    have h1 : 1 ≤ b.val := by
      have h := hab
      simp only [Fin.lt_def] at h
      omega
    exact Nat.sub_add_cancel h1

theorem card_upperDiag (k : ℕ) : Fintype.card (UpperDiag k) = k * (k + 1) / 2 := by
  rw [Fintype.card_congr (upperDiagEquiv k), card_strictUpper (k + 1)]
  rw [Nat.add_sub_cancel, Nat.mul_comm]

/-- **Dimension of the symmetric space: `k(k+1)/2`.** -/
theorem finrank_sym (k : ℕ) : Module.finrank ℝ (symSub k) = k * (k + 1) / 2 := by
  rw [(symEquiv k).finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact card_upperDiag k

/-- The trace functional on symmetric matrices. -/
def traceLM (k : ℕ) : symSub k →ₗ[ℝ] ℝ where
  toFun A := ∑ p, A.1 p p
  map_add' A B := Finset.sum_add_distrib
  map_smul' c A := by
    simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]

theorem traceLM_apply (A : symSub k) : traceLM k A = ∑ p, A.1 p p := rfl

/-- The trace is onto: `E₀₀` has trace one. -/
theorem range_traceLM (k : ℕ) (hk : 0 < k) : LinearMap.range (traceLM k) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  refine ⟨x • (⟨fun p q =>
      if p = (⟨0, hk⟩ : Fin k) ∧ q = (⟨0, hk⟩ : Fin k) then (1 : ℝ) else 0, ?_⟩ : symSub k), ?_⟩
  · intro p q
    by_cases h : p = (⟨0, hk⟩ : Fin k) ∧ q = (⟨0, hk⟩ : Fin k)
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · have h' : ¬ (q = (⟨0, hk⟩ : Fin k) ∧ p = (⟨0, hk⟩ : Fin k)) :=
        fun hh => h ⟨hh.2, hh.1⟩
      simp only [h, h']
  · rw [LinearMap.map_smul, traceLM_apply]
    have hsum : (∑ p : Fin k,
        (if p = (⟨0, hk⟩ : Fin k) ∧ p = (⟨0, hk⟩ : Fin k) then (1 : ℝ) else 0)) = 1 := by
      rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
      · simp
      · intro b _ hb
        by_cases h : b = (⟨0, hk⟩ : Fin k)
        · exact absurd h hb
        · simp [h]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hsum, smul_eq_mul, mul_one]

/-- **`dim 𝒜 = k(k+1)/2 − 1`** (paper Proposition `prop:spec`). -/
theorem finrank_traceless (k : ℕ) (hk : 0 < k) :
    Module.finrank ℝ (LinearMap.ker (traceLM k)) = k * (k + 1) / 2 - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (traceLM k)
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ ℝ) = 1 := by simp
  rw [range_traceLM k hk, htop, finrank_sym k] at h
  omega

end SDPFormal.Audit11
