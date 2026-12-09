/-
Explicit orthonormal vectors in the orthogonal complement of `span {e, col Y}`.

For the repeated frame `frameRepeat y (2c)` the rows indexed by `(l, j₀)` and `(c + l, j₀)`
are literally the same vector `y j₀`, so the difference of the corresponding coordinate
vectors is orthogonal to `e = (1,…,1)` and to every column of `Y`. Normalising by `√2` gives
`c - 1` orthonormal vectors.

This replaces an abstract appeal to the existence of an orthonormal basis of the complement;
it is the concrete realisation of Task 3 in the project plan.
-/
import Audit11.Geometry.FrameRepeat

/-!
Module `Audit11.HighRank.OrthoVec`: Explicit orthonormal vectors in the orthogonal complement.

See `Audit11/HighRank/README.md` for the group layout.
-/

open Finset

noncomputable section

namespace SDPFormal.Audit11

/-- The `a`-th coordinate vector of `ℝⁿ`. -/
noncomputable def coord {n : ℕ} (a : Fin n) : Fin n → ℝ := fun i => if i = a then 1 else 0

@[simp]
lemma coord_apply {n : ℕ} (a i : Fin n) : coord a i = if i = a then 1 else 0 := rfl

lemma sum_coord_mul {n : ℕ} (a : Fin n) (f : Fin n → ℝ) : ∑ i, coord a i * f i = f a := by
  simp only [coord, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

lemma sum_coord {n : ℕ} (a : Fin n) : ∑ i, coord a i = 1 := by
  simpa using sum_coord_mul a (fun _ => (1 : ℝ))

lemma sum_coord_coord {n : ℕ} (a b : Fin n) :
    ∑ i, coord a i * coord b i = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab; simp [sum_coord]
  · rw [if_neg hab]
    have h : ∑ i, coord a i * coord b i = coord b a := sum_coord_mul a (coord b)
    rw [h, coord_apply, if_neg hab]

/-! ### Pair vectors `(δ_a − δ_b)/√2` -/

/-- The normalised difference of two coordinate vectors. -/
noncomputable def pairVec {n : ℕ} (a b : Fin n) : Fin n → ℝ :=
  fun i => (Real.sqrt 2)⁻¹ * (coord a i - coord b i)

lemma pairVec_apply {n : ℕ} (a b i : Fin n) :
    pairVec a b i = (Real.sqrt 2)⁻¹ * (coord a i - coord b i) := rfl

lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma sum_pairVec_sq {n : ℕ} (a b : Fin n) (hab : a ≠ b) : ∑ i, pairVec a b i ^ 2 = 1 := by
  have h : ∀ i, pairVec a b i ^ 2
      = (Real.sqrt 2)⁻¹ ^ 2 * (coord a i - coord b i) ^ 2 := by
    intro i; simp only [pairVec]; ring
  simp only [h, ← Finset.mul_sum]
  have hexp : ∀ i, (coord a i - coord b i) ^ 2
      = coord a i * coord a i - 2 * (coord a i * coord b i) + coord b i * coord b i := by
    intro i; ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_coord_coord, sum_coord]
  have h2 : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, sqrt2_sq]
  rw [h2, if_neg hab]
  norm_num

lemma sum_pairVec {n : ℕ} (a b : Fin n) : ∑ i, pairVec a b i = 0 := by
  have h : ∀ i, pairVec a b i = (Real.sqrt 2)⁻¹ * coord a i - (Real.sqrt 2)⁻¹ * coord b i := by
    intro i; simp only [pairVec]; ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_coord, mul_one, sub_self]

lemma sum_pairVec_mul {n : ℕ} (a b : Fin n) (f : Fin n → ℝ) :
    ∑ i, pairVec a b i * f i = (Real.sqrt 2)⁻¹ * (f a - f b) := by
  have h : ∀ i, pairVec a b i * f i
      = (Real.sqrt 2)⁻¹ * (coord a i * f i) - (Real.sqrt 2)⁻¹ * (coord b i * f i) := by
    intro i; simp only [pairVec]; ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_coord_mul]
  ring

lemma sum_pairVec_orth {n : ℕ} (a b a' b' : Fin n)
    (h1 : a ≠ a') (h2 : a ≠ b') (h3 : b ≠ a') (h4 : b ≠ b') :
    ∑ i, pairVec a b i * pairVec a' b' i = 0 := by
  have hexp : ∀ i, pairVec a b i * pairVec a' b' i
      = (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ *
        ((coord a i * coord a' i - coord a i * coord b' i)
          - (coord b i * coord a' i - coord b i * coord b' i)) := by
    intro i; simp only [pairVec]; ring
  simp only [hexp, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_coord_coord]
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  ring

lemma sum_pairVec_self {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    ∑ i, pairVec a b i * pairVec a b i = 1 := by
  rw [← sum_pairVec_sq a b hab]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The explicit family for the repeated frame -/

/-- The row index `(l, j₀)` of the repeated frame. -/
noncomputable def repIdxA {n c : ℕ} (j₀ : Fin n) (l : Fin (c - 1)) : Fin (2 * c * n) :=
  finProdFinEquiv (⟨l.val, by have := l.isLt; omega⟩, j₀)

/-- The row index `(c + l, j₀)`, whose row equals that of `repIdxA`. -/
noncomputable def repIdxB {n c : ℕ} (j₀ : Fin n) (l : Fin (c - 1)) : Fin (2 * c * n) :=
  finProdFinEquiv (⟨c + l.val, by have := l.isLt; omega⟩, j₀)

lemma repIdxA_inj {n c : ℕ} (j₀ : Fin n) : Function.Injective (repIdxA (c := c) j₀) := by
  intro l l' h
  have h' := finProdFinEquiv.injective h
  have h1 : l.val = l'.val := by
    have hh := congrArg (fun p : Fin (2 * c) × Fin n => p.1.val) h'
    simpa using hh
  exact Fin.ext h1

lemma repIdxB_inj {n c : ℕ} (j₀ : Fin n) : Function.Injective (repIdxB (c := c) j₀) := by
  intro l l' h
  have h' := finProdFinEquiv.injective h
  have h1 : l.val = l'.val := by
    have hh := congrArg (fun p : Fin (2 * c) × Fin n => p.1.val) h'
    simp only at hh
    omega
  exact Fin.ext h1

lemma repIdxA_ne_B {n c : ℕ} (j₀ : Fin n) (l l' : Fin (c - 1)) :
    repIdxA (c := c) j₀ l ≠ repIdxB (c := c) j₀ l' := by
  intro h
  have h' := finProdFinEquiv.injective h
  have h1 : l.val = c + l'.val := by
    have hh := congrArg (fun p : Fin (2 * c) × Fin n => p.1.val) h'
    simpa using hh
  have h2 := l.isLt
  omega

lemma frameRepeat_rowA {n k c : ℕ} (y : Fin n → Fin k → ℝ) (j₀ : Fin n)
    (l : Fin (c - 1)) (p : Fin k) :
    frameRepeat y (2 * c) (repIdxA (c := c) j₀ l) p = y j₀ p := by
  rw [repIdxA, frameRepeat_apply]

/-- `c - 1` orthonormal vectors in the orthogonal complement of `span {e, col Y}` for the
`2c`-fold repeated frame. -/
theorem exists_ortho_complement {n k c : ℕ} (y : Fin n → Fin k → ℝ) (hn : 0 < n) :
    ∃ u : Fin (c - 1) → Fin (2 * c * n) → ℝ,
      (∀ l, ∑ i, u l i ^ 2 = 1) ∧
      (∀ l l', ∑ i, u l i * u l' i = if l = l' then 1 else 0) ∧
      (∀ l, ∑ i, u l i = 0) ∧
      (∀ l p, ∑ i, u l i * frameRepeat y (2 * c) i p = 0) := by
  classical
  refine ⟨fun l => pairVec (repIdxA (c := c) ⟨0, hn⟩ l) (repIdxB (c := c) ⟨0, hn⟩ l),
    fun l => sum_pairVec_sq _ _ (repIdxA_ne_B _ l l), ?_, fun l => sum_pairVec _ _,
    fun l p => ?_⟩
  · intro l l'
    by_cases h : l = l'
    · subst h
      rw [if_pos rfl]
      exact sum_pairVec_self _ _ (repIdxA_ne_B (⟨0, hn⟩ : Fin n) l l)
    · rw [if_neg h]
      exact sum_pairVec_orth _ _ _ _
        (fun he => h (repIdxA_inj _ he))
        (fun he => repIdxA_ne_B _ l l' he)
        (fun he => (repIdxA_ne_B _ l' l) he.symm)
        (fun he => h (repIdxB_inj _ he))
  · have hrow : frameRepeat y (2 * c) (repIdxA (c := c) ⟨0, hn⟩ l) p
        = frameRepeat y (2 * c) (repIdxB (c := c) ⟨0, hn⟩ l) p := by
      rw [frameRepeat_rowA, repIdxB, frameRepeat_apply]
    have := sum_pairVec_mul (repIdxA (c := c) ⟨0, hn⟩ l) (repIdxB (c := c) ⟨0, hn⟩ l)
      (fun i => frameRepeat y (2 * c) i p)
    rw [this, hrow, sub_self, mul_zero]

end SDPFormal.Audit11
