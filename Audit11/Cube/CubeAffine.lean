import Audit11.Cube.CubeSectors

/-!
Module `Audit11.Cube.CubeAffine`: Affine parametrization of the cube.

See `Audit11/Cube/README.md` for the group layout.
-/

open Finset
noncomputable section
namespace Paper11

variable {k : ℕ}

private theorem singleton_diff_distinct {i j : Fin k} (h : i ≠ j) :
    symmDiff ({i} : Finset (Fin k)) {j} = {i,j} := by
  ext p
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  by_cases hi : p = i <;> by_cases hj : p = j <;> simp_all

theorem singleton_diff_pair (i j l : Fin k) (hij : i ≠ j) :
    symmDiff ({l} : Finset (Fin k)) {i,j} =
      if l = i then {j} else if l = j then {i} else {i,j,l} := by
  by_cases hi : l = i
  · subst l
    simp only [↓reduceIte]
    ext p
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    by_cases hp : p = i <;> by_cases hq : p = j <;> simp_all
  · by_cases hj : l = j
    · subst l
      simp only [ite_eq_right hi]
      ext p
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hp : p = i <;> by_cases hq : p = j <;> simp_all
    · simp only [ite_eq_right hi, ite_eq_right hj]
      ext p
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hp : p = i <;> by_cases hq : p = j <;> by_cases hr : p = l <;> simp_all

/-- The higher-degree residual from §5.3, with the mean and degree one removed. -/
def higherResidual (x : Cube k → Fin k → ℝ) (s : Cube k) (p : Fin k) : ℝ :=
  residual x s p - coeff x ∅ p

theorem higherResidual_coeff (x : Cube k → Fin k → ℝ) (A : Finset (Fin k)) (p : Fin k) :
    coeff (higherResidual x) A p = if 2 ≤ A.card then coeff x A p else 0 := by
  change four (fun s => residual x s p - coeff x ∅ p) A = _
  rw [four_sub, show four (fun s => residual x s p) A = _ from residual_coeff x A p]
  have hc : four (fun _ => coeff x ∅ p) A = coeff x ∅ p * (if A = ∅ then 1 else 0) := by
    simpa only [mul_one, four_one] using (four_scale (coeff x ∅ p) (fun _ => 1) A)
  rw [hc]
  by_cases he : A = ∅
  · subst A; simp
  have hn : 1 ≤ A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  by_cases h1 : A.card = 1
  · simp [h1, he]
  · simp [h1, he, (show 2 ≤ A.card by omega)]

private def coeffDot (c d : Fin k → ℝ) : ℝ := ∑ p, c p * d p

private theorem coeffDot_comm (c d : Fin k → ℝ) : coeffDot c d = coeffDot d c := by
  unfold coeffDot
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem low_corr (x : Cube k → Fin k → ℝ) (T : Finset (Fin k))
    (b : Finset (Fin k) → Fin k → ℝ) :
    (∑ A, coeffDot (coeff x A - coeff (higherResidual x) A) (b (symmDiff A T))) =
    coeffDot (coeff x ∅) (b T) + ∑ l : Fin k, coeffDot (coeff x {l}) (b (symmDiff {l} T)) := by
  rw [split_degrees]
  have hbot : symmDiff (∅ : Finset (Fin k)) T = T := bot_symmDiff T
  have h0 : coeff (higherResidual x) ∅ = 0 := by funext p; simp [higherResidual_coeff]
  have h1 (l : Fin k) : coeff (higherResidual x) {l} = 0 := by funext p; simp [higherResidual_coeff]
  have hh (A : Finset (Fin k)) : (if 2 ≤ A.card then
      coeffDot (coeff x A - coeff (higherResidual x) A) (b (symmDiff A T)) else 0) = 0 := by
    split
    · rename_i hA
      have he : coeff (higherResidual x) A = coeff x A := by funext p; simp [higherResidual_coeff, hA]
      simp [he, coeffDot]
    · rfl
  simp only [hbot, h0, h1, sub_zero, hh, Finset.sum_const_zero, add_zero]

private theorem cube_convolution_split (x : Cube k → Fin k → ℝ) (hx : sphere x)
    (T : Finset (Fin k)) (hT : T ≠ ∅) :
    let h := coeff (higherResidual x)
    let r := four (fun s => energy (higherResidual x s)) T
    let L := fun A => coeff x A - h A
    coeffDot (coeff x ∅) (L T) + (∑ l, coeffDot (coeff x {l}) (L (symmDiff {l} T))) +
      2*(coeffDot (coeff x ∅) (h T) + ∑ l, coeffDot (coeff x {l}) (h (symmDiff {l} T))) + r = 0 := by
  intro h r L
  have he : (∑ A, coeffDot (coeff x A) (coeff x (symmDiff A T))) = 0 := by
    have e := convolution_energy x T
    simpa [coeffDot, show ∀ s, energy (x s) = 1 from hx, four_one, hT] using e
  have hr : (∑ A, coeffDot (h A) (h (symmDiff A T))) = r := convolution_energy (higherResidual x) T
  let e : Equiv.Perm (Finset (Fin k)) :=
    (show Function.Involutive (fun A => symmDiff A T) from fun A => symmDiff_symmDiff_cancel_right T A).toPerm _
  have hh : (∑ A, coeffDot (h A) (L (symmDiff A T))) =
      ∑ A, coeffDot (L A) (h (symmDiff A T)) := by
    have eq := Equiv.sum_comp e (fun A => coeffDot (h A) (L (symmDiff A T)))
    change (∑ A, coeffDot (h (symmDiff A T)) (L (symmDiff (symmDiff A T) T))) = _ at eq
    simp only [symmDiff_symmDiff_cancel_right] at eq
    exact eq.symm.trans (Finset.sum_congr rfl fun _ _ => coeffDot_comm _ _)
  have hs (A B : Finset (Fin k)) : coeffDot (coeff x A) (coeff x B) =
      coeffDot (L A) (L B) + coeffDot (L A) (h B) + coeffDot (h A) (L B) + coeffDot (h A) (h B) := by
    have hp (p : Fin k) : coeff x A p * coeff x B p =
        L A p * L B p + L A p * h B p + h A p * L B p + h A p * h B p := by
      dsimp [L]
      ring
    simp only [coeffDot, hp, Finset.sum_add_distrib]
  simp only [hs, Finset.sum_add_distrib, hh, hr] at he
  rw [show (∑ A, coeffDot (L A) (L (symmDiff A T))) = _ from low_corr x T L,
    show (∑ A, coeffDot (L A) (h (symmDiff A T))) = _ from low_corr x T h] at he
  linarith

/-- The singleton Walsh constraint in the notation of equation (22). -/
theorem cube_walsh_singleton (x : Cube k → Fin k → ℝ) (hx : sphere x) (i : Fin k) :
    (∑ p, coeff x ∅ p * coeff x {i} p) +
      (∑ l : Fin k, if l = i then 0 else ∑ p, coeff x {l} p * coeff x {i,l} p) +
      four (fun s => energy (higherResidual x s)) {i} / 2 = 0 := by
  let h := coeff (higherResidual x)
  let L := fun A => coeff x A - h A
  have h0 : h ∅ = 0 := by funext p; simp [h, higherResidual_coeff]
  have h1 : h {i} = 0 := by funext p; simp [h, higherResidual_coeff]
  have hh (l : Fin k) (hne : l ≠ i) : h {l,i} = coeff x {i,l} := by
    have hs : ({l,i} : Finset (Fin k)) = {i,l} := by ext j; simp [or_comm]
    funext p
    simp [h, higherResidual_coeff, hs, Ne.symm hne]
  have hLow (l : Fin k) : coeffDot (coeff x {l}) (L (symmDiff {l} {i})) =
      if l = i then coeffDot (coeff x {i}) (coeff x ∅) else 0 := by
    by_cases hl : l = i
    · simp [hl, L, h0]
    · rw [singleton_diff_distinct hl, ite_eq_right hl]
      have hs : ({l,i} : Finset (Fin k)) = {i,l} := by ext j; simp [or_comm]
      have hz : L {l,i} = 0 := by dsimp [L]; rw [hh l hl, hs, sub_self]
      simp [hz, coeffDot]
  have hHigh (l : Fin k) : coeffDot (coeff x {l}) (h (symmDiff {l} {i})) =
      if l = i then 0 else coeffDot (coeff x {l}) (coeff x {i,l}) := by
    by_cases hl : l = i
    · simp [hl, h0, coeffDot]
    · rw [singleton_diff_distinct hl, ite_eq_right hl, hh l hl]
  have hsum := cube_convolution_split x hx {i} (by simp)
  change coeffDot (coeff x ∅) (L {i}) + (∑ l, coeffDot (coeff x {l}) (L (symmDiff {l} {i}))) +
    2 * (coeffDot (coeff x ∅) (h {i}) + ∑ l, coeffDot (coeff x {l}) (h (symmDiff {l} {i}))) + _ = 0 at hsum
  have hLi : L {i} = coeff x {i} := by simp [L, h1]
  have he : coeffDot (coeff x ∅) (h {i}) = 0 := by simp [h1, coeffDot]
  simp only [hLi, he, hLow, hHigh, Finset.sum_ite_eq', mem_univ, ite_true, zero_add,
    coeffDot_comm (coeff x {i}) (coeff x ∅)] at hsum
  simp only [coeffDot] at hsum
  linarith

/-- The pair Walsh constraint in the notation of equation (23). -/
theorem cube_walsh_pair (x : Cube k → Fin k → ℝ) (hx : sphere x) (i j : Fin k) (hij : i ≠ j) :
    (∑ p, coeff x {i} p * coeff x {j} p) + (∑ p, coeff x ∅ p * coeff x {i,j} p) +
      (∑ l : Fin k, if l = i ∨ l = j then 0 else ∑ p, coeff x {l} p * coeff x {i,j,l} p) +
      four (fun s => energy (higherResidual x s)) {i,j} / 2 = 0 := by
  let h := coeff (higherResidual x)
  let L := fun A => coeff x A - h A
  have h1 (l : Fin k) : h {l} = 0 := by funext p; simp [h, higherResidual_coeff]
  have hp : h {i,j} = coeff x {i,j} := by funext p; simp [h, higherResidual_coeff, hij]
  have ht (l : Fin k) (hi : l ≠ i) (hj : l ≠ j) : h {i,j,l} = coeff x {i,j,l} := by
    funext p
    simp [h, higherResidual_coeff, hij, Ne.symm hi, Ne.symm hj]
  have hLow (l : Fin k) : coeffDot (coeff x {l}) (L (symmDiff {l} {i,j})) =
      (if l = i then coeffDot (coeff x {i}) (coeff x {j}) else 0) +
      (if l = j then coeffDot (coeff x {i}) (coeff x {j}) else 0) := by
    rw [singleton_diff_pair i j l hij]
    by_cases hi : l = i
    · subst l; simp [L, h1, hij]
    · by_cases hj : l = j
      · subst l; simp [L, h1, Ne.symm hij, coeffDot_comm (coeff x {j}) (coeff x {i})]
      · simp [L, hi, hj, ht l hi hj, coeffDot]
  have hHigh (l : Fin k) : coeffDot (coeff x {l}) (h (symmDiff {l} {i,j})) =
      if l = i ∨ l = j then 0 else coeffDot (coeff x {l}) (coeff x {i,j,l}) := by
    rw [singleton_diff_pair i j l hij]
    by_cases hi : l = i
    · simp [hi, h1, coeffDot]
    · by_cases hj : l = j
      · simp [hj, Ne.symm hij, h1, coeffDot]
      · simp [hi, hj, ht l hi hj]
  have hsum := cube_convolution_split x hx {i,j} (by simp)
  change coeffDot (coeff x ∅) (L {i,j}) + (∑ l, coeffDot (coeff x {l}) (L (symmDiff {l} {i,j}))) +
    2 * (coeffDot (coeff x ∅) (h {i,j}) + ∑ l, coeffDot (coeff x {l}) (h (symmDiff {l} {i,j}))) + _ = 0 at hsum
  have he : coeffDot (coeff x ∅) (L {i,j}) = 0 := by simp [L, hp, coeffDot]
  simp only [he, hp, hLow, hHigh, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ,
    ite_true, zero_add] at hsum
  simp only [coeffDot] at hsum
  linarith

/-- Sphere-valued affine cube maps have orthogonal mean and first-degree coefficients. -/
theorem affine_cube_coefficients_orthogonal (x : Cube k → Fin k → ℝ) (hx : sphere x)
    (hhigh : higher x = 0) :
    (∀ i : Fin k, ∑ p, coeff x ∅ p * coeff x {i} p = 0) ∧
    (∀ i j : Fin k, i ≠ j → ∑ p, coeff x {i} p * coeff x {j} p = 0) ∧
    energy (coeff x ∅) + (∑ i, energy (coeff x {i})) = 1 := by
  have hpoint (s : Cube k) (p : Fin k) : higherResidual x s p = 0 := by
    unfold higherResidual residual
    rw [affine_of_higher_zero x hhigh s p]
    ring
  have hres (T : Finset (Fin k)) : four (fun s => energy (higherResidual x s)) T = 0 := by
    simp [four, energy, hpoint]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have h := cube_walsh_singleton x hx i
    have hh (l : Fin k) : (if l = i then 0 else ∑ p, coeff x {l} p * coeff x {i,l} p) = 0 := by
      by_cases hli : l = i
      · simp [hli]
      · simp [hli, (higher_zero_iff x).mp hhigh {i,l} (by simp [Ne.symm hli])]
    simpa only [hh, hres, Finset.sum_const_zero, zero_div, add_zero] using h
  · intro i j hij
    have h := cube_walsh_pair x hx i j hij
    have hp : coeff x {i,j} = 0 := (higher_zero_iff x).mp hhigh _ (by simp [hij])
    have hh (l : Fin k) : (if l = i ∨ l = j then 0 else ∑ p, coeff x {l} p * coeff x {i,j,l} p) = 0 := by
      by_cases hl : l = i ∨ l = j
      · simp [hl]
      · push Not at hl
        simp [hl.1, hl.2, (higher_zero_iff x).mp hhigh {i,j,l} (by simp [hij, Ne.symm hl.1, Ne.symm hl.2])]
    simpa only [hp, hh, hres, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_div, add_zero] using h
  · simpa only [hhigh, add_zero] using mass_split x hx

theorem cube_global_at_one_affine (x : Cube k → Fin k → ℝ) (hx : sphere x)
    (hmax : cubeValue 1 x = 1) :
    (∀ s j, x s j = coeff x ∅ j + degreeOne x s j) ∧
    (∀ i : Fin k, ∑ p, coeff x ∅ p * coeff x {i} p = 0) ∧
    (∀ i j : Fin k, i ≠ j → ∑ p, coeff x {i} p * coeff x {j} p = 0) ∧
    energy (coeff x ∅) + (∑ i, energy (coeff x {i})) = 1 := by
  have hh := (extremal_spectral_support x hx 1).2.2.mp hmax
  exact ⟨affine_of_higher_zero x hh, affine_cube_coefficients_orthogonal x hx hh⟩

#print axioms cube_global_at_one_affine
#print axioms cube_walsh_singleton
#print axioms cube_walsh_pair

end Paper11
