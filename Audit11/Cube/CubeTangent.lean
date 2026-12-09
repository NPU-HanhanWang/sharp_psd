import Audit11.Cube.CubeAffine

/-!
Module `Audit11.Cube.CubeTangent`: Tangent space on the cube.

See `Audit11/Cube/README.md` for the group layout.
-/

open Finset
noncomputable section
namespace Paper11

variable {k : ℕ}

/-- The off-diagonal ordered pairs use distinct `(degree-two character, coordinate)` slots. -/
theorem cube_degree_two_slots_le (g₀ : Finset (Fin k) → Fin k → ℝ) (hg : ∀ A l, 0 ≤ g₀ A l) :
    (∑ i : Fin k, ∑ l ∈ (univ : Finset (Fin k)).erase i, g₀ {i,l} l) ≤
      ∑ A : Finset (Fin k), if 2 ≤ A.card then ∑ l, g₀ A l else 0 := by
  classical
  let s := (Finset.univ : Finset (Fin k)).offDiag
  let f (p : Fin k × Fin k) : Finset (Fin k) × Fin k := ({p.1,p.2},p.2)
  let g (p : Finset (Fin k) × Fin k) : ℝ := g₀ p.1 p.2
  let t := ((univ : Finset (Finset (Fin k))).filter fun A => 2 ≤ A.card) ×ˢ (univ : Finset (Fin k))
  have hl : (∑ i : Fin k, ∑ l ∈ (univ : Finset (Fin k)).erase i, g₀ {i,l} l) =
      ∑ p ∈ s, g (f p) := by
    have hs : s = ((univ : Finset (Fin k)) ×ˢ (univ : Finset (Fin k))).filter (fun p => p.1 ≠ p.2) := by
      ext p; simp [s]
    rw [hs, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (univ : Finset (Fin k)).erase i = univ.filter (fun l => i ≠ l) by
      ext l; simp [ne_comm], Finset.sum_filter]
  have ht : (∑ A : Finset (Fin k), if 2 ≤ A.card then ∑ l, g₀ A l else 0) = ∑ p ∈ t, g p := by
    simp only [t, Finset.sum_product, Finset.sum_filter, g]
  have hf : Set.InjOn f (↑s : Set (Fin k × Fin k)) := by
    rintro ⟨i,j⟩ hi ⟨l,m⟩ hl he
    have hcard : i ≠ j := (Finset.mem_offDiag.mp hi).2.2
    have hsnd : j = m := congrArg Prod.snd he
    subst m
    have hfst : ({i,j} : Finset (Fin k)) = {l,j} := congrArg Prod.fst he
    have hm : i ∈ ({l,j} : Finset (Fin k)) := hfst ▸ Finset.mem_insert_self i {j}
    have hei : i = l := by simpa [hcard] using hm
    rw [hei]
  have hsub : s.image f ⊆ t := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    have hne := (Finset.mem_offDiag.mp ha).2.2
    simp [t, f, hne]
  rw [hl, ht, ← Finset.sum_image hf]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hg p.1 p.2)

theorem cube_degree_two_slot_bound (v : Cube k → Fin k → ℝ) :
    (∑ i : Fin k, ∑ l ∈ (univ : Finset (Fin k)).erase i, (coeff v {i,l} l)^2) ≤ higher v :=
  cube_degree_two_slots_le (fun A l => (coeff v A l)^2) (fun _ _ => sq_nonneg _)

theorem cube_offdiag_sum_sq_le (v : Fin k → Fin k → ℝ) (hk : 0 < k) (i : Fin k) :
    (∑ l ∈ (univ : Finset (Fin k)).erase i, v i l)^2 ≤ ((k:ℝ)-1) *
      ∑ l ∈ (univ : Finset (Fin k)).erase i, (v i l)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ.erase i) (fun _ => (1:ℝ)) (v i)
  have hs : (↑((univ : Finset (Fin k)).erase i).card : ℝ) = (k:ℝ)-1 := by
    rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hs] using h

theorem cube_tangent_walsh (v : Cube k → Fin k → ℝ) (hk : 0 < k)
    (hv : ∀ s, ∑ l, balanced k s l * v s l = 0) (T : Finset (Fin k)) :
    (∑ l, coeff v (symmDiff T {l}) l) = 0 := by
  let c : ℝ := Real.sqrt (1/(k:ℝ))
  have hc : c ≠ 0 := by
    apply ne_of_gt
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    exact Real.sqrt_pos.mpr (one_div_pos.mpr hk')
  have hid (s : Cube k) (l : Fin k) : balanced k s l * v s l = c * (chi {l} s * v s l) := by
    simp only [balanced, weighted, chi, Finset.prod_singleton, c]
    ring
  have hv' (s : Cube k) : ∑ l, chi {l} s * v s l = 0 := by
    have hh := hv s
    simp only [hid, ← Finset.mul_sum] at hh
    exact (mul_eq_zero.mp hh).resolve_left hc
  have hh : four (fun s => ∑ l, chi {l} s * v s l) T = 0 := by simp [hv', four]
  rw [four_sum] at hh
  simp only [four_twist] at hh
  exact hh

theorem cube_tangent_mean_relation (v : Cube k → Fin k → ℝ) (hk : 0 < k)
    (hv : ∀ s, ∑ l, balanced k s l * v s l = 0) (i : Fin k) :
    coeff v ∅ i + ∑ l ∈ (univ : Finset (Fin k)).erase i, coeff v {i,l} l = 0 := by
  have ha := cube_tangent_walsh v hk hv {i}
  rw [← Finset.add_sum_erase _ (fun l => coeff v (symmDiff {i} {l}) l) (Finset.mem_univ i)] at ha
  simp only [symmDiff_self] at ha
  have h0 : (⊥ : Finset (Fin k)) = ∅ := rfl
  rw [h0] at ha
  have he (l : Fin k) (hl : l ∈ (univ : Finset (Fin k)).erase i) :
      symmDiff ({i} : Finset (Fin k)) {l} = {i,l} := by
    have hne : i ≠ l := by simpa [ne_comm] using hl
    ext q
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    by_cases hi : q = i <;> by_cases hj : q = l <;> simp_all
  rw [← ha]
  congr 1
  exact Finset.sum_congr rfl fun l hl => by rw [he l hl]

/-- The sharp tangent mean–dispersion inequality from Proposition 5.9. -/
theorem balanced_cube_tangent_dispersion (v : Cube k → Fin k → ℝ) (hk : 2 ≤ k)
    (hv : ∀ s, ∑ l, balanced k s l * v s l = 0) :
    energy (coeff v ∅) ≤ ((k:ℝ)-1)*higher v := by
  have hi (i : Fin k) : (coeff v ∅ i)^2 ≤ ((k:ℝ)-1) *
      ∑ l ∈ (univ : Finset (Fin k)).erase i, (coeff v {i,l} l)^2 := by
    have h := cube_offdiag_sum_sq_le (fun i l => coeff v {i,l} l) (by omega) i
    have hmean := cube_tangent_mean_relation v (by omega) hv i
    rw [show (∑ l ∈ (univ : Finset (Fin k)).erase i, coeff v {i,l} l) = -(coeff v ∅ i) by linarith,
      neg_sq] at h
    exact h
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin k))) => hi i)
  simp only [energy, ← Finset.mul_sum] at hh ⊢
  exact hh.trans (mul_le_mul_of_nonneg_left (cube_degree_two_slot_bound v) (sub_nonneg.mpr hk'))

#print axioms balanced_cube_tangent_dispersion

end Paper11
