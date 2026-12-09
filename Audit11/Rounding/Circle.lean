import SDPFormal.Rounding.RoundMain

/-!
Module `Audit11.Rounding.Circle`: Fourier and integration examples on the circle.

See `Audit11/Rounding/README.md` for the group layout.
-/

open Finset MeasureTheory intervalIntegral
namespace SDPFormal.Audit11
variable {n : ℕ}

/-- Shift one row angle separately for each pair in the correlation integral. -/
theorem pair_all (a b : ℝ) :
    (1/(2*Real.pi)) * ∫ φ in (0:ℝ)..(2*Real.pi), sgncos (a-φ)*sgncos (b-φ)
      = (8/Real.pi^2) * ∑' k, fk (a-b) k := by
  let p := 2*Real.pi
  have hp : 0 < p := by dsimp [p]; positivity
  let z : ℤ := ⌊(a-b+Real.pi)/p⌋
  have lo := (le_div_iff₀ hp).mp (Int.floor_le ((a-b+Real.pi)/p))
  have hi := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((a-b+Real.pi)/p))
  have hb : |a - z*p - b| ≤ Real.pi := by
    change (z:ℝ)*p ≤ _ at lo
    change _ < ((z:ℝ)+1)*p at hi
    rw [abs_le]
    dsimp [p] at lo hi ⊢
    constructor <;> linarith
  have signShift (φ : ℝ) : sgncos (a-z*p-φ) = sgncos (a-φ) := by
    rw [show a-z*p-φ = (a-φ)-z*p by ring]
    simp [sgncos,p,Real.cos_sub_int_mul_two_pi]
  have harmonicShift (k : ℕ) : fk (a-z*p-b) k = fk (a-b) k := by
    have he : (k:ℝ)*(a-z*p-b) = (k:ℝ)*(a-b) - ((k:ℤ)*z:ℤ)*p := by
      push_cast
      ring
    simp only [fk, he, p, Real.cos_sub_int_mul_two_pi]
  simpa only [signShift,harmonicShift] using pair_mean_eq (a-z*p) b hb

theorem circle_rounding (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * Q i j * v j)
    (θ : Fin n → ℝ) :
    (8 / Real.pi ^ 2) * Fval Q (circleRow θ)
      ≤ (1 / (2 * Real.pi)) * ∫ φ in (0:ℝ)..(2 * Real.pi), cutVal Q θ φ := by
  classical
  have h8 : (0:ℝ) ≤ 8 / Real.pi ^ 2 := by positivity
  rw [cutVal_integral_eq]
  have hchain : (1 / (2 * Real.pi)) *
        (∑ i, ∑ j, Q i j * ∫ φ in (0:ℝ)..(2 * Real.pi),
          (sgncos (θ i - φ) * sgncos (θ j - φ)))
      = (8 / Real.pi ^ 2) * ∑' k, gS Q θ k := by
    calc (1 / (2 * Real.pi)) *
          (∑ i, ∑ j, Q i j * ∫ φ in (0:ℝ)..(2 * Real.pi),
            (sgncos (θ i - φ) * sgncos (θ j - φ)))
        = ∑ i, ∑ j, Q i j * ((1 / (2 * Real.pi)) * ∫ φ in (0:ℝ)..(2 * Real.pi),
            (sgncos (θ i - φ) * sgncos (θ j - φ))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          ring
      _ = ∑ i, ∑ j, Q i j * ((8 / Real.pi ^ 2) * (∑' k, fk (θ i - θ j) k)) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [pair_all (θ i) (θ j)]
      _ = (8 / Real.pi ^ 2) *
            (∑ i, ∑ j, Q i j * (∑' k, fk (θ i - θ j) k)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          ring
      _ = (8 / Real.pi ^ 2) *
            (∑ i, ∑ j, ∑' k, Q i j * fk (θ i - θ j) k) := by
          congr 1
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [tsum_mul_left]
      _ = (8 / Real.pi ^ 2) *
            (∑' k, ∑ i, ∑ j, Q i j * fk (θ i - θ j) k) := by
          congr 1
          have step1 : ∀ i, (∑ j, ∑' k, Q i j * fk (θ i - θ j) k)
              = ∑' k, ∑ j, Q i j * fk (θ i - θ j) k := by
            intro i
            exact (Summable.tsum_finsetSum (f := fun j k => Q i j * fk (θ i - θ j) k)
              (s := Finset.univ) (fun j _ => (summable_fk (θ i - θ j)).mul_left (Q i j))).symm
          calc ∑ i, ∑ j, ∑' k, Q i j * fk (θ i - θ j) k
              = ∑ i, ∑' k, ∑ j, Q i j * fk (θ i - θ j) k :=
                Finset.sum_congr rfl (fun i _ => step1 i)
            _ = ∑' k, ∑ i, ∑ j, Q i j * fk (θ i - θ j) k :=
                (Summable.tsum_finsetSum
                  (f := fun i k => ∑ j, Q i j * fk (θ i - θ j) k)
                  (s := Finset.univ)
                  (fun i _ => summable_finset_sum Finset.univ
                    (fun j _ => (summable_fk (θ i - θ j)).mul_left (Q i j)))).symm
      _ = (8 / Real.pi ^ 2) * ∑' k, gS Q θ k := by
          congr 1
  rw [hchain]
  have hgle : Fval Q (circleRow θ) ≤ ∑' k, gS Q θ k := by
    rw [← gS_one Q θ]
    have hst := Summable.sum_le_tsum (s := ({1} : Finset ℕ))
      (fun k _ => gS_nonneg Q hQ θ k) (summable_gS Q θ)
    simpa using hst
  exact mul_le_mul_of_nonneg_left hgle h8

#print axioms circle_rounding
end SDPFormal.Audit11

