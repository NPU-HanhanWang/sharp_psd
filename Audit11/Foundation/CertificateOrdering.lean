import Audit11.Foundation.Statements

/-!
Module `Audit11.Foundation.CertificateOrdering`: Ordering of dual certificates.

See `Audit11/Foundation/README.md` for the group layout.
-/

open Finset SDPFormal
noncomputable section

namespace Paper11

def rowBound (q : Mat n n) (y : Mat n k) (i : Fin n) : ℝ :=
  q i i - dval q y i + ∑ j ∈ univ.erase i, |q i j|

def unitRayleigh (q : Mat n n) : Set ℝ :=
  {r | ∃ v : Fin n → ℝ, (∑ i, (v i)^2) = 1 ∧ r = dotProduct v (q.mulVec v)}

private def starCost : Mat 3 3 := !![2,1,1; 1,2,0; 1,0,2]

/-- The norm-based upper certificate in Proposition 7.3 can be strictly smaller.
For PSD costs the maximum Rayleigh quotient is the operator norm. -/
theorem certificate_order_counterexample :
    ∃ (q : Mat 3 3) (y : Mat 3 3), q.PosSemidef ∧ UnitRows y ∧
      (∀ i, dval q y i = 2) ∧ (∀ i, rowBound q y i ≤ 2) ∧
      rowBound q y 0 = 2 ∧ sSup (unitRayleigh q) - 2 ≤ 3/2 := by
  let y : Mat 3 3 := 1
  have hf (v : Fin 3 → ℝ) : dotProduct v (starCost.mulVec v) =
      2 * ((v 0)^2 + (v 1)^2 + (v 2)^2) + 2 * v 0 * (v 1 + v 2) := by
    simp [starCost, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  have hPSD : starCost.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [starCost, Matrix.conjTranspose_apply]
    · change 0 ≤ dotProduct v (starCost.mulVec v)
      rw [hf]
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0 + v 2),
        sq_nonneg (v 1), sq_nonneg (v 2)]
  have hu : UnitRows y := by
    intro i
    fin_cases i <;> norm_num [y, Matrix.one_apply, Fin.sum_univ_three]
  have hd (i : Fin 3) : dval starCost y i = 2 := by
    fin_cases i <;> norm_num [dval, QYrow, y, starCost, Matrix.one_apply, Fin.sum_univ_three]
  have hb (i : Fin 3) : rowBound starCost y i = if i = 0 then 2 else 1 := by
    rw [rowBound, hd]
    have he := Finset.sum_erase_add univ (fun l : Fin 3 => |starCost i l|) (mem_univ i)
    fin_cases i <;> norm_num [starCost, Fin.sum_univ_three] at he ⊢
  refine ⟨starCost, y, hPSD, hu, hd, fun i => ?_, by simpa using hb 0, ?_⟩
  · rw [hb]
    split <;> norm_num
  · apply sub_le_iff_le_add.mpr
    apply csSup_le
    · exact ⟨_, ![1,0,0], by norm_num [Fin.sum_univ_three], rfl⟩
    · rintro r ⟨v, hv, rfl⟩
      rw [hf]
      simp only [Fin.sum_univ_three] at hv
      nlinarith [sq_nonneg (v 1 - (2/3) * v 0), sq_nonneg (v 2 - (2/3) * v 0),
        sq_nonneg (v 0)]

end Paper11
