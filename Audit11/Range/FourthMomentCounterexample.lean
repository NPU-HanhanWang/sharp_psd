import Audit11.Foundation.Statements

/-!
Module `Audit11.Range.FourthMomentCounterexample`: Fourth-moment counterexample.

See `Audit11/Range/README.md` for the group layout.
-/

open Finset SDPFormal
namespace Paper11

noncomputable def squarePath (t : ℝ) : Mat 4 2 :=
  fun i p => Real.cos t * sqY i p + Real.sin t * sqU i p

theorem squarePath_unit (t : ℝ) : UnitRows (squarePath t) := by
  intro i
  fin_cases i <;> norm_num [squarePath, sqY, sqU, Fin.sum_univ_two, neg_sq]

theorem squarePath_value (t : ℝ) : Fval (Qa sqY (3/2)) (squarePath t) = 4 := by
  norm_num [Fval, Qa, gram, squarePath, sqY, sqU, Fin.sum_univ_four, Fin.sum_univ_two]
  linear_combination 4 * (Real.sin_sq_add_cos_sq t)

private theorem squarePath_not_orbit {t : ℝ} (ht : 0 < t) (hπ : t < Real.pi / 2) :
    ¬ orbit sqY (squarePath t) := by
  rintro ⟨O, hO, hp⟩
  let Y : Matrix (Fin 4) (Fin 2) ℝ := sqY
  have hrow (i : Fin 2) (p : Fin 2) : O i p = squarePath t i.castSucc.castSucc p := by
    have h := congrFun (congrFun hp i.castSucc.castSucc) p
    have hmul : (Y * O : Matrix (Fin 4) (Fin 2) ℝ) i.castSucc.castSucc p = O i p := by
      rw [Matrix.mul_apply]
      fin_cases i <;> simp [Y, sqY, Fin.sum_univ_two]
    exact hmul.symm.trans h.symm
  have horth := congrFun (congrFun hO (0 : Fin 2)) (1 : Fin 2)
  norm_num [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hrow,
    squarePath, sqY, sqU] at horth
  have hc := Real.cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith [Real.pi_pos], hπ⟩)
  have hs := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
  nlinarith [mul_pos hc hs]

/-- Centering, tightness and the third moment do not imply strictness modulo O(2). -/
theorem square_not_strict_without_fourth_moment :
    Frame sqY ∧ ThirdMoment sqY ∧ ¬ strictMaximum (Qa sqY (3/2)) sqY := by
  refine ⟨sqY_frame, sqY_third, ?_⟩
  rintro ⟨_, ε, hε, hstrict⟩
  have hzero : squarePath 0 = sqY := by
    ext i p
    simp [squarePath]
  have hcont : Continuous (fun (t : ℝ) (i : Fin 4) (p : Fin 2) => squarePath t i p) := by
    unfold squarePath
    exact continuous_pi fun i => continuous_pi fun p => by fun_prop
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) ε hε
  let t := min (δ/2) (Real.pi/4)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have hd : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have hπ : t < Real.pi/2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  exact squarePath_not_orbit ht hπ
    (hstrict _ (squarePath_unit t) (by
      simpa only [hzero] using hclose (by simpa [Real.dist_eq, abs_of_pos ht] using hd))
      ((squarePath_value t).trans sqY_Fval.symm))

end Paper11
