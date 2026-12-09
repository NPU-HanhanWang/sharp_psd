import SDPFormal.Foundation.Basic

/-!
Module `Audit11.Range.Range`: Range example.

See `Audit11/Range/README.md` for the group layout.
-/

namespace RangeAudit
open SDPFormal
abbrev M := Matrix (Fin 4) (Fin 4) ℝ
abbrev V := Fin 4 → ℝ

noncomputable def frame : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 0; 1, 0; -1/2, Real.sqrt 3/2; -1/2, -Real.sqrt 3/2]
noncomputable def C : M := !![1,1,-1/2,-1/2; 1,1,-1/2,-1/2;
  -1/2,-1/2,1,-1/2; -1/2,-1/2,-1/2,1]
noncomputable def W : M := !![2/9,0,-1/9,-1/9; 0,0,0,0;
  -1/9,0,2/9,-1/9; -1/9,0,-1/9,2/9]
noncomputable def cut (Q : M) (x : V) := ∑ i, ∑ j, Q i j * x i * x j
def Sign (x : V) := ∀ i, x i = 1 ∨ x i = -1
def Supported (Q : M) := ∀ j, ∃ w : V, C.mulVec w = fun i => Q i j

theorem frame_ok : UnitRows frame ∧ gram frame = C := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor
  · intro i
    fin_cases i <;> norm_num [frame, Fin.sum_univ_succ] <;> nlinarith
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [gram, frame, C, Fin.sum_univ_succ] <;> nlinarith

theorem feasible : W.PosSemidef ∧ frobSq W C = 1 := by
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [W, Matrix.conjTranspose_apply]
    · intro x
      simp [dotProduct, Matrix.mulVec, W, Fin.sum_univ_succ]
      nlinarith [sq_nonneg (x 0-x 2), sq_nonneg (x 2-x 3), sq_nonneg (x 3-x 0)]
  · norm_num [W,C,frobSq, Fin.sum_univ_succ]

theorem competitor (x : V) (hx : Sign x) : cut W x ≤ 8/9 := by
  rcases hx 0 with h|h <;> rcases hx 2 with g|g <;> rcases hx 3 with f|f <;>
    norm_num [cut,W,Fin.sum_univ_succ,h,g,f]

theorem supported_lower (Q : M) (hs : Supported Q) (hq : Q.PosSemidef)
    (hn : frobSq Q C = 1) (t : ℝ) (ht : ∀ x, Sign x → cut Q x ≤ t) : 9/10 ≤ t := by
  have rel (j : Fin 4) : Q 0 j = Q 1 j ∧ Q 0 j + Q 2 j + Q 3 j = 0 := by
    obtain ⟨w, hw⟩ := hs j
    have ev (i : Fin 4) := congrFun hw i
    have a := ev 0
    have b := ev 1
    have c := ev 2
    have d := ev 3
    norm_num [C, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at a b c d
    constructor <;> linarith
  have symmQ (i j : Fin 4) : Q i j = Q j i := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hq.isHermitian j) i
  have cutA := ht ![1,1,-1,-1] (by intro i; fin_cases i <;> norm_num)
  have cutB := ht ![1,1,1,-1] (by intro i; fin_cases i <;> norm_num)
  have cutD := ht ![1,1,-1,1] (by intro i; fin_cases i <;> norm_num)
  norm_num [frobSq,cut,C,Fin.sum_univ_succ] at hn cutA cutB cutD
  linarith only [hn, cutA, cutB, cutD, (rel 0).1, (rel 1).1, (rel 2).1, (rel 3).1,
    (rel 0).2,(rel 1).2,(rel 2).2,(rel 3).2,symmQ 0 1,symmQ 0 2,symmQ 0 3,
    symmQ 1 2,symmQ 1 3,symmQ 2 3]

theorem no_supported_optimum :
    ¬ ∃ Q : M, Q.PosSemidef ∧ frobSq Q C = 1 ∧ Supported Q ∧
      ∀ x, Sign x → ∃ z, Sign z ∧ cut Q x ≤ cut W z := by
  rintro ⟨Q,hq,hn,hs,h⟩
  have bad := supported_lower Q hs hq hn (8/9) (by
    intro x hx
    obtain ⟨z,hz,hle⟩ := h x hx
    exact hle.trans (competitor z hz))
  norm_num at bad

#print axioms frame_ok
#print axioms feasible
#print axioms competitor
#print axioms supported_lower
#print axioms no_supported_optimum
end RangeAudit

