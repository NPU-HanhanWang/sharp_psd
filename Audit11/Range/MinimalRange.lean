import SDPFormal.Foundation.Basic

/-!
Module `Audit11.Range.MinimalRange`: Minimal-range example.

See `Audit11/Range/README.md` for the group layout.
-/

namespace MinimalRangeAudit
open SDPFormal
abbrev M := Matrix (Fin 3) (Fin 3) ℝ
abbrev V := Fin 3 → ℝ

noncomputable def frame : Matrix (Fin 3) (Fin 2) ℝ :=
  !![3/5, 4/5; 3/5, -4/5; 1, 0]
noncomputable def C : M := !![1,-7/25,3/5; -7/25,1,3/5; 3/5,3/5,1]
noncomputable def W : M := !![25/112,-25/224,25/224;
  -25/224,25/112,25/224;25/224,25/224,25/112]
noncomputable def cut (Q : M) (x : V) := ∑ i, ∑ j, Q i j * x i * x j
def Sign (x : V) := ∀ i, x i = 1 ∨ x i = -1
def Supported (Q : M) := ∀ j, ∃ w : V, C.mulVec w = fun i => Q i j

theorem frame_ok : UnitRows frame ∧ gram frame = C := by
  constructor
  · intro i
    fin_cases i <;> norm_num [frame, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [gram, frame, C, Fin.sum_univ_succ]

theorem feasible : W.PosSemidef ∧ frobSq W C = 1 := by
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [W, Matrix.conjTranspose_apply]
    · intro x
      simp [dotProduct, Matrix.mulVec, W, Fin.sum_univ_succ]
      nlinarith [sq_nonneg (x 0 + x 1 + 2*x 2), sq_nonneg (x 0-x 1)]
  · norm_num [W,C,frobSq, Fin.sum_univ_succ]

theorem competitor (x : V) (hx : Sign x) : cut W x ≤ 25/28 := by
  rcases hx 0 with h|h <;> rcases hx 2 with g|g <;> rcases hx 1 with f|f <;>
    norm_num [cut,W,Fin.sum_univ_succ,h,g,f]

theorem supported_lower (Q : M) (hs : Supported Q) (hq : Q.PosSemidef)
    (hn : frobSq Q C = 1) (t : ℝ) (ht : ∀ x, Sign x → cut Q x ≤ t) : 605/677 ≤ t := by
  have rel (j : Fin 3) : 5 * (Q 0 j + Q 1 j) = 6 * Q 2 j := by
    obtain ⟨w, hw⟩ := hs j
    have a := congrFun hw 0
    have b := congrFun hw 1
    have c := congrFun hw 2
    norm_num [C, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at a b c
    linarith
  have symmQ (i j : Fin 3) : Q i j = Q j i := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hq.isHermitian j) i
  have cutA := ht ![1,1,1] (by intro i; fin_cases i <;> norm_num)
  have cutB := ht ![1,-1,1] (by intro i; fin_cases i <;> norm_num)
  have cutD := ht ![-1,1,1] (by intro i; fin_cases i <;> norm_num)
  norm_num [frobSq,cut,C,Fin.sum_univ_succ] at hn cutA cutB cutD
  linarith only [hn, cutA, cutB, cutD, rel 0, rel 1, rel 2, symmQ 0 1, symmQ 0 2, symmQ 1 2]

theorem no_supported_optimum :
    ¬ ∃ Q : M, Q.PosSemidef ∧ frobSq Q C = 1 ∧ Supported Q ∧
      ∀ x, Sign x → ∃ z, Sign z ∧ cut Q x ≤ cut W z := by
  rintro ⟨Q,hq,hn,hs,h⟩
  have bad := supported_lower Q hs hq hn (25/28) (by
    intro x hx
    obtain ⟨z,hz,hle⟩ := h x hx
    exact hle.trans (competitor z hz))
  norm_num at bad

#print axioms frame_ok
#print axioms feasible
#print axioms competitor
#print axioms supported_lower
#print axioms no_supported_optimum
/-- Finite maximum comparison expressed without choosing maximizers. -/
def Conjecture91 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ y : Matrix (Fin n) (Fin 2) ℝ, UnitRows y →
  ∃ q : Matrix (Fin n) (Fin n) ℝ, q.PosSemidef ∧ frobSq q (gram y) = 1 ∧
    (∀ j, ∃ w, (gram y).mulVec w = fun i => q i j) ∧
    ∀ r : Matrix (Fin n) (Fin n) ℝ, r.PosSemidef → frobSq r (gram y) = 1 →
    ∀ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) →
    ∃ z : Fin n → ℝ, (∀ i, z i = 1 ∨ z i = -1) ∧
      (∑ i, ∑ j, q i j * x i * x j) ≤ ∑ i, ∑ j, r i j * z i * z j

theorem conjecture91_false : ¬ Conjecture91 := by
  intro h
  obtain ⟨q,hq,hn,hs,hmin⟩ := h 3 (by decide) frame frame_ok.1
  rw [frame_ok.2] at hn hs hmin
  exact no_supported_optimum ⟨q,hq,hn,hs,hmin W feasible.1 feasible.2⟩

#print axioms conjecture91_false
end MinimalRangeAudit
