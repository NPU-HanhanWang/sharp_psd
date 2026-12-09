import Audit11.Foundation.Core
import Audit11.Foundation.Statements

/-!
Module `Audit11.Foundation.Rank`: Rank-related audit results.

See `Audit11/Foundation/README.md` for the group layout.
-/

open Finset
namespace SDPFormal.Audit11
variable {n k : ℕ}
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- At full column rank of QY, stationarity identifies the entire cost image. -/
theorem range_product {Q : Square n} {y : Matrix (Fin n) (Fin k) ℝ}
    (hr : Q.rank ≤ k) (hi : Function.Injective (Q*y).mulVecLin) :
    LinearMap.range (Q*y).mulVecLin = LinearMap.range Q.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨c,rfl⟩
    exact ⟨y.mulVec c,(Matrix.mulVec_mulVec c Q y)⟩
  · rw [LinearMap.finrank_range_of_inj hi]
    change Q.rank ≤ _
    simpa using hr

/-- A row with zero multiplier contributes nothing to the cost or the slack. -/
theorem inactive {Q : Square n} (hq : Q.PosSemidef) {y : Fin n → Fin k → ℝ}
    (hy : UnitRows y) (hk : 2 ≤ k) (hc : TauConcave Q y 0) (i : Fin n)
    (hi : ¬ 0 < dval Q y i) : dval Q y i = 0 ∧ ∀ j, Q i j = 0 := by
  obtain ⟨u,hu⟩ := psd_gram hq
  have hdiag := dval_ge_diag Q y hy hk hc i
  have hpos : 0 ≤ Q i i := by
    rw [hu]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hd : dval Q y i = 0 := by linarith
  refine ⟨hd,?_⟩
  have hz : Q i i = 0 := by linarith
  rw [hu] at hz ⊢
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun (j : Fin n) (_ : j ∈ univ) => mul_self_nonneg (u i j))).mp hz
  intro j
  apply Finset.sum_eq_zero
  intro l hl
  have h := hz' l hl
  have h' : u i l = 0 := by rcases mul_eq_zero.mp h with h|h <;> assumption
  simp [h']

/-- Algebraic recovery of the slack including inactive coordinates. -/
theorem rank_slack (Q : Square n) (hq : Q.PosSemidef) (y : Matrix (Fin n) (Fin k) ℝ)
    (hy : UnitRows y) (hk : 2 ≤ k) (hr : Q.rank ≤ k)
    (hc : TauConcave Q y 0) (hstat : Paper11.stationary Q y) :
    ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * (Matrix.diagonal (dval Q y) i j-Q i j) * v j := by
  classical
  let d := dval Q y
  let m (i : Fin n) : ℝ := if 0 < d i then 1 else 0
  let b (i : Fin n) : ℝ := if 0 < d i then d i else 1
  let w : Matrix (Fin n) (Fin k) ℝ := fun i p => m i * y i p
  have symmQ (i j : Fin n) : Q i j = Q j i := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hq.isHermitian j) i
  have off (i : Fin n) (hi : ¬ 0 < d i) := inactive hq hy hk hc i hi
  have leftQ (i j : Fin n) : m i * Q i j = Q i j := by
    by_cases h : 0 < d i
    · simp [m,h]
    · simp [m,h,(off i h).2 j]
  have rightQ (i j : Fin n) : Q i j * m j = Q i j := by
    rw [symmQ i j, mul_comm, leftQ]
  have act (p : Fin k) (i : Fin n) : (∑ j, Q i j * w j p) = d i * y i p := by
    simpa only [w, ← mul_assoc, rightQ] using
      (show (∑ j, Q i j * y j p) = d i * y i p from hstat i p)
  have bh (i : Fin n) : b i * m i = d i := by
    by_cases h : 0 < d i
    · simp [b,m,h]
    · simp [b,m,h,show d i = 0 from (off i h).1]
  have newid (i : Fin n) : dval Q w i = d i := by
    have e : ∀ p, QYrow Q w i p = QYrow Q y i p := by
      intro p
      simp only [QYrow,w,←mul_assoc,rightQ]
    simp only [dval,e,w,mul_assoc,← Finset.mul_sum]
    change m i * d i = d i
    by_cases h : 0 < d i
    · simp [m,h]
    · simp [m,h,show d i = 0 from (off i h).1]
  by_cases inj : Function.Injective (Q*y).mulVecLin
  · have full := range_product hr inj
    have spanQ (v : Fin n → ℝ) : ∃ c : Fin k → ℝ,
        ∀ i, ∑ j, Q i j*v j = b i * ∑ p, c p * w i p := by
      have mem : Q.mulVecLin v ∈ LinearMap.range (Q*y).mulVecLin := by
        rw [full]; exact ⟨v,rfl⟩
      obtain ⟨c,e⟩ := mem
      refine ⟨c,fun i => ?_⟩
      have eqs : ∀ i p, (Q*y) i p = d i * y i p := hstat
      have h := congrFun e i
      change (∑ p, (Q*y) i p*c p) = ∑ j, Q i j*v j at h
      rw [← h]
      simp only [eqs,w,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [← bh i]
      ring
    have hs := rank_eq_branch Q w b (fun i => by dsimp [b]; split <;> positivity)
      symmQ (fun i p => by rw [act]; dsimp [w]; rw [← mul_assoc,bh]) spanQ
    intro v
    have h := hs (fun i => m i*v i)
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : i=j
    · subst j
      by_cases hi : 0<d i
      · simp [m,b,hi,d]
      · simp [m,b,hi,(off i hi).1,(off i hi).2 i]
    · simp only [Matrix.diagonal_apply_ne _ e,zero_sub]
      have l := leftQ i j
      have r := rightQ i j
      linear_combination (v i*v j) * (l + m i * r)
  · have ker : ∃ z : Fin k → ℝ, z ≠ 0 ∧ (Q*y).mulVecLin z = 0 := by
      by_contra! h
      apply inj
      apply (LinearMap.ker_eq_bot).mp
      apply eq_bot_iff.mpr
      intro z hz
      by_contra hn
      exact h z hn hz
    obtain ⟨z,hz,h0⟩ := ker
    have wz (i : Fin n) : ∑ p, w i p * z p = 0 := by
      by_cases hi : 0 < d i
      · have h := congrFun h0 i
        change (∑ p, (Q*y) i p*z p) = 0 at h
        have e : ∀ p, (Q*y) i p = d i * y i p := hstat i
        simp only [e,mul_assoc,← Finset.mul_sum] at h
        simpa [w,m,hi] using (mul_eq_zero.mp h).resolve_left hi.ne'
      · simp [w,m,hi]
    have cw : TauConcave Q w 0 := by
      intro V tan
      let U : Fin n → Fin k → ℝ := fun i p => m i*V i p
      have tU : IsTangent y U := by
        intro i
        simpa only [U,w,mul_left_comm,mul_assoc] using tan i
      have h := hc U tU
      simp only [zero_div,zero_mul] at h ⊢
      have qpart (i : Fin n) (p : Fin k) :
          U i p*(∑ j,Q i j*U j p) = V i p*(∑ j,Q i j*V j p) := by
        simp only [U,← mul_assoc,rightQ]
        rw [mul_comm (m i) (V i p),mul_assoc,Finset.mul_sum]
        simp only [← mul_assoc,leftQ]
      have dpart (i : Fin n) : dval Q y i*(∑ p,(U i p)^2) =
          dval Q w i*(∑ p,(V i p)^2) := by
        rw [newid]
        by_cases hi : 0 < d i
        · simp [U,m,hi,d]
        · simp [(off i hi).1,show d i = 0 from (off i hi).1]
      simpa only [hessForm,qpart,dpart] using h
    simpa only [show dval Q w = dval Q y from funext newid] using psd_of_null_vector Q w cw z hz wz

theorem cost_rank_globality : Paper11.costRankGlobality := by
  intro n k hn hk Q y hq hr hy stat hc
  have hs := rank_slack Q hq y hy hk hr hc stat
  apply le_antisymm
  · exact le_csSup (feasible_bounded Q) ⟨gram y,gram_elliptope y hy,rfl⟩
  · apply csSup_le
    · exact ⟨_,gram y,gram_elliptope y hy,rfl⟩
    · rintro v ⟨X,hX,rfl⟩
      obtain ⟨u,rfl⟩ := psd_gram hX.1
      exact cost_rank_threshold_of_psd Q y hs u (fun i => by simpa [gram,pow_two] using hX.2 i)

#print axioms cost_rank_globality
/-- The strict-curvature alternative in Rayleigh form. -/
theorem rank_escape (n k : ℕ) (hn : 0<n) (hk : 2≤k) (q : Square n)
    (y : Matrix (Fin n) (Fin k) ℝ) (hq : q.PosSemidef) (hr : q.rank≤k)
    (hy : UnitRows y) (stat : Paper11.stationary q y) (gap : Fval q y ≠ Paper11.valSDP q) :
    ∃ v, IsTangent y v ∧ 0 < hessForm q y v := by
  by_contra! h
  apply gap
  apply cost_rank_globality n k hn hk q y hq hr hy stat
  intro v hv
  simpa using h v hv

#print axioms rank_escape
end SDPFormal.Audit11
