import Audit11.Foundation.Core
import Audit11.Foundation.Oracle

/-!
Module `Audit11.Foundation.DualResidualExample`: A dual-residual example.

See `Audit11/Foundation/README.md` for the group layout.
-/

open Finset SDPFormal Filter
open scoped Topology
noncomputable section

namespace Paper11

def rationalRowCos (t : ℝ) := (1-t^2)/(1+t^2)
def rationalRowSin (t : ℝ) := 2*t/(1+t^2)
def residualRows (t : ℝ) : Mat 2 2 :=
  !![1,0; rationalRowCos t, rationalRowSin t]

private theorem allOnes2_sdp : SDPFormal.sdp (allOnes 2) = 4 := by
  have hmax : ∀ X : Mat 2 2, Elliptope X → frobSq (allOnes 2) X ≤ 4 := by
    intro X hX
    have h := Finset.sum_le_sum fun (i : Fin 2) (_ : i ∈ univ) =>
      Finset.sum_le_sum fun (j : Fin 2) (_ : j ∈ univ) => elliptope_entry_le_one hX i j
    simpa [frobSq, allOnes, Fin.sum_univ_two, show (2 : ℝ)*2 = 4 by norm_num] using h
  apply le_antisymm
  · exact csSup_le ⟨_, allOnes 2, allOnes_elliptope 2, rfl⟩ (by rintro v ⟨X,hX,rfl⟩; exact hmax X hX)
  · apply le_csSup (SDPFormal.Audit11.feasible_bounded _)
    exact ⟨allOnes 2, allOnes_elliptope 2, by norm_num [frobSq, allOnes, Fin.sum_univ_two]⟩

theorem residual_pair_exact (t : ℝ) :
    UnitRows (residualRows t) ∧
      (Matrix.diagonal (fun i => dval (allOnes 2) (residualRows t) i + (1 - rationalRowCos t)) -
        allOnes 2).PosSemidef ∧
      lengthF (gradQ (allOnes 2) (residualRows t)) = Real.sqrt (8*(rationalRowSin t)^2) ∧
      SDPFormal.sdp (allOnes 2) - Fval (allOnes 2) (residualRows t) = 2*(1-rationalRowCos t) := by
  set c := rationalRowCos t with hc
  set s := rationalRowSin t with hs
  have htrig : c^2 + s^2 = 1 := by
    dsimp [c, s, rationalRowCos, rationalRowSin]
    have hden : 1 + t^2 ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hd (i : Fin 2) : dval (allOnes 2) (residualRows t) i = 1+c := by
    fin_cases i
    · norm_num [residualRows, allOnes, dval, QYrow, Fin.sum_univ_two, ← hc, ← hs]
    · norm_num [residualRows, allOnes, dval, QYrow, Fin.sum_univ_two, ← hc, ← hs]
      nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [residualRows, Fin.sum_univ_two, ← hc, ← hs, htrig]
  · let z : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
    have hmat : Matrix.diagonal
        (fun i => dval (allOnes 2) (residualRows t) i + (1-rationalRowCos t)) - allOnes 2 =
          z * z.conjTranspose := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [hd, ← hc, allOnes, z, Matrix.diagonal_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply]
    rw [hmat]
    exact Matrix.posSemidef_self_mul_conjTranspose z
  · unfold lengthF
    congr 1
    have hg (i p : Fin 2) :
        gradQ (allOnes 2) (residualRows t) i p =
          2*(QYrow (allOnes 2) (residualRows t) i p - (1+c)*residualRows t i p) := by
      rw [gradQ, hd]
    simp only [ip, Fin.sum_univ_two, hg]
    norm_num [residualRows, allOnes, QYrow, Fin.sum_univ_two, ← hc, ← hs]
    have hprod : (c^2 + s^2 - 1) * c^2 = 0 := by rw [htrig]; ring
    nlinarith [hprod]
  · have htrace : (∑ i, dval (allOnes 2) (residualRows t) i) =
        Fval (allOnes 2) (residualRows t) := trace_D_eq_F _ _
    rw [allOnes2_sdp, ← htrace]
    simp only [hd, Fin.sum_univ_two]
    change _ = 2*(1-c)
    ring

/-- For all positive residual thresholds a rational instance passes both tests
with a strictly positive gap and equality in the factor-two dual bound. -/
theorem small_residual_positive_gap (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ t : ℚ, 0 < t ∧ let y := residualRows (t : ℝ)
      let q := allOnes 2
      let bound := 1 - rationalRowCos (t : ℝ)
      UnitRows y ∧ q.PosSemidef ∧ 0 < bound ∧ bound < η ∧
        (Matrix.diagonal (fun i => dval q y i + bound) - q).PosSemidef ∧
        lengthF (gradQ q y) < ε ∧ SDPFormal.sdp q - Fval q y = 2*bound := by
  have hηcont : ContinuousAt (fun t : ℝ => 1-rationalRowCos t) 0 := by
    unfold rationalRowCos
    fun_prop (disch := norm_num)
  have hεcont : ContinuousAt (fun t : ℝ => Real.sqrt (8*(rationalRowSin t)^2)) 0 := by
    unfold rationalRowSin
    fun_prop (disch := norm_num)
  have hηnear := hηcont.eventually_lt continuousAt_const
    (show 1 - rationalRowCos 0 < η by simpa [rationalRowCos] using hη)
  have hεnear := hεcont.eventually_lt continuousAt_const
    (show Real.sqrt (8*(rationalRowSin 0)^2) < ε by simpa [rationalRowSin] using hε)
  obtain ⟨δ, hδ, near⟩ := Metric.eventually_nhds_iff.mp (hηnear.and hεnear)
  obtain ⟨t, ht, htd⟩ := exists_rat_btwn hδ
  have hcast : 0 < (t : ℝ) := ht
  have hd : dist (t : ℝ) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hcast]
    exact htd
  have hnear := near hd
  obtain ⟨hu, hs, hg, hv⟩ := residual_pair_exact (t : ℝ)
  refine ⟨t, by exact_mod_cast hcast, hu, (allOnes_elliptope 2).1, ?_,
    hnear.1, hs, hg.trans_lt hnear.2, hv⟩
  exact sub_pos.mpr ((div_lt_one₀ (by positivity)).2 (by
    nlinarith [sq_pos_of_ne_zero hcast.ne']))

end Paper11
