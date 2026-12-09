import Audit11.Foundation.PaperExamples
import Audit11.Cube.Walsh

/-!
Module `Audit11.Foundation.Attainment`: Attainment of the elliptope optimum.

See `Audit11/Foundation/README.md` for the group layout.
-/

open Finset SDPFormal
noncomputable section
namespace Paper11

variable {n k : ℕ}

private def signQuad (q : Mat n n) (s : Cube n) :=
  ∑ i, ∑ j, sgn (s i) * q i j * sgn (s j)

private theorem signQuad_le (q : Mat n n) (s : Cube n) : signQuad q s ≤ valCut q := by
  apply le_csSup
  · refine ⟨∑ i, ∑ j, |q i j|, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact (le_abs_self _).trans_eq (by rcases hz i with hi | hi <;> rcases hz j with hj | hj <;> simp [hi,hj])
  · exact ⟨fun i => sgn (s i), fun i => by cases hs : s i <;> simp [sgn, hs], rfl⟩

theorem continuous_valCut (n : ℕ) : Continuous (valCut : Mat n n → ℝ) := by
  classical
  let all := (Finset.univ : Finset (Cube n))
  have hne : all.Nonempty := ⟨fun _ => true, mem_univ _⟩
  have h : (valCut : Mat n n → ℝ) = fun q => all.sup' hne (signQuad q) := by
    funext q
    apply le_antisymm
    · obtain ⟨x, hx, he⟩ := exhaustive_sign_optimum q
      let s : Cube n := fun i => decide (x i = 1)
      have hsign (i : Fin n) : sgn (s i) = x i := by
        rcases hx i with hh | hh <;> norm_num [s, sgn, hh]
      have hs : signQuad q s = valCut q := by simpa only [signQuad, hsign] using he
      rw [← hs]
      exact Finset.le_sup' (signQuad q) (show s ∈ all from mem_univ _)
    · exact Finset.sup'_le _ _ fun s _ => signQuad_le q s
  rw [h]
  exact Continuous.finset_sup'_apply hne fun s _ => by unfold signQuad; fun_prop

private theorem sum_sign_pair (i j : Fin n) :
    (∑ s : Cube n, sgn (s i) * sgn (s j)) = if i = j then (2:ℝ)^n else 0 := by
  have he : (∑ s : Cube n, sgn (s i) * sgn (s j)) / (2:ℝ)^n =
      four (fun _ => 1) (symmDiff ({i} : Finset (Fin n)) {j}) := by
    simp only [four, chi_diff, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by simp [chi]
  rw [four_one] at he
  by_cases hij : i = j
  · subst j
    have he' : (∑ s : Cube n, sgn (s i) * sgn (s i)) / (2:ℝ)^n = 1 := by
      simpa [symmDiff_self] using he
    simpa using ((div_eq_iff (by positivity)).mp he').trans (one_mul _)
  · simp [hij] at he ⊢
    exact he

theorem trace_le_valCut (q : Mat n n) : q.trace ≤ valCut q := by
  have havg : (∑ s : Cube n, signQuad q s) = (2:ℝ)^n * q.trace := by
    have hterm (s : Cube n) (i j : Fin n) :
        sgn (s i) * q i j * sgn (s j) = q i j * (sgn (s i) * sgn (s j)) := by ring
    simp only [signQuad, hterm, Matrix.trace]
    rw [Finset.sum_comm]
    have h (i : Fin n) :
        (∑ s : Cube n, ∑ j, q i j * (sgn (s i) * sgn (s j))) = (2:ℝ)^n * q i i := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, sum_sign_pair, mul_ite, mul_zero]
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hj; simp [hj.symm]
      · simp
    simp [h, Finset.mul_sum, Matrix.diag]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun s _ => signQuad_le q s)
  rw [havg] at hsum
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^n)
  simpa [Fintype.card_pi, mul_comm] using hsum

private theorem psd_abs_entry_le (q : Mat n n) (hq : q.PosSemidef) (i j : Fin n) :
    |q i j| ≤ (q i i + q j j) / 2 := by
  obtain ⟨u, rfl⟩ := SDPFormal.Audit11.psd_gram hq
  have hplus : 0 ≤ ∑ p, (u i p + u j p)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hminus : 0 ≤ ∑ p, (u i p - u j p)^2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [add_sq, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum] at hplus hminus
  unfold gram
  simp only [pow_two] at hplus hminus
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Normalized PSD-cost minimization in §4 has an optimizer in the entire PSD cone. -/
theorem normalizedValue_attained (hn : 0 < n) (y : Mat n 2) (hy : UnitRows y) :
    ∃ q : Mat n n, q.PosSemidef ∧ frobSq q (gram y) = 1 ∧ valCut q = normalizedValue y := by
  let C := gram y
  let S := {q : Mat n n | q.PosSemidef ∧ frobSq q C = 1 ∧ valCut q ≤ 1}
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  let q₀ : Mat n n := Matrix.diagonal (fun _ => (n:ℝ)⁻¹)
  have hq₀ : q₀ ∈ S := by
    have hdiag (i : Fin n) : C i i = 1 := by simpa [C, gram, pow_two] using hy i
    refine ⟨Matrix.posSemidef_diagonal_iff.mpr (fun _ => inv_nonneg.mpr hnR.le), ?_, ?_⟩
    · simp [frobSq, q₀, Matrix.diagonal_apply, ite_mul, hdiag, mul_inv_cancel₀ hnR.ne']
    · obtain ⟨x, hx, h⟩ := exhaustive_sign_optimum q₀
      rw [← h]
      have hpt (i : Fin n) : x i * (n : ℝ)⁻¹ * x i = (n : ℝ)⁻¹ := by
        rcases hx i with ht | ht <;> simp [ht]
      simp [q₀, Matrix.diagonal_apply, mul_ite, ite_mul, hpt, mul_inv_cancel₀ hnR.ne']
  have hpair : Continuous fun q : Mat n n => frobSq q C := by unfold frobSq; fun_prop
  have hpsd_closed : IsClosed {q : Mat n n | q.PosSemidef} := isClosed_setOfPred_posSemidef
  have hS : IsClosed S := hpsd_closed.inter
    ((isClosed_eq hpair continuous_const).inter (isClosed_le (continuous_valCut n) continuous_const))
  have hcompact : IsCompact S := by
    apply (isCompact_univ_pi fun _ : Fin n =>
      isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset hS
    rintro q ⟨hq, _, hval⟩
    refine Set.mem_pi.mpr fun i _ => Set.mem_pi.mpr fun j _ => ?_
    have ht : Matrix.trace q ≤ 1 := (trace_le_valCut q).trans hval
    have hdiag (p : Fin n) : q p p ≤ Matrix.trace q :=
      Finset.single_le_sum (fun j _ => hq.diag_nonneg (i := j)) (Finset.mem_univ p)
    have h := psd_abs_entry_le q hq i j
    exact abs_le.mp (show |q i j| ≤ 1 by linarith [hdiag i, hdiag j])
  obtain ⟨q, hq, hmin⟩ := hcompact.exists_isMinOn ⟨q₀, hq₀⟩ (continuous_valCut n).continuousOn
  obtain ⟨hpsd, hnorm, hlevel⟩ := hq
  have hleast (q' : Mat n n) (hp : q'.PosSemidef) (hr : frobSq q' C = 1) : valCut q ≤ valCut q' := by
    by_cases hh : valCut q' ≤ 1
    · exact hmin (show q' ∈ S from ⟨hp, hr, hh⟩)
    · exact hlevel.trans (le_of_not_ge hh)
  let T := {r : ℝ | ∃ q' : Mat n n, q'.PosSemidef ∧ frobSq q' C = 1 ∧ r = valCut q'}
  have hmem : valCut q ∈ T := ⟨q, hpsd, hnorm, rfl⟩
  have hl : valCut q ∈ lowerBounds T := by rintro _ ⟨q', hp, hr, rfl⟩; exact hleast q' hp hr
  exact ⟨q, hpsd, hnorm, (le_csInf ⟨_, hmem⟩ hl).antisymm (csInf_le ⟨_, hl⟩ hmem)⟩

theorem isCompact_elliptope (n : ℕ) : IsCompact {x : Mat n n | Elliptope x} := by
  have hclosed : IsClosed {x : Mat n n | Elliptope x} := by
    simp only [Elliptope, Set.ofPred_and, Set.ofPred_forall]
    exact isClosed_setOfPred_posSemidef.inter
      (isClosed_iInter fun i => isClosed_eq (continuous_id.matrix_elem i i) continuous_const)
  apply (isCompact_univ_pi fun _ : Fin n =>
    isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset hclosed
  rintro x ⟨hx, hd⟩
  refine Set.mem_pi.mpr fun i _ => Set.mem_pi.mpr fun j _ => ?_
  exact abs_le.mp ((psd_abs_entry_le x hx i j).trans (by norm_num [hd i, hd j]))

/-- The paper's SDP maximum agrees with the least upper bound in the Lean model. -/
theorem real_sdp_attained (q : Mat n n) : ∃ x : Mat n n, Elliptope x ∧ frobSq q x = valSDP q := by
  have hne : {x : Mat n n | Elliptope x}.Nonempty := ⟨1, ⟨Matrix.PosSemidef.one, by simp⟩⟩
  have hc : Continuous (frobSq q) := by unfold frobSq; fun_prop
  obtain ⟨x, hx, hm⟩ := (isCompact_elliptope n).exists_isMaxOn hne hc.continuousOn
  let S := {v : ℝ | ∃ x, Elliptope x ∧ v = frobSq q x}
  have hmem : frobSq q x ∈ S := ⟨x, hx, rfl⟩
  have hu : frobSq q x ∈ upperBounds S := by rintro _ ⟨z, hz, rfl⟩; exact hm hz
  exact ⟨x, hx, (le_csSup ⟨_, hu⟩ hmem).antisymm (csSup_le ⟨_, hmem⟩ hu)⟩

#print axioms normalizedValue_attained
#print axioms real_sdp_attained

end Paper11
