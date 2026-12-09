import Audit11.Foundation.Statements
import SDPFormal.Frames.FourThreeSDP

/-!
Module `Audit11.Rounding.Triangle`: Triangle example.

See `Audit11/Rounding/README.md` for the group layout.
-/

namespace Paper11.Triangle
open Finset SDPFormal
noncomputable section
abbrev M := Matrix (Fin 3) (Fin 3) ℝ
abbrev V := Fin 3 → ℝ

def Y : Mat 3 2 := !![1,0; -1/2,Real.sqrt 3/2; -1/2,-Real.sqrt 3/2]
def C : M := !![1,-1/2,-1/2; -1/2,1,-1/2; -1/2,-1/2,1]
def Qstar : M := (2/9:ℝ) • C
def IsSign (x : V) := ∀ i, x i = 1 ∨ x i = -1
def signVal (q : M) (x : V) : ℝ := ∑ i, ∑ j, x i*q i j*x j

theorem Y_ok : UnitRows Y ∧ gram Y=C := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  constructor
  · intro i
    fin_cases i <;> norm_num [Y,Fin.sum_univ_succ] <;> nlinarith
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Y,C,gram,Fin.sum_univ_succ] <;> nlinarith

theorem Qstar_ok : Qstar.PosSemidef ∧ frobSq Qstar C=1 := by
  constructor
  · have h : C.PosSemidef := by simpa [Y_ok.2] using gram_posSemidef Y Y_ok.1
    exact h.smul (by norm_num)
  · norm_num [Qstar,C,frobSq,Fin.sum_univ_succ]

theorem Qstar_upper (x : V) (hx : IsSign x) : signVal Qstar x ≤ 8/9 := by
  rcases hx 0 with a|a <;> rcases hx 1 with b|b <;> rcases hx 2 with c|c <;>
    norm_num [Qstar,C,signVal,Fin.sum_univ_succ,a,b,c]

theorem mixed_lower (q : M) (hq : q.PosSemidef) (hn : frobSq q C=1) :
    8/9 ≤ (signVal q ![-1,1,1]+signVal q ![1,-1,1]+signVal q ![1,1,-1])/3 := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hq).2 (fun _ => 1)
  norm_num [dotProduct,Matrix.mulVec,signVal,C,frobSq,Fin.sum_univ_succ] at h hn ⊢
  linarith

theorem sign_cut_ge (q : M) (hq : q.PosSemidef) (hn : frobSq q C=1) :
    ∃ x : V, IsSign x ∧ 8/9 ≤ signVal q x := by
  by_contra! h
  have one := h ![-1,1,1] (by intro i; fin_cases i <;> norm_num)
  have two := h ![1,-1,1] (by intro i; fin_cases i <;> norm_num)
  have three := h ![1,1,-1] (by intro i; fin_cases i <;> norm_num)
  linarith [mixed_lower q hq hn]

theorem cut_set_bdd (q : M) : BddAbove {r | ∃ x : V, IsSign x ∧ r=signVal q x} := by
  refine ⟨∑ i, ∑ j, |q i j|,?_⟩
  rintro r ⟨x,hx,rfl⟩
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact (le_abs_self _).trans_eq (by
    rcases hx i with hi|hi <;> rcases hx j with hj|hj <;> simp [hi,hj])

theorem exact_value : normalizedValue Y=8/9 := by
  have bounds : ∀ q : M, q.PosSemidef → frobSq q (gram Y)=1 → 8/9≤valCut q := by
    intro q hq hn
    rw [Y_ok.2] at hn
    obtain ⟨x,hx,hl⟩ := sign_cut_ge q hq hn
    exact hl.trans (le_csSup (cut_set_bdd q) ⟨x,hx,rfl⟩)
  have qok : frobSq Qstar (gram Y)=1 := Y_ok.2.symm ▸ Qstar_ok.2
  have ne : Set.Nonempty {r | ∃ q : M, q.PosSemidef ∧ frobSq q (gram Y)=1 ∧ r=valCut q} :=
    ⟨_,Qstar,Qstar_ok.1,qok,rfl⟩
  apply le_antisymm
  · have direct := csInf_le (a:=valCut Qstar)
      (show BddBelow {r | ∃ q : M, q.PosSemidef ∧ frobSq q (gram Y)=1 ∧ r=valCut q} from
        ⟨8/9,by rintro _ ⟨q,hq,hn,rfl⟩; exact bounds q hq hn⟩)
      ⟨Qstar,Qstar_ok.1,qok,rfl⟩
    apply direct.trans
    apply csSup_le
    · exact ⟨_,fun _ => 1,fun _ => Or.inl rfl,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact Qstar_upper x hx
  · exact le_csInf ne (by rintro _ ⟨q,hq,hn,rfl⟩; exact bounds q hq hn)

#print axioms sign_cut_ge
#print axioms exact_value
theorem equal_sign_pair (x : V) (hx : IsSign x) : ∃ i j : Fin 3, i ≠ j ∧ x i=x j := by
  rcases hx 0 with a|a <;> rcases hx 1 with b|b <;> rcases hx 2 with c|c <;>
    first
    | exact ⟨0,1,by decide,a.trans b.symm⟩
    | exact ⟨0,2,by decide,a.trans c.symm⟩
    | exact ⟨1,2,by decide,b.trans c.symm⟩

theorem deterministic_zero (x : V) (hx : IsSign x) :
    ∃ q : M, q.PosSemidef ∧ frobSq q (gram Y)=1 ∧ signVal q x=0 := by
  obtain ⟨i,j,hij,he⟩ := equal_sign_pair x hx
  let z : V := fun l => (if l=i then 1 else 0) - (if l=j then 1 else 0)
  let q : M := fun l m => (z l*z m)/3
  have pick (f : V) : ∑ l, z l*f l = f i-f j := by
    simp [z,sub_mul,Finset.sum_sub_distrib,ite_mul]
  have hquad (u : V) : signVal q u = (u i-u j)^2/3 := by
    have pt (l m : Fin 3) : u l*q l m*u m = ((z l*u l)*(z m*u m))/3 := by
      dsimp [q]
      ring
    simp only [signVal,pt,← Finset.sum_div,← Finset.mul_sum,← Finset.sum_mul,pick,pow_two]
  refine ⟨q,?_,?_,by rw [hquad,he]; ring⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rw [Matrix.IsHermitian]
      ext l m
      change star (q m l) = q l m
      simp only [star_trivial,q]
      ring
    · intro u
      have e : dotProduct (star u) (Matrix.mulVec q u) = signVal q u := by
        simp [dotProduct,Matrix.mulVec,signVal,Finset.mul_sum,mul_assoc]
      rw [e,hquad]
      positivity
  · rw [Y_ok.2]
    have simpl : frobSq q C = ((C i i-C i j)-(C j i-C j j))/3 := by
      have term (l m : Fin 3) : q l m*C l m = (z l*(z m*C l m))/3 := by
        dsimp [q]
        ring
      simp only [frobSq,term,← Finset.sum_div,← Finset.mul_sum,pick]
    rw [simpl]
    fin_cases i <;> fin_cases j <;> (first | contradiction | norm_num [C])

#print axioms deterministic_zero
end
end Paper11.Triangle
