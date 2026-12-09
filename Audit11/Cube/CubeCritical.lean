import Audit11.Cube.Walsh

/-!
Module `Audit11.Cube.CubeCritical`: Critical points on the cube.

See `Audit11/Cube/README.md` for the group layout.
-/

open Finset Filter
open scoped Topology
namespace Paper11
noncomputable section
variable {k : ℕ}

theorem four_character (A T : Finset (Fin k)) :
    four (chi T) A = if A=T then 1 else 0 := by
  classical
  have key : symmDiff A T = ∅ ↔ A=T := by
    constructor
    · intro h
      ext j
      have off : j ∉ symmDiff A T := by rw [h]; simp
      by_cases a : j ∈ A <;> by_cases b : j ∈ T <;> simp_all [Finset.mem_symmDiff]
    · rintro rfl
      ext j
      simp [Finset.mem_symmDiff]
  calc
    four (chi T) A = four (fun _ => 1) (symmDiff A T) := by simp [four,chi_diff]
    _ = _ := by simp [four_one,key]

theorem four_add (f g : Cube k → ℝ) (A : Finset (Fin k)) :
    four (fun s => f s + g s) A = four f A + four g A := by
  simp [four,mul_add,Finset.sum_add_distrib,add_div]

theorem four_scale (r : ℝ) (f : Cube k → ℝ) (A : Finset (Fin k)) :
    four (fun s => r*f s) A = r*four f A := by
  simp [four,← mul_div_assoc,Finset.mul_sum,mul_left_comm]

theorem sgn_square (s : Bool) : sgn s ^ 2 = 1 := by cases s <;> norm_num [sgn]

theorem weighted_energy (p : Fin k → ℝ) (hp : ∀ j, 0≤p j) (s : Cube k) :
    energy (weighted p s) = ∑ j, p j := by
  simp [energy,weighted,mul_pow,sgn_square,Real.sq_sqrt (hp _)]

def axis (j₀ : Fin k) : Fin k → ℝ := fun j => if j=j₀ then 1 else 0

def projected (p : Fin k → ℝ) (j₀ : Fin k) (s : Cube k) (j : Fin k) :=
  (axis j₀ j - weighted p s j₀ * weighted p s j) / Real.sqrt (1-p j₀)

def bent (p : Fin k → ℝ) (j₀ : Fin k) (t : ℝ) (s : Cube k) (j : Fin k) :=
  Real.cos t * weighted p s j + Real.sin t * projected p j₀ s j

theorem projected_at (p : Fin k → ℝ) (j₀ : Fin k) (hp : 0≤p j₀) (h : p j₀<1)
    (s : Cube k) : projected p j₀ s j₀ = Real.sqrt (1-p j₀) := by
  have hh : 0 < Real.sqrt (1-p j₀) := Real.sqrt_pos.2 (by linarith)
  apply (div_eq_iff hh.ne').mpr
  change (axis j₀ j₀ - weighted p s j₀ * weighted p s j₀) =
    Real.sqrt (1-p j₀)*Real.sqrt (1-p j₀)
  rw [← pow_two, ← pow_two,Real.sq_sqrt (by linarith : 0≤1-p j₀)]
  simp [axis,weighted,mul_pow,sgn_square,Real.sq_sqrt hp]

theorem sphere_bent (p : Fin k → ℝ) (j₀ : Fin k) (hp : ∀ j, 0≤p j)
    (sum : ∑ j, p j = 1) (h : p j₀ < 1) (t : ℝ) : sphere (bent p j₀ t) := by
  intro s
  let z := weighted p s
  let w := projected p j₀ s
  let r := Real.sqrt (1-p j₀)
  have hr : 0<r := Real.sqrt_pos.2 (by linarith)
  have r2 : r^2 = 1-p j₀ := Real.sq_sqrt (by linarith)
  have z0 : z j₀^2 = p j₀ := by simp [z,weighted,mul_pow,sgn_square,Real.sq_sqrt (hp _)]
  have zz : ∑ j, z j ^ 2 = 1 := (weighted_energy p hp s).trans sum
  have eax : ∑ j, (axis j₀ j)^2 = 1 := by simp [axis,ite_pow]
  have ez : ∑ j, axis j₀ j * z j = z j₀ := by simp [axis,ite_mul]
  have ortho : ∑ j, z j*w j = 0 := by
    change ∑ j, z j*((axis j₀ j-z j₀*z j)/r) = 0
    simp only [← mul_div_assoc,← Finset.sum_div]
    have ex (j : Fin k) : z j*(axis j₀ j-z j₀*z j) = axis j₀ j*z j-z j₀*(z j)^2 := by ring
    simp only [ex,Finset.sum_sub_distrib,← Finset.mul_sum,ez,zz,mul_one,sub_self,zero_div]
  have ww : ∑ j, w j^2 = 1 := by
    change (∑ j, ((axis j₀ j-z j₀*z j)/r)^2) = 1
    simp only [div_pow,← Finset.sum_div]
    apply (div_eq_iff (pow_ne_zero 2 hr.ne')).2
    have ex (j : Fin k) : (axis j₀ j-z j₀*z j)^2 =
        (axis j₀ j)^2 - (2*z j₀)*(axis j₀ j*z j) + (z j₀)^2*(z j)^2 := by ring
    simp only [ex,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,eax,ez,zz,r2]
    nlinarith
  change ∑ j, (Real.cos t*z j+Real.sin t*w j)^2 = 1
  have ex (j : Fin k) : (Real.cos t*z j+Real.sin t*w j)^2 =
      (Real.cos t)^2*(z j)^2 + (2*Real.cos t*Real.sin t)*(z j*w j) +
      (Real.sin t)^2*(w j)^2 := by ring
  simp only [ex,Finset.sum_add_distrib,← Finset.mul_sum,zz,ortho,ww,mul_one,mul_zero,add_zero]
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem projected_other (p : Fin k → ℝ) {j₀ j : Fin k} (hne : j ≠ j₀) (s : Cube k) :
    projected p j₀ s j =
      (-(Real.sqrt (p j₀)*Real.sqrt (p j)/Real.sqrt (1-p j₀)))*chi {j₀,j} s := by
  classical
  simp [projected,axis,hne,weighted,chi,Finset.prod_insert,Ne.symm hne,div_eq_mul_inv]
  ring

theorem bent_coeff (p : Fin k → ℝ) (j₀ : Fin k) (hp : 0≤p j₀) (h : p j₀<1)
    (t : ℝ) (A : Finset (Fin k)) (j : Fin k) :
    coeff (bent p j₀ t) A j =
      Real.cos t * Real.sqrt (p j) * (if A={j} then 1 else 0) +
      if j=j₀ then Real.sin t * Real.sqrt (1-p j₀) * (if A=∅ then 1 else 0)
      else -(Real.sin t*(Real.sqrt (p j₀)*Real.sqrt (p j)/Real.sqrt (1-p j₀))) *
        (if A={j₀,j} then 1 else 0) := by
  classical
  change four (fun s => Real.cos t * weighted p s j + Real.sin t * projected p j₀ s j) A = _
  rw [four_add,four_scale,four_scale]
  have weighted_eq : (fun s => weighted p s j) = fun s => Real.sqrt (p j)*chi {j} s := by
    funext s
    simp [weighted,chi,mul_comm]
  rw [weighted_eq,four_scale,four_character]
  by_cases hj : j=j₀
  · subst j
    have eq : (fun s => projected p j₀ s j₀) =
        fun s => Real.sqrt (1-p j₀)*chi ∅ s := by
      funext s
      simp [projected_at p j₀ hp h,chi]
    rw [eq,four_scale,four_character]
    simp [← mul_assoc]
  · rw [if_neg hj,show (fun s => projected p j₀ s j) = _ from funext (projected_other p hj)]
    rw [four_scale,four_character]
    ring

theorem bent_value (p : Fin k → ℝ) (j₀ : Fin k) (hp : ∀ j, 0≤p j)
    (sum : ∑ j, p j=1) (h : p j₀<1) (a t : ℝ) :
    cubeValue a (bent p j₀ t) - 1 = (a*(1-p j₀)-1)*(Real.sin t)^2 := by
  classical
  unfold cubeValue
  have mean : energy (coeff (bent p j₀ t) ∅) = (1-p j₀)*(Real.sin t)^2 := by
    have e (j : Fin k) : coeff (bent p j₀ t) ∅ j =
        if j=j₀ then Real.sin t*Real.sqrt (1-p j₀) else 0 := by
      have ne : (∅ : Finset (Fin k)) ≠ {j₀,j} := by
        intro h
        have mem : j₀ ∈ ({j₀,j} : Finset (Fin k)) := by simp
        rw [← h] at mem
        simpa using mem
      simp [bent_coeff p j₀ (hp _) h,ne]
    simp [energy,e,ite_pow,mul_pow,Real.sq_sqrt (by linarith : 0≤1-p j₀)]
    ring
  have linear (i : Fin k) : energy (coeff (bent p j₀ t) {i}) = (Real.cos t)^2*p i := by
    have e (j : Fin k) : coeff (bent p j₀ t) {i} j =
        if i=j then Real.cos t*Real.sqrt (p j) else 0 := by
      have ne (hj : j≠j₀) : ({i} : Finset (Fin k)) ≠ {j₀,j} := by
        intro con
        have card := congrArg Finset.card con
        simp [Ne.symm hj] at card
      rw [bent_coeff p j₀ (hp _) h]
      by_cases hj : j=j₀ <;> by_cases hi : i=j <;> simp_all
    simp [energy,e,ite_pow,mul_pow,Real.sq_sqrt (hp _)]
  simp only [mean,linear,← Finset.mul_sum,sum,mul_one]
  nlinarith [Real.sin_sq_add_cos_sq t]

#print axioms sphere_bent
#print axioms bent_value
def criticalWeights (j₀ : Fin k) (v : ℝ) (j : Fin k) :=
  if j=j₀ then (1-v)/(k:ℝ) else (1+v/((k:ℝ)-1))/(k:ℝ)

def balanced (k : ℕ) := weighted (k:=k) (fun _ => 1/(k:ℝ))
def criticalPath (j₀ : Fin k) (v : ℝ) := bent (criticalWeights j₀ v) j₀ v

theorem critical_weights_ok (hk : 2≤k) (j₀ : Fin k) {v : ℝ} (hv : |v|<1) :
    (∀ j, 0≤criticalWeights j₀ v j) ∧
    (∑ j, criticalWeights j₀ v j)=1 ∧ criticalWeights j₀ v j₀ < 1 := by
  have kr : (2:ℝ)≤k := by exact_mod_cast hk
  have kn : (k:ℝ) ≠ 0 := by linarith
  have km : 0<(k:ℝ)-1 := by linarith
  have hm := abs_lt.mp hv
  constructor
  · intro j
    unfold criticalWeights
    split
    · exact div_nonneg (by linarith) (by linarith)
    · apply div_nonneg _ (by linarith)
      have hh : -1 ≤ v/((k:ℝ)-1) := (le_div_iff₀ km).2 (by linarith)
      linarith
  constructor
  · classical
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
    have erase : ∀ j ∈ (univ.erase j₀ : Finset (Fin k)), criticalWeights j₀ v j =
        (1+v/((k:ℝ)-1))/(k:ℝ) := fun j hj => if_neg (Finset.ne_of_mem_erase hj)
    rw [Finset.sum_congr rfl erase]
    simp only [criticalWeights,ite_true,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin]
    rw [Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
    field_simp [kn,km.ne']; ring
  · simp only [criticalWeights,ite_true]
    exact (div_lt_iff₀ (by linarith : 0<(k:ℝ))).2 (by linarith)

theorem critical_path_exact (hk : 2≤k) (j₀ : Fin k) {v : ℝ} (hv : |v|<1) :
    sphere (criticalPath j₀ v) ∧
    cubeValue ((k:ℝ)/((k:ℝ)-1)) (criticalPath j₀ v)-1 =
      (v/((k:ℝ)-1))*(Real.sin v)^2 := by
  obtain ⟨hp,sum,h⟩ := critical_weights_ok hk j₀ hv
  constructor
  · exact sphere_bent _ j₀ hp sum h _
  · simp only [criticalPath,bent_value _ j₀ hp sum h,criticalWeights,ite_true]
    have kr : (2:ℝ)≤k := by exact_mod_cast hk
    field_simp [show (k:ℝ) ≠ 0 by linarith,show (k:ℝ)-1 ≠ 0 by linarith]; ring

theorem criticalPath_zero (j₀ : Fin k) : criticalPath j₀ 0 = balanced k := by
  funext s j
  simp [criticalPath,bent,balanced,weighted,criticalWeights,apply_ite]

theorem continuousAt_criticalPath (hk : 2≤k) (j₀ j : Fin k) (s : Cube k) :
    ContinuousAt (fun v : ℝ => criticalPath j₀ v s j) 0 := by
  have kr : (2:ℝ)≤k := by exact_mod_cast hk
  have weights (i : Fin k) : Continuous (fun v : ℝ => criticalWeights j₀ v i) := by
    by_cases e : i=j₀ <;> simp only [criticalWeights,e,ite_true,ite_false] <;> fun_prop
  have denom : Real.sqrt (1-criticalWeights j₀ 0 j₀) ≠ 0 := by
    obtain ⟨_,_,h⟩ := critical_weights_ok hk j₀ (show |(0:ℝ)|<1 by norm_num)
    exact (Real.sqrt_pos.2 (by linarith)).ne'
  have num (i : Fin k) :
      Continuous (fun v : ℝ => weighted (criticalWeights j₀ v) s i) := by
    unfold weighted
    fun_prop
  have divc : ContinuousAt (fun v : ℝ => projected (criticalWeights j₀ v) j₀ s j) 0 := by
    unfold projected
    exact (continuousAt_const.sub ((num j₀).continuousAt.mul (num j).continuousAt)).div
      ((Real.continuous_sqrt.comp (continuous_const.sub (weights j₀))).continuousAt) denom
  exact (Real.continuous_cos.continuousAt.mul (num j).continuousAt).add
    (Real.continuous_sin.continuousAt.mul divc)

theorem endpoint_saddle (hk : 2≤k) (j₀ : Fin k) (ε : ℝ) (hε : 0<ε) :
    ∃ plus minus : Cube k → Fin k → ℝ,
      sphere plus ∧ sphere minus ∧ nearCube ε plus (balanced k) ∧ nearCube ε minus (balanced k) ∧
      1 < cubeValue ((k:ℝ)/((k:ℝ)-1)) plus ∧
      cubeValue ((k:ℝ)/((k:ℝ)-1)) minus < 1 := by
  have near : ∀ᶠ v : ℝ in 𝓝 0, nearCube ε (criticalPath j₀ v) (balanced k) := by
    apply Filter.eventually_all.mpr
    intro s
    let f := fun v : ℝ => Real.sqrt (energy (fun j => criticalPath j₀ v s j - balanced k s j))
    have fc : ContinuousAt f 0 := by
      have part (j : Fin k) :
          ContinuousAt (fun v : ℝ => (criticalPath j₀ v s j - balanced k s j)^2) 0 :=
        ((continuousAt_criticalPath hk j₀ j s).sub continuousAt_const).pow 2
      have es : ContinuousAt (fun v : ℝ => energy (fun j => criticalPath j₀ v s j - balanced k s j)) 0 := by
        exact tendsto_finsetSum univ (fun j _ => part j)
      exact Real.continuous_sqrt.continuousAt.comp es
    have f0 : f 0 = 0 := by simp [f,criticalPath_zero,energy]
    exact (fc.eventually_lt continuousAt_const (by simpa [f0] using hε)).mono fun _ h => h.le
  obtain ⟨r,hr,ball⟩ := Metric.eventually_nhds_iff.mp near
  let w := min r 1 / 2
  have hw : 0<w := by dsimp [w]; positivity
  have wr : w<r := by dsimp [w]; linarith [min_le_left r (1:ℝ)]
  have w1 : w<1 := by dsimp [w]; linarith [min_le_right r (1:ℝ)]
  have pw := critical_path_exact hk j₀ (by simpa [abs_of_pos hw] using w1 : |w|<1)
  have mw := critical_path_exact hk j₀ (by simpa [abs_neg,abs_of_pos hw] using w1 : |-w|<1)
  have km : 0<(k:ℝ)-1 := by
    have kr : (2:ℝ)≤k := by exact_mod_cast hk
    linarith
  have ws := Real.sin_pos_of_pos_of_lt_pi hw (by linarith [Real.pi_gt_three])
  refine ⟨criticalPath j₀ w,criticalPath j₀ (-w),pw.1,mw.1,?_,?_,?_,?_⟩
  · exact ball (by simpa [Real.dist_eq,abs_of_pos hw] using wr : dist w 0<r)
  · exact ball (by simpa [Real.dist_eq,abs_neg,abs_of_pos hw] using wr : dist (-w) 0<r)
  · have pos := mul_pos (div_pos hw km) (sq_pos_of_ne_zero ws.ne')
    linarith [pw.2]
  · have sineNeg : Real.sin (-w) ≠ 0 := by rw [Real.sin_neg]; exact neg_ne_zero.mpr ws.ne'
    have neg := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_lt_zero.mpr hw) km)
      (sq_pos_of_ne_zero sineNeg)
    linarith [mw.2]

#print axioms critical_path_exact
#print axioms endpoint_saddle
def acuteWeights (j₀ : Fin k) (j : Fin k) :=
  if j=j₀ then 0 else 1/((k:ℝ)-1)

theorem acute_counterexample (hk : 2≤k) (j₀ : Fin k) (a : ℝ) (ha : 1<a) :
    ∃ x : Cube k → Fin k → ℝ,
      sphere x ∧ (∀ s, 0 < ∑ j, balanced k s j*x s j) ∧ 1<cubeValue a x := by
  let p := acuteWeights j₀
  have kr : (2:ℝ)≤k := by exact_mod_cast hk
  have km : 0<(k:ℝ)-1 := by linarith
  have p0 : p j₀=0 := by simp [p,acuteWeights]
  have hp (j : Fin k) : 0≤p j := by unfold p acuteWeights; split <;> positivity
  have sum : ∑ j, p j=1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀),p0,add_zero]
    have erase : ∀ j ∈ (univ.erase j₀ : Finset (Fin k)), p j = 1/((k:ℝ)-1) :=
      fun j hj => if_neg (Finset.ne_of_mem_erase hj)
    rw [Finset.sum_congr rfl erase]
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin]
    rw [Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
    field_simp
  have p1 : p j₀<1 := by simp [p0]
  have bent0 : bent p j₀ 0 = weighted p := by funext s j; simp [bent]
  have good : ∀ᶠ t : ℝ in 𝓝 0, ∀ s, 0 < ∑ j, balanced k s j*bent p j₀ t s j := by
    apply Filter.eventually_all.mpr
    intro s
    let f := fun t : ℝ => ∑ j, balanced k s j*bent p j₀ t s j
    have term (j : Fin k) : Continuous (fun t : ℝ => balanced k s j*bent p j₀ t s j) := by
      unfold bent
      fun_prop
    have fc : Continuous f := continuous_finsetSum _ fun j _ => term j
    have e (j : Fin k) : balanced k s j*weighted p s j =
        Real.sqrt (1/(k:ℝ))*Real.sqrt (p j) := by
      have hs := sgn_square (s j)
      simp only [balanced,weighted]
      calc _ = (sgn (s j))^2*Real.sqrt (1/(k:ℝ))*Real.sqrt (p j) := by ring
        _ = _ := by rw [hs,one_mul]
    obtain ⟨j,hj⟩ : ∃ j, 0<p j := by
      by_contra! hz
      have zeroes : ∀ j, p j=0 := fun j => le_antisymm (hz j) (hp j)
      simp [zeroes] at sum
    have fpos : 0 < f 0 := by
      simp only [f,bent0,e]
      exact Finset.sum_pos' (fun i _ => by positivity)
        ⟨j,Finset.mem_univ j,mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 hj)⟩
    exact continuousAt_const.eventually_lt fc.continuousAt fpos
  obtain ⟨r,hr,hgood⟩ := Metric.eventually_nhds_iff.mp good
  let t := min r 1 / 2
  have ht : 0<t := by dsimp [t]; positivity
  have htr : t<r := by dsimp [t]; linarith [min_le_left r (1:ℝ)]
  have ht1 : t<1 := by dsimp [t]; linarith [min_le_right r (1:ℝ)]
  refine ⟨bent p j₀ t,sphere_bent p j₀ hp sum p1 t,hgood (y:=t) ?_,?_⟩
  · simpa [Real.dist_eq,abs_of_pos ht] using htr
  · have eq := bent_value p j₀ hp sum p1 a t
    have hs := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_gt_three])
    rw [p0,sub_zero,mul_one] at eq
    linarith [mul_pos (sub_pos.mpr ha) (sq_pos_of_ne_zero hs.ne')]

#print axioms acute_counterexample

end
end Paper11
