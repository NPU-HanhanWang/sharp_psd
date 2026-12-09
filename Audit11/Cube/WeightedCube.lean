import Audit11.Cube.CubeGeometry

/-!
Module `Audit11.Cube.WeightedCube`: Weighted cube example.

See `Audit11/Cube/README.md` for the group layout.
-/

open Finset Filter
open scoped Topology
namespace Paper11
noncomputable section
variable {k : ℕ}

def mixWeights (p : Fin k → ℝ) (j₀ : Fin k) (v : ℝ) (j : Fin k) :=
  (1-v)*p j + v*acuteWeights j₀ j

theorem mix_weights_ok (hk : 2≤k) {p : Fin k → ℝ} (hp : ∀ j, 0<p j)
    (sum : ∑ j, p j=1) (j₀ : Fin k) {v : ℝ} (hv : 0<v) (hv1 : v<1) :
    (∀ j, 0 ≤ mixWeights p j₀ v j) ∧ (∑ j, mixWeights p j₀ v j)=1 ∧
      mixWeights p j₀ v j₀ < p j₀ := by
  have kr : (2:ℝ)≤k := by exact_mod_cast hk
  have ha (j : Fin k) : 0≤acuteWeights j₀ j := by
    unfold acuteWeights
    split
    · rfl
    · exact div_nonneg zero_le_one (by linarith)
  have acuteSum : ∑ j, acuteWeights j₀ j = 1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
    have erase : ∀ j ∈ (univ.erase j₀ : Finset (Fin k)), acuteWeights j₀ j =
        1/((k:ℝ)-1) := fun j hj => if_neg (Finset.ne_of_mem_erase hj)
    rw [Finset.sum_congr rfl erase]
    simp only [acuteWeights,ite_true,add_zero,Finset.sum_const,nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    rw [Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
    rw [mul_one_div_cancel (show (k:ℝ)-1 ≠ 0 by linarith)]
  refine ⟨fun j => ?_,?_,?_⟩
  · exact add_nonneg (mul_nonneg (by linarith) (hp j).le) (mul_nonneg hv.le (ha j))
  · simp [mixWeights,Finset.sum_add_distrib,← Finset.mul_sum,sum,acuteSum]
  · simp [mixWeights,acuteWeights]
    nlinarith [mul_pos hv (hp j₀)]

theorem near_weight_path {p : Fin k → ℝ} (j₀ : Fin k) (hp : p j₀ < 1) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ v : ℝ in 𝓝 0, nearCube ε (bent (mixWeights p j₀ v) j₀ v) (weighted p) := by
  apply Filter.eventually_all.mpr
  intro s
  let w := fun v : ℝ => bent (mixWeights p j₀ v) j₀ v s
  have atzero (j : Fin k) : w 0 j = weighted p s j := by simp [w,bent,mixWeights,weighted]
  have cont (j : Fin k) : ContinuousAt (fun v => w v j) 0 := by
    have weight (l : Fin k) : Continuous (fun v : ℝ => mixWeights p j₀ v l) := by
      unfold mixWeights
      fun_prop
    have den : Continuous (fun v : ℝ => Real.sqrt (1-mixWeights p j₀ v j₀)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (weight _))
    have dn : Real.sqrt (1-mixWeights p j₀ 0 j₀) ≠ 0 := by
      simpa [mixWeights] using (Real.sqrt_pos.2 (show 0<1-p j₀ by linarith)).ne'
    have zw (l : Fin k) : Continuous (fun v : ℝ => weighted (mixWeights p j₀ v) s l) := by
      unfold weighted
      fun_prop
    have proj : ContinuousAt (fun v : ℝ => projected (mixWeights p j₀ v) j₀ s j) 0 :=
      (continuousAt_const.sub ((zw _).continuousAt.mul (zw _).continuousAt)).div den.continuousAt dn
    exact (Real.continuous_cos.continuousAt.mul (zw j).continuousAt).add
      (Real.continuous_sin.continuousAt.mul proj)
  let f := fun v : ℝ => Real.sqrt (energy (fun j => w v j-weighted p s j))
  have exact_zero : f 0=0 := by simp [f,atzero,energy]
  have ec : ContinuousAt (fun v => energy (fun j => w v j-weighted p s j)) 0 :=
    tendsto_finsetSum univ fun j _ => ((cont j).sub continuousAt_const).pow 2
  have fc : ContinuousAt f 0 := Real.continuous_sqrt.continuousAt.comp ec
  exact (fc.eventually_lt continuousAt_const (by simpa [exact_zero] using hε)).mono fun _ h => h.le

theorem weighted_threshold_necessary (hk : 2≤k) (p : Fin k → ℝ) (hp : ∀ j, 0<p j)
    (sum : ∑ j, p j=1) (a : ℝ) (ha : 0<a) (j₀ : Fin k) (hcrit : 1≤a*(1-p j₀))
    (ε : ℝ) (hε : 0<ε) :
    ∃ x : Cube k → Fin k → ℝ, sphere x ∧ nearCube ε x (weighted p) ∧ 1<cubeValue a x := by
  have h1 : p j₀ < 1 := by
    by_contra! hp1
    have h := mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hp1)
    linarith
  obtain ⟨r,hr,ball⟩ := Metric.eventually_nhds_iff.mp (near_weight_path j₀ h1 ε hε)
  let v := min r 1 / 2
  have hv : 0<v := by dsimp [v]; positivity
  have hvr : v<r := by dsimp [v]; linarith [min_le_left r (1:ℝ)]
  have hv1 : v<1 := by dsimp [v]; linarith [min_le_right r (1:ℝ)]
  obtain ⟨pnonneg,psum,plt⟩ := mix_weights_ok hk hp sum j₀ hv hv1
  have p1 := plt.trans h1
  refine ⟨bent (mixWeights p j₀ v) j₀ v,sphere_bent _ j₀ pnonneg psum p1 v,
    ball (by simpa [Real.dist_eq,abs_of_pos hv] using hvr : dist v 0<r),?_⟩
  have hcoef : 0<a*(1-mixWeights p j₀ v j₀)-1 := by
    have tmp := mul_lt_mul_of_pos_left (sub_lt_sub_left plt 1) ha
    linarith
  have hs := Real.sin_pos_of_pos_of_lt_pi hv (by linarith [Real.pi_gt_three])
  have eq := bent_value _ j₀ pnonneg psum p1 a v
  linarith [mul_pos hcoef (sq_pos_of_ne_zero hs.ne')]

#print axioms weighted_threshold_necessary
end
end Paper11
