import Audit11.Cube.CubeSectors

/-!
Module `Audit11.Cube.CubeInvariance`: Invariance properties on the cube.

See `Audit11/Cube/README.md` for the group layout.
-/

open Finset Filter
open scoped Topology
noncomputable section

namespace Paper11

variable {k : ℕ}

theorem rank_loss_ascent (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (j : Fin k) (hz : p j = 0)
    (a : ℝ) (ha : 1 < a) (ε : ℝ) (hε : 0 < ε) :
    ∃ x, sphere x ∧ nearCube ε x (weighted p) ∧ 1 < cubeValue a x := by
  have near : ∀ᶠ t : ℝ in 𝓝 0, nearCube ε (bent p j t) (weighted p) := by
    apply Filter.eventually_all.mpr
    intro s
    let f := fun t : ℝ => Real.sqrt (energy (fun l => bent p j t s l - weighted p s l))
    have hzero : f 0 = 0 := by simp [f, energy, bent]
    have hnum (l : Fin k) :
        ContinuousAt (fun t : ℝ => (bent p j t s l - weighted p s l)^2) 0 := by
      unfold bent
      fun_prop
    have hc : ContinuousAt f 0 := Real.continuous_sqrt.continuousAt.comp
      (tendsto_finsetSum univ fun l _ => hnum l)
    exact (hc.eventually_lt continuousAt_const (by simpa [hzero] using hε)).mono fun _ h => h.le
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp near
  let t := min δ 1 / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htd : t < δ := by dsimp [t]; linarith [min_le_left δ (1 : ℝ)]
  have htπ : t < Real.pi := by dsimp [t]; linarith [min_le_right δ (1 : ℝ), Real.pi_gt_three]
  have hlt : p j < 1 := by rw [hz]; norm_num
  refine ⟨bent p j t, sphere_bent p j hp hsum hlt t,
    hnear (by simpa [Real.dist_eq, abs_of_pos ht] using htd : dist t 0 < δ), ?_⟩
  have hval := bent_value p j hp hsum hlt a t
  rw [hz, sub_zero, mul_one] at hval
  linarith [mul_pos (sub_pos.mpr ha) (sq_pos_of_ne_zero (Real.sin_pos_of_pos_of_lt_pi ht htπ).ne')]

private theorem sgn_complement (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> norm_num [sgn]

theorem degree_one_global (x : Cube k → Fin k → ℝ) (hx : sphere x)
    (u : Fin k → Fin k → ℝ) (hu : ∀ s j, x s j = ∑ i, sgn (s i)*u i j)
    (a : ℝ) (ha : a ≤ 1) :
    ∀ z : Cube k → Fin k → ℝ, sphere z → cubeValue a z ≤ cubeValue a x := by
  have ho : oddRows x := by
    intro s j
    rw [hu (antipode s) j, hu s j, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change sgn (!(s i)) * u i j = -(sgn (s i) * u i j)
    rw [sgn_complement, neg_mul]
  have hh := higher_zero_of_affine x (fun _ => 0) u (by simpa using hu)
  rw [odd_value x hx ho, hh, sub_zero]
  intro z hz
  simpa only [max_eq_left ha] using value_upper z hz a

def cubeAction (a : ℝ) (x : Cube k → Fin k → ℝ) (s : Cube k) (j : Fin k) : ℝ :=
  ∑ t, cubeCost a s t * x t j

def cubeGradient (a : ℝ) (x : Cube k → Fin k → ℝ) (s : Cube k) (j : Fin k) : ℝ :=
  2 * (cubeAction a x s j - (∑ i, x s i * cubeAction a x s i) * x s j)

theorem cube_gradient_odd (a : ℝ) (x : Cube k → Fin k → ℝ) (hx : oddRows x) :
    oddRows (cubeGradient a x) := by
  have hx' (s : Cube k) (j : Fin k) : x (antipode s) j = -x s j := hx s j
  have hcost (s t : Cube k) : cubeCost a (antipode s) (antipode t) = cubeCost a s t := by
    unfold cubeCost
    simp only [show ∀ (r : Cube k) i, sgn (antipode r i) = -sgn (r i)
      from fun r i => sgn_complement (r i), neg_mul_neg]
  have hact (s : Cube k) (j : Fin k) : cubeAction a x (antipode s) j = -cubeAction a x s j := by
    unfold cubeAction
    rw [← Equiv.sum_comp antipode (fun t => cubeCost a (antipode s) t * x t j)]
    simp only [hcost, hx', mul_neg, Finset.sum_neg_distrib]
  intro s j
  simp only [cubeGradient, hact, hx', neg_mul, mul_neg, neg_neg]
  ring

def normalizedOddStep (x v : Cube k → Fin k → ℝ) (a : ℝ) (s : Cube k) (j : Fin k) :=
  (x s j + a * v s j) / Real.sqrt (energy (fun i => x s i + a * v s i))

theorem normalized_step_odd (x v : Cube k → Fin k → ℝ) (hx : oddRows x) (hv : oddRows v)
    (a : ℝ) : oddRows (normalizedOddStep x v a) := by
  intro s j
  have hnum (i : Fin k) : x (antipode s) i + a * v (antipode s) i = -(x s i + a * v s i) := by
    rw [hx, hv]
    ring
  simp only [normalizedOddStep, energy, hnum, neg_sq, neg_div]

theorem normalized_step_unit (x v : Cube k → Fin k → ℝ) (hx : sphere x)
    (ht : ∀ s, (∑ i, x s i * v s i) = 0) (a : ℝ) :
    sphere (normalizedOddStep x v a) := by
  intro s
  let N := energy (fun i => x s i + a * v s i)
  have hN : N = 1 + a^2 * energy (v s) := by
    have ht' (i : Fin k) : (x s i + a * v s i)^2 =
        (x s i)^2 + (2*a)*(x s i * v s i) + a^2*(v s i)^2 := by ring
    have hxs : (∑ i, (x s i)^2) = 1 := hx s
    simp only [N, energy, ht', Finset.sum_add_distrib, ← Finset.mul_sum, hxs, ht s, mul_zero, add_zero]
  have hp : 0 < N := by
    rw [hN]
    positivity [energy_nonneg (v s)]
  change (∑ i, ((x s i + a * v s i) / Real.sqrt N)^2) = 1
  rw [show (∑ i, ((x s i + a * v s i) / Real.sqrt N)^2) = N / (Real.sqrt N)^2 from by
    simp [N, energy, div_pow, Finset.sum_div]]
  rw [Real.sq_sqrt hp.le, div_self hp.ne']

end Paper11
