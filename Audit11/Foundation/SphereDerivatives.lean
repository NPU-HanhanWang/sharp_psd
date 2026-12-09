import Audit11.Foundation.Oracle

/-!
Module `Audit11.Foundation.SphereDerivatives`: Second derivatives on the sphere.

See `Audit11/Foundation/README.md` for the group layout.
-/

open Finset SDPFormal
open scoped Topology
noncomputable section

namespace Paper11

variable {n k : ℕ}

private def rowSpeed (v : Mat n k) (i : Fin n) : ℝ := Real.sqrt (∑ p, (v i p)^2)

private theorem rowSpeed_sq (v : Mat n k) (i : Fin n) :
    rowSpeed v i ^ 2 = ∑ p, (v i p)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def expVelocity (y v : Mat n k) (t : ℝ) : Mat n k :=
  fun i p => -rowSpeed v i * Real.sin (rowSpeed v i * t) * y i p +
              Real.cos (rowSpeed v i * t) * v i p

theorem expStep_zero (y v : Mat n k) : expStep y v 0 = y := by
  ext i p
  simp [expStep]

theorem expVelocity_zero (y v : Mat n k) : expVelocity y v 0 = v := by
  ext i p
  simp [expVelocity]

theorem expStep_derivative (y v : Mat n k) (t : ℝ) (i : Fin n) (p : Fin k) :
    HasDerivAt (fun s => expStep y v s i p) (expVelocity y v t i p) t := by
  set r := rowSpeed v i
  change HasDerivAt
    (fun s => Real.cos (r*s) * y i p + (if r=0 then s else Real.sin (r*s)/r) * v i p)
    (-r * Real.sin (r*t) * y i p + Real.cos (r*t) * v i p) t
  by_cases hr : r = 0
  · simpa [hr] using (hasDerivAt_id' t).mul_const (v i p)
  · have hl : HasDerivAt (fun s => r*s) r t := hasDerivAt_const_mul r
    have hc := ((Real.hasDerivAt_cos (r*t)).comp t hl).mul_const (y i p)
    have hs := (((Real.hasDerivAt_sin (r*t)).comp t hl).div_const r).mul_const (v i p)
    simp only [ite_eq_right hr]
    convert hc.add hs using 1 <;> first | rfl | field_simp [hr]

theorem expVelocity_derivative (y v : Mat n k) (t : ℝ) (i : Fin n) (p : Fin k) :
    HasDerivAt (fun s => expVelocity y v s i p)
      (-(rowSpeed v i)^2 * expStep y v t i p) t := by
  set r := rowSpeed v i
  change HasDerivAt
    (fun s => -r * Real.sin (r*s) * y i p + Real.cos (r*s) * v i p)
    (-r^2 * (Real.cos (r*t) * y i p + (if r=0 then t else Real.sin (r*t)/r) * v i p)) t
  by_cases hr : r = 0
  · simpa [hr] using hasDerivAt_const t (v i p)
  · have hl : HasDerivAt (fun s => r*s) r t := hasDerivAt_const_mul r
    have hs := (((Real.hasDerivAt_sin (r*t)).comp t hl).const_mul (-r)).mul_const (y i p)
    have hc := ((Real.hasDerivAt_cos (r*t)).comp t hl).mul_const (v i p)
    simp only [ite_eq_right hr]
    convert hs.add hc using 1 <;> first | rfl | (field_simp [hr]; ring)

theorem expStep_unitRows (y v : Mat n k) (hy : UnitRows y) (ht : IsTangent y v) (t : ℝ) :
    UnitRows (expStep y v t) := by
  intro i
  set r := rowSpeed v i
  let c := Real.cos (r*t)
  let s := if r=0 then t else Real.sin (r*t)/r
  change (∑ p, (c * y i p + s * v i p)^2) = 1
  have hterm (p : Fin k) : (c * y i p + s * v i p)^2 =
      c^2 * (y i p)^2 + (2*c*s)*(y i p*v i p) + s^2 * (v i p)^2 := by ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hy i, ht i, mul_zero,
    add_zero, mul_one, ← rowSpeed_sq v i]
  change c^2 + s^2 * r^2 = 1
  by_cases hr : r = 0
  · simp [c, hr]
  · have hs : s * r = Real.sin (r*t) := by simp [s, hr]
    rw [← mul_pow, hs]
    exact Real.cos_sq_add_sin_sq _

private def mixed (q : Mat n n) (u w : Mat n k) : ℝ :=
  ∑ i, ∑ p, u i p * QYrow q w i p

private theorem mixed_symm (q : Mat n n) (hsym : ∀ i j, q i j = q j i) (u w : Mat n k) :
    mixed q u w = mixed q w u := by
  simp only [mixed, QYrow, Finset.mul_sum]
  calc
    (∑ i, ∑ p, ∑ j, u i p * (q i j * w j p)) =
      ∑ i, ∑ j, ∑ p, u i p * (q i j * w j p) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ p, u i p * (q i j * w j p) := Finset.sum_comm
    _ = ∑ j, ∑ p, ∑ i, w j p * (q j i * u i p) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hsym i j]
      ring

private theorem mixed_self (q : Mat n n) (v : Mat n k) : mixed q v v = Fval q v :=
  trace_D_eq_F q v

private theorem mixed_derivative (q : Mat n n)
    (u w : ℝ → Mat n k) (u' w' : Mat n k) (t : ℝ)
    (hu : ∀ i p, HasDerivAt (fun s => u s i p) (u' i p) t)
    (hw : ∀ i p, HasDerivAt (fun s => w s i p) (w' i p) t) :
    HasDerivAt (fun s => mixed q (u s) (w s)) (mixed q u' (w t) + mixed q (u t) w') t := by
  have hqw (i : Fin n) (p : Fin k) :
      HasDerivAt (fun s => QYrow q (w s) i p) (QYrow q w' i p) t :=
    HasDerivAt.fun_sum (fun j _ => (hw j p).const_mul (q i j))
  simpa only [mixed, Finset.sum_add_distrib, Pi.mul_apply, mul_comm] using
    (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun p _ => (hu i p).mul (hqw i p))

/-- The first and second directional derivatives along the actual feasible row great circles. -/
theorem sphere_objective_derivatives (q : Mat n n) (hsym : ∀ i j, q i j = q j i)
    (y v : Mat n k) (ht : IsTangent y v) :
    HasDerivAt (fun t => Fval q (expStep y v t)) (ip (gradQ q y) v) 0 ∧
    HasDerivAt (deriv (fun t => Fval q (expStep y v t))) (2 * hessForm q y v) 0 := by
  have hfirst (t : ℝ) : HasDerivAt (fun s => Fval q (expStep y v s))
      (2 * mixed q (expVelocity y v t) (expStep y v t)) t := by
    have h := mixed_derivative q (expStep y v) (expStep y v)
      (expVelocity y v t) (expVelocity y v t) t
      (expStep_derivative y v t) (expStep_derivative y v t)
    simpa only [mixed_self, mixed_symm q hsym (expStep y v t) (expVelocity y v t),
      two_mul] using h
  constructor
  · have hip : ip (gradQ q y) v = 2 * mixed q v y := by
      unfold ip gradQ mixed
      have hterm (i : Fin n) (p : Fin k) :
          2 * (QYrow q y i p - dval q y i * y i p) * v i p =
            2 * (v i p * QYrow q y i p) - (2 * dval q y i) * (y i p * v i p) := by ring
      have hz (i : Fin n) : (∑ p, y i p * v i p) = 0 := ht i
      simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero,
        sub_zero]
    simpa only [expStep_zero, expVelocity_zero, hip] using hfirst 0
  · let w : Mat n k := fun i p => -(rowSpeed v i)^2 * y i p
    have hw (i : Fin n) (p : Fin k) : HasDerivAt (fun s => expVelocity y v s i p) (w i p) 0 := by
      simpa only [expStep_zero, w] using expVelocity_derivative y v 0 i p
    have hh := (mixed_derivative q (expVelocity y v) (expStep y v) w (expVelocity y v 0) 0
      hw (expStep_derivative y v 0)).const_mul 2
    have hm : mixed q w y = -(∑ i, dval q y i * ∑ p, (v i p)^2) := by
      simp only [mixed, w, dval, rowSpeed_sq]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_assoc, ← Finset.mul_sum]
      ring
    rw [show (deriv (fun t => Fval q (expStep y v t))) =
      (fun t => 2 * mixed q (expVelocity y v t) (expStep y v t)) from
        funext fun t => (hfirst t).deriv]
    rw [expStep_zero, expVelocity_zero, hm] at hh
    convert hh using 1
    unfold hessForm mixed QYrow
    ring

theorem gradQ_tangent (q : Mat n n) (y : Mat n k) (hy : UnitRows y) :
    IsTangent y (gradQ q y) := by
  intro i
  have hterm (p : Fin k) : y i p * gradQ q y i p =
      2 * (y i p * QYrow q y i p) - (2 * dval q y i) * (y i p)^2 := by
    unfold gradQ
    ring
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hy i, mul_one]
  change 2 * dval q y i - 2 * dval q y i = 0
  ring

private theorem expStep_localMax (q : Mat n n) (y v : Mat n k)
    (hmax : localMaximum q y) (ht : IsTangent y v) :
    IsLocalMax (fun t => Fval q (expStep y v t)) 0 := by
  rcases hmax with ⟨hy, ε, hε, hlocal⟩
  have hcont : ContinuousAt (fun (t : ℝ) (i : Fin n) (p : Fin k) => expStep y v t i p) 0 :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun p =>
      (expStep_derivative y v 0 i p).continuousAt
  have he := hcont.eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [he] with t htε
  rw [expStep_zero]
  apply hlocal _ (expStep_unitRows y v hy ht t)
  simpa only [Metric.mem_ball, expStep_zero] using htε

/-- Every feasible-neighborhood local maximum has zero projected gradient and
nonpositive Hessian on the full tangent space. -/
theorem localMaximum_secondOrder (q : Mat n n) (hsym : ∀ i j, q i j = q j i)
    (y : Mat n k) (hmax : localMaximum q y) :
    stationary q y ∧ TauConcave q y 0 := by
  constructor
  · let v := gradQ q y
    have ht := gradQ_tangent q y hmax.1
    have hd := (sphere_objective_derivatives q hsym y v ht).1.deriv
    rw [(expStep_localMax q y v hmax ht).deriv_eq_zero] at hd
    have hz : (∑ i, ∑ p, (v i p)^2) = 0 := by
      simpa [v, ip, pow_two] using hd.symm
    intro i p
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (j : Fin n) _ => Finset.sum_nonneg fun (l : Fin k) _ => sq_nonneg (v j l))).mp hz i
        (Finset.mem_univ i)
    have hp := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (l : Fin k) _ => sq_nonneg (v i l))).mp hrow p (Finset.mem_univ p)
    have hv : v i p = 0 := by
      by_contra hv
      exact (pow_two_pos_of_ne_zero hv).ne' hp
    dsimp [v, gradQ] at hv
    change QYrow q y i p = dval q y i * y i p
    linarith
  · intro v ht
    let f := fun t => Fval q (expStep y v t)
    have hlocal : IsLocalMax f 0 := expStep_localMax q y v hmax ht
    obtain ⟨h1, h2⟩ := sphere_objective_derivatives q hsym y v ht
    by_contra! h
    simp only [zero_div, zero_mul] at h
    have h2pos : 0 < deriv (deriv f) 0 := by rw [h2.deriv]; linarith
    have hmin := isLocalMin_of_deriv_deriv_pos h2pos hlocal.deriv_eq_zero h1.continuousAt
    have hconst : f =ᶠ[𝓝 0] fun _ => f 0 :=
      (hlocal.and hmin).mono fun _ he => le_antisymm he.1 he.2
    have hzero := hconst.deriv.deriv_eq
    simp only [deriv_const'] at hzero
    linarith

/-- At a stationary factor the objective difference is exactly the slack
quadratic form on the ambient displacement between two feasible factors. -/
theorem stationary_gap_eq (q : Mat n n) (hsym : ∀ i j, q i j = q j i)
    (y x : Mat n k) (hy : UnitRows y) (hx : UnitRows x) (hs : stationary q y) :
    Fval q x - Fval q y = hessForm q y (fun i p => x i p - y i p) := by
  let u : Mat n k := fun i p => x i p - y i p
  have hcoord (i : Fin n) (p : Fin k) : x i p = y i p + u i p := by
    dsimp [u]
    ring
  have hQ (i : Fin n) (p : Fin k) : QYrow q x i p = QYrow q y i p + QYrow q u i p := by
    unfold QYrow
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_add, ← hcoord]
  have he : mixed q x x = mixed q y y + mixed q u u + (mixed q y u + mixed q u y) := by
    unfold mixed
    have hterm (i : Fin n) (p : Fin k) :
        x i p * QYrow q x i p = y i p * QYrow q y i p + u i p * QYrow q u i p +
          (y i p * QYrow q u i p + u i p * QYrow q y i p) := by
      rw [hQ, hcoord i p]
      ring
    simp only [hterm, Finset.sum_add_distrib]
  rw [mixed_symm q hsym y u, mixed_self q x, mixed_self q y] at he
  have hrow (i : Fin n) : 2 * (∑ p, y i p * u i p) = -(∑ p, (u i p)^2) := by
    have hterm (p : Fin k) : (x i p)^2 =
        (y i p)^2 + 2*(y i p*u i p) + (u i p)^2 := by
      rw [hcoord]
      ring
    have h := hx i
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hy i] at h
    linarith
  have hcross : mixed q u y + mixed q u y = -(∑ i, dval q y i * ∑ p, (u i p)^2) := by
    have hstat (i : Fin n) (p : Fin k) : QYrow q y i p = dval q y i * y i p := hs i p
    unfold mixed
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpt (p : Fin k) : u i p * QYrow q y i p = dval q y i * (y i p * u i p) := by
      rw [hstat]
      ring
    simp only [hpt, ← Finset.mul_sum]
    linear_combination (dval q y i) * (hrow i)
  rw [hcross] at he
  change Fval q x - Fval q y = mixed q u u - (∑ i, dval q y i * ∑ p, (u i p)^2)
  linarith

end Paper11
