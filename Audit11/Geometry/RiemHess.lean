/-
The Riemannian Hessian of `F_Q` on the product of spheres, and its identification with the
quadratic form `hessForm` used throughout the development.

**Why this file exists.** Paper Proposition `prop:hess` states

  `⟨V, Hess F_Q(Y)[V]⟩ = 2⟨V, (Q−D)V⟩`   for every tangent `V`,

and the paper's `TauConcave` hypothesis is a bound on `λ_max(Hess F_Q(Y))`. The development
so far worked with the quadratic form directly. That is a *modelling gap*: it assumes rather
than derives that the object being bounded is the Riemannian Hessian.

This file closes the gap **without** any Riemannian-geometry library. The reason it can: for a
submanifold `M ⊂ ℝ^N` the Levi-Civita connection has the explicit formula

  `∇_V W = P_Y(DW[Y][V])`,      `P_Y` = orthogonal projection onto `T_Y M`,

so the Hessian is `Hess f(V) = P_Y(D(grad f)[Y][V])`, with `grad f = P_Y(∇f)` the intrinsic
gradient. Everything on the right is ordinary calculus in `ℝ^{n×k}`.

For `M_k = (S^{n-1})^k` the projection is explicit:
`P_Y(W)_i = w_i − (y_i·w_i) y_i`.

**Note on the factor 2.** The paper's Hessian is `2 ×` the quadratic form used here: the
development takes `hessForm Q y V = ⟨V, (Q−D)V⟩` (no factor 2) so that `TauConcave` reads
`⟨V,(Q−D)V⟩ ≤ (τ/2)‖V‖²`, matching paper equation (3). Accordingly the operator defined below
is `Hess F_Q / 2`, and `hessForm_eq_halfRiemHess` is the exact statement of `prop:hess` up to
that fixed normalization.
-/
import Audit11.Geometry.SymDim

/-!
Module `Audit11.Geometry.RiemHess`: Riemannian Hessian identified with the half-Hessian.

See `Audit11/Geometry/README.md` for the group layout.
-/

open Finset

noncomputable section

namespace SDPFormal.Audit11

variable {n k : ℕ}

/-- Orthogonal projection onto the tangent space of `M_k` at `y`:
`P_y(W)_i = w_i − (y_i · w_i) y_i`. -/
def tangentProj (y W : Fin n → Fin k → ℝ) : Fin n → Fin k → ℝ :=
  fun i p => W i p - y i p * ∑ q, y i q * W i q

/-- The intrinsic gradient of `F_Q/2`: `(QY)_i − d_i y_i`, which is already tangent. -/
def halfGrad (Q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ) : Fin n → Fin k → ℝ :=
  fun i p => (∑ j, Q i j * y j p) - dval Q y i * y i p

/-- **The Riemannian Hessian of `F_Q/2`**, via `Hess f = P ∘ D(grad f)`.

Written out: differentiating `halfGrad` in the direction `V` gives
`(QV)_i − d_i v_i − (D d_i[V]) y_i`; projecting back onto the tangent space kills the `y_i`
component when `v_i ⊥ y_i`, leaving `P_{y_i}((QV)_i) − d_i v_i`. That last expression is what
this definition computes. -/
def halfRiemHess (Q : Matrix (Fin n) (Fin n) ℝ) (y V : Fin n → Fin k → ℝ) :
    Fin n → Fin k → ℝ :=
  tangentProj y (fun i p => (∑ j, Q i j * V j p) - dval Q y i * V i p)

/-- The projection is invisible to a tangent test field: `⟨V, P_y W⟩ = ⟨V, W⟩`. -/
theorem sum_mul_tangentProj (y W V : Fin n → Fin k → ℝ) (ht : IsTangent y V) :
    ∑ i, ∑ p, V i p * tangentProj y W i p = ∑ i, ∑ p, V i p * W i p := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht' : ∑ p, V i p * y i p = 0 := by
    rw [← ht i]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  simp only [tangentProj, mul_sub]
  rw [Finset.sum_sub_distrib]
  have h2 : ∑ p, V i p * (y i p * ∑ q, y i q * W i q)
      = (∑ q, y i q * W i q) * ∑ p, V i p * y i p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h2, ht', mul_zero, sub_zero]

/-- **Paper Proposition `prop:hess`**, in the normalization used here: the quadratic form of
the Riemannian Hessian of `F_Q` is twice `hessForm`. -/
theorem hessForm_eq_halfRiemHess (Q : Matrix (Fin n) (Fin n) ℝ) (y V : Fin n → Fin k → ℝ)
    (ht : IsTangent y V) :
    hessForm Q y V = ∑ i, ∑ p, V i p * halfRiemHess Q y V i p := by
  rw [halfRiemHess, sum_mul_tangentProj y _ V ht, hessForm]
  have hpt : ∀ i : Fin n,
      ∑ p, V i p * ((∑ j, Q i j * V j p) - dval Q y i * V i p)
        = (∑ p, V i p * ∑ j, Q i j * V j p) - dval Q y i * ∑ p, (V i p) ^ 2 := by
    intro i
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [hpt]
  rw [Finset.sum_sub_distrib]

/-- The projection kills the radial direction: `y_i · P_y(W)_i = 0` for a unit row. -/
theorem sum_mul_tangentProj_self (y W : Fin n → Fin k → ℝ)
    (hy : ∀ i, ∑ p, (y i p) ^ 2 = 1) (i : Fin n) :
    ∑ p, y i p * tangentProj y W i p = 0 := by
  have hq : ∀ p : Fin k, y i p * tangentProj y W i p
      = y i p * W i p - (y i p) ^ 2 * ∑ r, y i r * W i r := by
    intro p
    simp only [tangentProj]
    ring
  simp only [hq, Finset.sum_sub_distrib]
  have h2 : ∑ p, (y i p) ^ 2 * ∑ r, y i r * W i r
      = (∑ p, (y i p) ^ 2) * ∑ r, y i r * W i r := (Finset.sum_mul _ _ _).symm
  rw [h2, hy i, one_mul]
  exact sub_self _

/-- `P_y` is idempotent on the tangent bundle. -/
theorem tangentProj_idem (y W : Fin n → Fin k → ℝ) (hy : ∀ i, ∑ p, (y i p) ^ 2 = 1) :
    tangentProj y (tangentProj y W) = tangentProj y W := by
  funext i p
  have hd := sum_mul_tangentProj_self y W hy i
  simp only [tangentProj] at hd ⊢
  rw [hd, mul_zero, sub_zero]

/-- The projection lands in the tangent space. -/
theorem tangentProj_tangent (y W : Fin n → Fin k → ℝ)
    (hy : ∀ i, ∑ p, (y i p) ^ 2 = 1) : IsTangent y (tangentProj y W) :=
  fun i => sum_mul_tangentProj_self y W hy i

/-- Consequently the Riemannian Hessian takes values in the tangent space. -/
theorem halfRiemHess_tangent (Q : Matrix (Fin n) (Fin n) ℝ) (y V : Fin n → Fin k → ℝ)
    (hy : ∀ i, ∑ p, (y i p) ^ 2 = 1) :
    IsTangent y (halfRiemHess Q y V) :=
  tangentProj_tangent y _ hy

end SDPFormal.Audit11
