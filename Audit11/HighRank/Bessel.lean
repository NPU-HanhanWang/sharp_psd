/-
Bessel's inequality for a finite orthonormal family in `ℝⁿ`, in the explicit-sum form used
throughout this project (no inner-product-space API).

This is the missing ingredient for `aI − Q_ε ⪰ 0`: because the perturbation vectors `u_l` are
orthonormal we get `∑_l (u_l · w)² ≤ ‖w‖²`, which is exactly the bound on `‖Uᵀw‖²` needed in
the proof of `SDP(Q_ε) = a n`.
-/
import Audit11.HighRank.Qeps

/-!
Module `Audit11.HighRank.Bessel`: Bessel's inequality for a finite orthonormal family.

See `Audit11/HighRank/README.md` for the group layout.
-/

open Finset

noncomputable section

namespace SDPFormal.Audit11

/-- **Bessel's inequality.** For an orthonormal family `u` and any `w`,
`∑_l (u_l · w)² ≤ ‖w‖²`. -/
theorem bessel {n m : ℕ} (u : Fin m → Fin n → ℝ)
    (hu : ∀ l l', ∑ i, u l i * u l' i = if l = l' then (1 : ℝ) else 0) (w : Fin n → ℝ) :
    ∑ l, (∑ i, u l i * w i) ^ 2 ≤ ∑ i, (w i) ^ 2 := by
  classical
  set a : Fin m → ℝ := fun l => ∑ i, u l i * w i with ha
  -- the squared norm of the residual `w − Σ_l a_l u_l` is nonnegative
  have hnn : 0 ≤ ∑ i, (w i - ∑ l, a l * u l i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- expand it
  have hpt : ∀ i, (w i - ∑ l, a l * u l i) ^ 2
      = (w i) ^ 2 - 2 * (w i * ∑ l, a l * u l i) + (∑ l, a l * u l i) ^ 2 :=
    fun i => by ring
  -- the cross term is `Σ_l a_l²`
  have hcross : ∑ i, w i * (∑ l, a l * u l i) = ∑ l, (a l) ^ 2 := by
    have h1 : ∀ i, w i * (∑ l, a l * u l i) = ∑ l, a l * (u l i * w i) := by
      intro i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum]
    ring
  -- the square term is `Σ_l a_l²` as well
  have hsq : ∑ i, (∑ l, a l * u l i) ^ 2 = ∑ l, (a l) ^ 2 := by
    have h2 : ∀ i, (∑ l, a l * u l i) ^ 2
        = ∑ l, ∑ l', (a l * u l i) * (a l' * u l' i) := by
      intro i
      rw [pow_two, Finset.sum_mul_sum]
    simp only [h2]
    calc (∑ i, ∑ l, ∑ l', (a l * u l i) * (a l' * u l' i))
        = ∑ l, ∑ i, ∑ l', (a l * u l i) * (a l' * u l' i) := Finset.sum_comm
      _ = ∑ l, ∑ l', ∑ i, (a l * u l i) * (a l' * u l' i) :=
          Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ l, ∑ l', a l * a l' * (∑ i, u l i * u l' i) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
          have : ∀ i, (a l * u l i) * (a l' * u l' i) = a l * a l' * (u l i * u l' i) :=
            fun i => by ring
          simp only [this, ← Finset.mul_sum]
      _ = ∑ l, ∑ l', a l * a l' * (if l = l' then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
          rw [hu l l']
      _ = ∑ l, (a l) ^ 2 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_eq_single l]
          · rw [if_pos rfl]; ring
          · intro l' _ hl'; rw [if_neg (Ne.symm hl'), mul_zero]
          · intro hl; exact absurd (Finset.mem_univ l) hl
  have hexp : ∑ i, (w i - ∑ l, a l * u l i) ^ 2
      = (∑ i, (w i) ^ 2) - 2 * (∑ i, w i * ∑ l, a l * u l i)
        + ∑ i, (∑ l, a l * u l i) ^ 2 := by
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, hcross, hsq] at hnn
  have hgoal : ∑ l, (a l) ^ 2 ≤ ∑ i, (w i) ^ 2 := by linarith
  simpa only [ha] using hgoal

end SDPFormal.Audit11
