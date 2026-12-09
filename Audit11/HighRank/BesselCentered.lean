/-
The centred form of Bessel's inequality:
`∑_l (u_l · v)² ≤ ‖v‖² − (Σv)²/n`, i.e. Bessel applied to the residual `v − v̄e`.

Since the perturbation vectors are orthogonal to `e`, the inner products `u_l · v` only see
the centred part of `v`. Combined with the `a = 1` frame bound (already proved as
`dualCert_psd y … 1`), this gives `aI − Q_ε ⪰ 0` as soon as `ε ≤ a − 1`; see
`QepsSDP.lean`.
-/
import Audit11.HighRank.QepsRank

/-!
Module `Audit11.HighRank.BesselCentered`: Centered Bessel inequality.

See `Audit11/HighRank/README.md` for the group layout.
-/

open Finset

noncomputable section

namespace SDPFormal.Audit11

variable {n m : ℕ}

/-- The empirical mean of a vector. -/
noncomputable def vbar (v : Fin n → ℝ) : ℝ := (∑ i, v i) / (n : ℝ)

/-- **Pythagoras for the centred vector**: `‖v − v̄e‖² = ‖v‖² − (Σv)²/n`. -/
theorem sum_sq_centered {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    ∑ i, (v i - vbar v) ^ 2 = ∑ i, (v i) ^ 2 - (∑ i, v i) ^ 2 / (n : ℝ) := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpt : ∀ i : Fin n, (v i - vbar v) ^ 2
      = (v i) ^ 2 - 2 * vbar v * v i + (vbar v) ^ 2 := fun i => by ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [vbar]
  field_simp
  ring

/-- Orthogonality to `e` makes the pairing blind to the mean. -/
theorem dot_centered {n : ℕ} {u v : Fin n → ℝ} (h : ∑ i, u i = 0) :
    ∑ i, u i * v i = ∑ i, u i * (v i - vbar v) := by
  classical
  have hpt : ∀ i : Fin n, u i * (v i - vbar v) = u i * v i - vbar v * u i := fun i => by ring
  simp only [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, h, mul_zero, sub_zero]

/-- **Centred Bessel inequality.** -/
theorem bessel_centered {n m : ℕ} (u : Fin m → Fin n → ℝ)
    (hu : ∀ l l', ∑ i, u l i * u l' i = if l = l' then (1 : ℝ) else 0)
    (hue : ∀ l, ∑ i, u l i = 0) (hn : 0 < n) (v : Fin n → ℝ) :
    ∑ l, (∑ i, u l i * v i) ^ 2 ≤ ∑ i, (v i) ^ 2 - (∑ i, v i) ^ 2 / (n : ℝ) := by
  classical
  have h := bessel u hu (fun i => v i - vbar v)
  have hL : ∀ l : Fin m,
      ∑ i, u l i * (v i - vbar v) = ∑ i, u l i * v i := fun l => (dot_centered (hue l)).symm
  rw [← sum_sq_centered hn v]
  rw [show (∑ l, (∑ i, u l i * v i) ^ 2)
      = ∑ l, (∑ i, u l i * (v i - vbar v)) ^ 2 from
    Finset.sum_congr rfl fun l _ => by rw [hL l]]
  exact h

end SDPFormal.Audit11
