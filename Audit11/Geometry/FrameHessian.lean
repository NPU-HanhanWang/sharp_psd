import Audit11.Geometry.Sharp

/-!
Module `Audit11.Geometry.FrameHessian`: Hessian form of the moment frame.

See `Audit11/Geometry/README.md` for the group layout.
-/

open Finset
namespace SDPFormal.Audit11
variable {n k : ℕ}

theorem frame_hessian_quadratic (y V : Fin n → Fin k → ℝ) (hf : Frame y)
    (hn : 0 < n) (hk : 0 < k) (a : ℝ) :
    hessForm (Qa y a) y V / n =
      a * (∑ p, (vbar V p)^2) + k * (∑ p, ∑ q, (Mmom y V p q)^2) -
        (∑ i, ∑ p, (V i p)^2) / n := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hval := trace_D_eq_F (Qa y a) V
  change (∑ i, ∑ p, V i p * ∑ j, Qa y a i j * V j p) = Fval (Qa y a) V at hval
  rw [hessForm, hval, Fval_Qa_normal y a V hnR]
  simp only [dval_Qa y hf a hk hn, one_mul, vbar, mul_pow, ← Finset.mul_sum]
  field_simp

private theorem frame_cost_action (y V : Fin n → Fin k → ℝ) (a : ℝ) (i : Fin n) (p : Fin k) :
    QYrow (Qa y a) V i p =
      a * vbar V p + k * (∑ q, Mmom y V p q * y i q) := by
  have hterm (j : Fin n) :
      Qa y a i j * V j p = (a / n) * V j p +
        ((k : ℝ) / n) * ∑ q, y i q * (V j p * y j q) := by
    have hsum : (∑ q, y i q * y j q) * V j p =
        ∑ q, y i q * (V j p * y j q) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun q _ => by ring)
    rw [Qa, gram, add_mul, mul_assoc, hsum]
  simp only [QYrow, hterm, Finset.sum_add_distrib, ← Finset.mul_sum, vbar, Mmom]
  congr 1
  · ring
  · rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    simp_rw [show ∀ (q : Fin k), (n : ℝ)⁻¹ * (∑ j, V j p * y j q) * y i q =
      (n : ℝ)⁻¹ * (y i q * ∑ j, V j p * y j q) by intro q; ring]
    rw [← Finset.mul_sum]
    ring

/-- Projection of the coordinate half Hessian, with the paper's Frobenius convention. -/
theorem frame_hessian_action (y V : Fin n → Fin k → ℝ) (hf : Frame y)
    (hn : 0 < n) (hk : 0 < k) (a : ℝ) (ht : IsTangent y V) (i : Fin n) (p : Fin k) :
    (∑ q, Proj y i p q * (QYrow (Qa y a) V i q - dval (Qa y a) y i * V i q)) =
      Lop y V a i p := by
  have hterm (q : Fin k) :
      Proj y i p q * (QYrow (Qa y a) V i q - dval (Qa y a) y i * V i q) =
        a * (Proj y i p q * vbar V q) +
          k * (Proj y i p q * ∑ r, Mmom y V q r * y i r) - Proj y i p q * V i q := by
    rw [frame_cost_action, dval_Qa y hf a hk hn i]
    ring
  have hp : ∑ q, Proj y i p q * V i q = V i p := by
    rw [Proj_mul_eq, ht i]
    ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp, Lop]
  ring

end SDPFormal.Audit11
