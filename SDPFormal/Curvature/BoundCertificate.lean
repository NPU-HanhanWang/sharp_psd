/-
**Corollary 2.3**（Computable upper certificate）。

论文：若 τ̄ ≥ 0 是 Y 处 Riemannian Hessian 最大特征值的认证上界，则
  OPT(Q) ≤ SDP(Q) ≤ k/(k−1) (F_Q(Y) + nτ̄/2).

由 Theorem 2.2 直接整理得到（对每个椭圆体可行 X，取上确界即得）。
-/
import SDPFormal.Curvature.Theorem22

/-!
Module `SDPFormal.Curvature.BoundCertificate`: Corollary 2.3, a computable upper certificate.

See `SDPFormal/Curvature/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k m : ℕ}

/-- **Corollary 2.3**：由主不等式得到的可计算上界证书。 -/
theorem bound_certificate (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * Q i j * v j)
    (y : Fin n → Fin k → ℝ) (hy : UnitRows y)
    (τbar : ℝ) (hτ : 0 ≤ τbar) (hk : 2 ≤ k) (hconc : TauConcave Q y τbar)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i, ∑ l, (u i l) ^ 2 = 1) :
    (∑ i, ∑ j, Q i j * ∑ l, u i l * u j l)
      ≤ (k : ℝ) / ((k : ℝ) - 1) * (Fval Q y + (n : ℝ) * τbar / 2) := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h := sharp_bound Q hQ y hy τbar hk hτ hconc u hu
  have h2 : ((k : ℝ) - 1) / k * (∑ i, ∑ j, Q i j * ∑ l, u i l * u j l)
      ≤ Fval Q y + (n : ℝ) * τbar / 2 := by linarith
  have hfac : (k : ℝ) / ((k : ℝ) - 1) * (((k : ℝ) - 1) / k) = 1 := by
    field_simp
  have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt (div_pos hkpos hk1))
  rwa [← mul_assoc, hfac, one_mul] at h3

end SDPFormal
