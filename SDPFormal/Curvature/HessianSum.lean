/-
Theorem 2.2 证明的求和步骤。

论文原文："Summing ⟨V,(Q−D)V⟩ ≤ (τ/2)‖V‖² yields …"。
本文件把 `hessForm` 对 `(ℓ,p)` 求和的结果算清楚：

  ∑_{ℓ,p} ⟨V^{ℓp}, (Q−D)V^{ℓp}⟩
    = ∑ᵢⱼ Qᵢⱼ Xᵢⱼ (k−2+Sᵢⱼ²) − (k−1) F_Q(Y)

左边第一项用式 (6)，第二项用式 (5) 与 `tr D = F_Q(Y)`。
-/
import SDPFormal.Foundation.Basic
import SDPFormal.Curvature.CenteredProjector
import SDPFormal.Foundation.Identities
import SDPFormal.Foundation.TangentField

/-!
Module `SDPFormal.Curvature.HessianSum`: Summation step in the proof of Theorem 2.2.

See `SDPFormal/Curvature/README.md` for the group layout.
-/

open Finset

namespace SDPFormal

variable {n k m : ℕ}

/-- 三重求和换序：`∑a ∑b ∑c = ∑c ∑a ∑b`。 -/
theorem sum_swap3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → ℝ) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ a, ∑ b, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c
      = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm

/-- **`Q` 部分**：`∑_{ℓ,p} ∑ᵢ ∑_q vᵢ^{ℓp}(Qv^{ℓp})ᵢ = ∑ᵢⱼ Qᵢⱼ Xᵢⱼ (k−2+Sᵢⱼ²)`。 -/
theorem sum_hessForm_Q (Q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ)
    (hy : UnitRows y) (u : Fin n → Fin m → ℝ) :
    ∑ l, ∑ p, ∑ i, ∑ q, Vfield y u l p i q * (∑ j, Q i j * Vfield y u l p j q)
      = ∑ i, ∑ j, Q i j * (∑ l, u i l * u j l)
          * ((k : ℝ) - 2 + (∑ r, y i r * y j r) ^ 2) := by
  classical
  -- 第一步：把内层写成 ∑ⱼ Qᵢⱼ ∑_q vᵢvⱼ
  have hexp : ∀ (l : Fin m) (p : Fin k),
      ∑ i, ∑ q, Vfield y u l p i q * (∑ j, Q i j * Vfield y u l p j q)
        = ∑ i, ∑ j, Q i j * ∑ q, Vfield y u l p i q * Vfield y u l p j q := by
    intro l p
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ q, Vfield y u l p i q * (∑ j, Q i j * Vfield y u l p j q)
        = ∑ q, ∑ j, Q i j * (Vfield y u l p i q * Vfield y u l p j q) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ q, Q i j * (Vfield y u l p i q * Vfield y u l p j q) :=
          Finset.sum_comm
      _ = ∑ j, Q i j * ∑ q, Vfield y u l p i q * Vfield y u l p j q := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
  simp only [hexp]
  -- 第二步：把 Σ_{ℓ,p} 与 Σᵢⱼ 交换
  rw [sum_swap4 (α := Fin m) (β := Fin k) (γ := Fin n) (δ := Fin n)
    (F := fun l p i j => Q i j * ∑ q, Vfield y u l p i q * Vfield y u l p j q)]
  -- 第三步：每个 (i,j) 用式 (6)
  have h2 : ∀ i j : Fin n,
      ∑ l, ∑ p, Q i j * (∑ q, Vfield y u l p i q * Vfield y u l p j q)
        = Q i j * ((∑ l, u i l * u j l) * ((k : ℝ) - 2 + (∑ r, y i r * y j r) ^ 2)) := by
    intro i j
    calc ∑ l, ∑ p, Q i j * (∑ q, Vfield y u l p i q * Vfield y u l p j q)
        = ∑ l, (Q i j * ∑ p, ∑ q, Vfield y u l p i q * Vfield y u l p j q) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
      _ = Q i j * ∑ l, ∑ p, ∑ q, Vfield y u l p i q * Vfield y u l p j q := by
          rw [Finset.mul_sum]
      _ = Q i j * ((∑ l, u i l * u j l) * ((k : ℝ) - 2 + (∑ r, y i r * y j r) ^ 2)) := by
          rw [sum_Vfield_inner y hy u i j]
  simp only [h2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **`D` 部分**：`∑_{ℓ,p} ∑ᵢ dᵢ ‖vᵢ^{ℓp}‖² = (k−1) F_Q(Y)`。 -/
theorem sum_hessForm_D (Q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ)
    (hy : UnitRows y) (u : Fin n → Fin m → ℝ) (hu : ∀ i, ∑ l, (u i l) ^ 2 = 1) :
    ∑ l, ∑ p, ∑ i, dval Q y i * ∑ q, (Vfield y u l p i q) ^ 2
      = ((k : ℝ) - 1) * Fval Q y := by
  classical
  rw [sum_swap3 (α := Fin m) (β := Fin k) (γ := Fin n)
    (F := fun l p i => dval Q y i * ∑ q, (Vfield y u l p i q) ^ 2)]
  simp only [← Finset.mul_sum]
  have hnorm : ∀ i : Fin n, ∑ l, ∑ p, ∑ q, (Vfield y u l p i q) ^ 2 = (k : ℝ) - 1 :=
    fun i => sum_Vfield_norm y hy u hu i
  simp only [hnorm]
  rw [← Finset.sum_mul, trace_D_eq_F]
  simp only [Fval]
  ring

/-- **求和主结果**：`∑_{ℓ,p} hessForm(V^{ℓp})` 的显式值。 -/
theorem sum_hessForm (Q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ)
    (hy : UnitRows y) (u : Fin n → Fin m → ℝ) (hu : ∀ i, ∑ l, (u i l) ^ 2 = 1) :
    ∑ l, ∑ p, hessForm Q y (Vfield y u l p)
      = (∑ i, ∑ j, Q i j * (∑ l, u i l * u j l)
            * ((k : ℝ) - 2 + (∑ r, y i r * y j r) ^ 2))
        - ((k : ℝ) - 1) * Fval Q y := by
  classical
  simp only [hessForm, Finset.sum_sub_distrib, sum_hessForm_Q Q y hy u,
    sum_hessForm_D Q y hy u hu]

end SDPFormal
