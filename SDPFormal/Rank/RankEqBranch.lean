/-
Theorem 3.1 的 `rank(Y)=k` 分支。

论文第 4 步：令 `B = D^{-1/2}QD^{-1/2}`，则 `B ⪰ 0`、`rank(B)=rank(Q)≤k`，
且驻点条件给出 `B(D^{1/2}Y) = D^{1/2}Y`（`B` 在 k 维子空间上为恒等）。
论文由此断言 `B ⪯ I`。

**绕开谱定理的证明**：设 `S = ⟨u, Bu⟩`。
* `Bu` 落在 `B` 的像里，而像恰为那 k 维子空间，故 `B(Bu) = Bu`；
* 配合 `B` 对称：`‖Bu‖² = ⟨u, B(Bu)⟩ = ⟨u, Bu⟩ = S`；
* Cauchy–Schwarz：`S² = ⟨u,Bu⟩² ≤ ‖u‖²·‖Bu‖² = ‖u‖²·S`；
* 又 `S = ‖Bu‖² ≥ 0`，故 `S ≤ ‖u‖²`，即 `B ⪯ I`。

注：`rank(Q) ≤ k` 用等价的**像包含条件**替代（在 `QY=DY` 下两者等价，
因为 `range(Y) ⊆ range(Q)` 且 `dim range(Y)=k`）。
-/
import SDPFormal.Foundation.Basic
import SDPFormal.Foundation.Identities
import SDPFormal.Rank.RankThreshold

/-!
Module `SDPFormal.Rank.RankEqBranch`: The rank(Y) = k branch of Theorem 3.1.

See `SDPFormal/Rank/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

private lemma aux_ineq (S N : ℝ) (hN : 0 ≤ N) (hsq : S ^ 2 ≤ N * S) (hnn : 0 ≤ S) :
    S ≤ N := by
  by_cases h0 : S = 0
  · rw [h0]; exact hN
  · have hp : 0 < S := lt_of_le_of_ne hnn (Ne.symm h0)
    by_contra h
    push Not at h
    have hfac : S * (S - N) ≤ 0 := by nlinarith [hsq]
    have hpos : 0 < S * (S - N) := mul_pos hp (by linarith)
    linarith

/-- **核心引理**：`B` 对称、`B wₚ = wₚ`、`B` 的像落在 `span{wₚ}` 中，则 `B ⪯ I`。 -/
theorem key_lemma (B : Fin n → Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (hBsym : ∀ i j, B i j = B j i)
    (hfix : ∀ p i, ∑ j, B i j * w p j = w p i)
    (hspan : ∀ u : Fin n → ℝ, ∃ c : Fin k → ℝ,
      ∀ i, ∑ j, B i j * u j = ∑ p, c p * w p i)
    (u : Fin n → ℝ) :
    ∑ i, ∑ j, u i * B i j * u j ≤ ∑ i, (u i) ^ 2 := by
  classical
  set Bu : Fin n → ℝ := fun i => ∑ j, B i j * u j with hBu
  -- (1) B(Bu) = Bu
  have hBB : ∀ i, ∑ j, B i j * Bu j = Bu i := by
    intro i
    obtain ⟨c, hc⟩ := hspan u
    have hBueq : ∀ j, Bu j = ∑ p, c p * w p j := fun j => hc j
    simp only [hBueq]
    rw [show (∑ j, B i j * ∑ p, c p * w p j)
          = ∑ j, ∑ p, B i j * (c p * w p j) from by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]]
    rw [Finset.sum_comm]
    rw [show (∑ p, ∑ j, B i j * (c p * w p j))
          = ∑ p, c p * (∑ j, B i j * w p j) from by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring]
    simp only [hfix]
  -- (2) ‖Bu‖² = ⟨u, Bu⟩
  have hnorm2 : ∑ i, (Bu i) ^ 2 = ∑ i, u i * Bu i := by
    have hstep : ∀ i, (Bu i) ^ 2 = ∑ j, Bu i * (B i j * u j) := by
      intro i
      have h : Bu i = ∑ j, B i j * u j := rfl
      rw [sq, h, Finset.mul_sum]
    calc ∑ i, (Bu i) ^ 2
        = ∑ i, ∑ j, Bu i * (B i j * u j) := Finset.sum_congr rfl fun i _ => hstep i
      _ = ∑ j, ∑ i, Bu i * (B i j * u j) := Finset.sum_comm
      _ = ∑ j, ∑ i, B j i * u j * Bu i := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [hBsym i j]; ring
      _ = ∑ j, u j * Bu j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show (∑ i, B j i * u j * Bu i) = u j * ∑ i, B j i * Bu i from by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring]
          rw [hBB j]
  -- (3) Cauchy–Schwarz
  have hcs : (∑ i, u i * Bu i) ^ 2
      ≤ (∑ i, (u i) ^ 2) * (∑ i, (Bu i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (f := u) (g := Bu)
  -- (4) 收尾
  have hfin : ∑ i, u i * Bu i ≤ ∑ i, (u i) ^ 2 := by
    refine aux_ineq (∑ i, u i * Bu i) (∑ i, (u i) ^ 2) ?_ ?_ ?_
    · exact Finset.sum_nonneg fun i _ => sq_nonneg _
    · have h := hcs
      rwa [hnorm2] at h
    · rw [← hnorm2]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
  calc ∑ i, ∑ j, u i * B i j * u j
      = ∑ i, u i * Bu i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (∑ j, u i * B i j * u j) = u i * ∑ j, B i j * u j from by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring]
    _ ≤ ∑ i, (u i) ^ 2 := hfin

/-- **Theorem 3.1 的 `rank(Y)=k` 分支**：驻点条件 + 像包含条件 ⟹ `D − Q ⪰ 0`。 -/
theorem rank_eq_branch (Q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ)
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (hQsym : ∀ i j, Q i j = Q j i)
    (hstat : ∀ i p, ∑ j, Q i j * y j p = d i * y i p)
    (hspan : ∀ u : Fin n → ℝ, ∃ c : Fin k → ℝ,
      ∀ i, ∑ j, Q i j * u j = d i * ∑ p, c p * y i p) :
    ∀ v : Fin n → ℝ,
      0 ≤ ∑ i, ∑ j, v i * (Matrix.diagonal d i j - Q i j) * v j := by
  classical
  intro v
  set s : Fin n → ℝ := fun i => Real.sqrt (d i) with hsdef
  have hsne : ∀ i, s i ≠ 0 := fun i => ne_of_gt (Real.sqrt_pos.mpr (hd i))
  have hsp : ∀ i, s i ^ 2 = d i := fun i => Real.sq_sqrt (le_of_lt (hd i))
  have hsi : ∀ i, (s i)⁻¹ * d i = s i := by
    intro i
    rw [← hsp i, sq, ← mul_assoc, inv_mul_cancel₀ (hsne i), one_mul]
  have hsym : ∀ i j : Fin n,
      Q i j * (s i)⁻¹ * (s j)⁻¹ = Q j i * (s j)⁻¹ * (s i)⁻¹ := by
    intro i j; rw [hQsym i j]; ring
  have hfix : ∀ p i, ∑ j, (Q i j * (s i)⁻¹ * (s j)⁻¹) * (s j * y j p) = s i * y i p := by
    intro p i
    have hstep : ∀ j : Fin n,
        (Q i j * (s i)⁻¹ * (s j)⁻¹) * (s j * y j p) = (s i)⁻¹ * (Q i j * y j p) := by
      intro j
      have hj : (s j)⁻¹ * s j = 1 := inv_mul_cancel₀ (hsne j)
      calc (Q i j * (s i)⁻¹ * (s j)⁻¹) * (s j * y j p)
          = (Q i j * (s i)⁻¹) * ((s j)⁻¹ * s j) * y j p := by ring
        _ = (s i)⁻¹ * (Q i j * y j p) := by rw [hj]; ring
    simp only [hstep, ← Finset.mul_sum, hstat i p]
    rw [show (s i)⁻¹ * (d i * y i p) = ((s i)⁻¹ * d i) * y i p from by ring, hsi i]
  have hspan' : ∀ u : Fin n → ℝ, ∃ c : Fin k → ℝ,
      ∀ i, ∑ j, (Q i j * (s i)⁻¹ * (s j)⁻¹) * u j = ∑ p, c p * (s i * y i p) := by
    intro u
    obtain ⟨c, hc⟩ := hspan (fun j => (s j)⁻¹ * u j)
    refine ⟨c, fun i => ?_⟩
    have hstep : ∀ j : Fin n,
        (Q i j * (s i)⁻¹ * (s j)⁻¹) * u j = (s i)⁻¹ * (Q i j * ((s j)⁻¹ * u j)) := by
      intro j; ring
    simp only [hstep, ← Finset.mul_sum, hc i]
    rw [show (s i)⁻¹ * (d i * ∑ p, c p * y i p) = ((s i)⁻¹ * d i) * ∑ p, c p * y i p
        from by ring, hsi i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hkey := key_lemma (B := fun i j => Q i j * (s i)⁻¹ * (s j)⁻¹)
    (w := fun p i => s i * y i p) hsym hfix hspan' (fun i => s i * v i)
  have hL : ∀ i j : Fin n, (s i * v i) * (Q i j * (s i)⁻¹ * (s j)⁻¹) * (s j * v j)
      = Q i j * (v i * v j) := by
    intro i j
    have hi : s i * (s i)⁻¹ = 1 := mul_inv_cancel₀ (hsne i)
    have hj : s j * (s j)⁻¹ = 1 := mul_inv_cancel₀ (hsne j)
    calc (s i * v i) * (Q i j * (s i)⁻¹ * (s j)⁻¹) * (s j * v j)
        = Q i j * ((s i * (s i)⁻¹) * ((s j) * (s j)⁻¹)) * (v i * v j) := by ring
      _ = Q i j * (v i * v j) := by rw [hi, hj]; ring
  simp only [hL] at hkey
  have hR : ∑ i, (s i * v i) ^ 2 = ∑ i, d i * (v i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, hsp i]
  rw [hR] at hkey
  have hexp : ∀ i : Fin n, ∑ j, v i * (Matrix.diagonal d i j - Q i j) * v j
      = d i * (v i) ^ 2 - ∑ j, Q i j * (v i * v j) := by
    intro i
    simp only [mul_sub, sub_mul]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp only [Matrix.diagonal_apply_eq]
        ring
      · intro b _ hb
        have hne : i ≠ b := fun h => hb h.symm
        simp [Matrix.diagonal_apply_ne d hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    · refine Finset.sum_congr rfl fun j _ => by ring
  simp only [hexp, Finset.sum_sub_distrib]
  linarith [hkey]

/-- **Theorem 3.1（`rank(Y)=k` 分支，完整）**：驻点 + 像包含 ⟹ `⟨Q,X⟩ ≤ F_Q(Y)`。 -/
theorem cost_rank_threshold_rank_eq (Q : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → Fin k → ℝ) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (hQsym : ∀ i j, Q i j = Q j i)
    (hstat : ∀ i p, ∑ j, Q i j * y j p = d i * y i p)
    (hspan : ∀ u : Fin n → ℝ, ∃ c : Fin k → ℝ,
      ∀ i, ∑ j, Q i j * u j = d i * ∑ p, c p * y i p)
    (hdeq : ∀ i, d i = dval Q y i)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i, ∑ l, (u i l) ^ 2 = 1) :
    ∑ i, ∑ j, Q i j * (∑ l, u i l * u j l) ≤ Fval Q y := by
  have hDQ := rank_eq_branch Q y d hd hQsym hstat hspan
  have h := weak_duality Q d hDQ u hu
  have hsum : ∑ i, d i = Fval Q y := by
    have h1 : ∑ i, d i = ∑ i, dval Q y i := Finset.sum_congr rfl fun i _ => hdeq i
    rw [h1, trace_D_eq_F]
    rfl
  rwa [hsum] at h

end SDPFormal
