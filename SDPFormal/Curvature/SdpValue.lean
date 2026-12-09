/-
**椭圆体 SDP 的最优值**（论文式 (1) 中的 `SDP(Q)`），以及 Theorem 2.2 / Lemma 4.3
在这个精确定义下的形式。

此前 `sharp_bound` / `bound_certificate` / `sdp_le` 都写成「对任意分解 `X = u uᵀ`
可行点」的形式；本文件用 `Matrix.PosSemidef` 的 Gram 分解（C⋆-代数的
`0 ≤ X ↔ ∃ B, X = BᴴB`）把两者等价起来，从而得到以 `sSup` 定义的
`SDP(Q)` 的陈述。

`sdp Q = sSup {v | ∃ X, Elliptope X ∧ v = ⟨Q, X⟩}`。
-/
import SDPFormal.Curvature.BoundCertificate
import SDPFormal.Frames.FourThreeSDP
import SDPFormal.Frames.FourThreeUnique
import SDPFormal.Rank.RankThreshold
import SDPFormal.Rank.RankEqBranch

/-!
Module `SDPFormal.Curvature.SdpValue`: Optimal value of the elliptope SDP.

See `SDPFormal/Curvature/README.md` for the group layout.
-/

open scoped MatrixOrder
open Finset
namespace SDPFormal
variable {n k m : ℕ}

/-- 椭圆体松弛的最优值。 -/
noncomputable def sdp (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {v : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ, Elliptope X ∧ v = frobSq Q X}

/-- PSD ⟹ 二次型非负。 -/
theorem quad_nonneg {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (v : Fin n → ℝ) : 0 ≤ ∑ i, ∑ j, v i * Q i j * v j := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ).2 v
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h

/-- 每个 PSD 矩阵都是 Gram 矩阵（`X = u uᵀ`）。 -/
theorem psd_gram {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) :
    ∃ u : Fin n → Fin n → ℝ, X = gram u := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  refine ⟨fun i j => B j i, ?_⟩
  ext i j
  rw [hB]
  simp [gram, Matrix.mul_apply]

/-- **Theorem 2.2（乘性形式，精确 SDP）**：
`SDP(Q) ≤ k/(k−1)·(F_Q(Y) + nτ/2)`。 -/
theorem curvature_certificate (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (y : Fin n → Fin k → ℝ) (hy : UnitRows y) (τ : ℝ) (hτ : 0 ≤ τ)
    (hk : 2 ≤ k) (hc : TauConcave Q y τ) :
    sdp Q ≤ (k : ℝ) / ((k : ℝ) - 1) * (Fval Q y + (n : ℝ) * τ / 2) := by
  apply csSup_le
  · exact ⟨frobSq Q (gram y), gram y, gram_elliptope y hy, rfl⟩
  · rintro v ⟨X, hX, rfl⟩
    obtain ⟨u, rfl⟩ := psd_gram hX.1
    have hu : UnitRows u := by
      intro i
      simpa [gram, pow_two] using hX.2 i
    exact bound_certificate Q (quad_nonneg hQ) y hy τ hτ hk hc u hu

/-- **Theorem 2.2（加性形式，精确 SDP）**：
`F_Q(Y) ≥ (1 − 1/k)·SDP(Q) − nτ/2`。 -/
theorem curvature_bound (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (y : Fin n → Fin k → ℝ) (hy : UnitRows y) (τ : ℝ) (hτ : 0 ≤ τ)
    (hk : 2 ≤ k) (hc : TauConcave Q y τ) :
    ((k : ℝ) - 1) / k * sdp Q - (n : ℝ) * τ / 2 ≤ Fval Q y := by
  have h := curvature_certificate Q hQ y hy τ hτ hk hc
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  field_simp [hkm1.ne', hkpos.ne'] at h ⊢
  nlinarith

/-! ### Lemma 4.3：`SDP(Q_a) = a n` -/

/-- **等号桥接**：若 `F_Q(y)` 是全部椭球可行点上 `⟨Q,X⟩` 的上界，
则 `SDP(Q) = F_Q(y)`。这是 Theorem 3.1 两分支共同的收尾步骤：
分支定理只给出 `SDP(Q) ≤ F_Q(Y)`，这里补上 `F_Q(Y) ≤ SDP(Q)`。 -/
theorem sdp_eq_of_upper (Q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ)
    (hy : UnitRows y)
    (hupper : ∀ X : Matrix (Fin n) (Fin n) ℝ, Elliptope X → frobSq Q X ≤ Fval Q y) :
    sdp Q = Fval Q y := by
  apply le_antisymm
  · refine csSup_le ⟨frobSq Q (gram y), gram y, gram_elliptope y hy, rfl⟩ ?_
    rintro v ⟨X, hX, rfl⟩
    exact hupper X hX
  · have hbdd : BddAbove {v : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ,
        Elliptope X ∧ v = frobSq Q X} :=
      ⟨Fval Q y, by rintro v ⟨X, hX, rfl⟩; exact hupper X hX⟩
    have hmem : Fval Q y ∈ {v : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ,
        Elliptope X ∧ v = frobSq Q X} :=
      ⟨gram y, gram_elliptope y hy, rfl⟩
    exact le_csSup hbdd hmem

theorem sdp_Qa (y : Fin n → Fin k → ℝ) (hfr : Frame y) (a : ℝ) (ha : 1 ≤ a)
    (hk : 0 < k) (hn : 0 < n) : sdp (Qa y a) = a * (n : ℝ) := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨frobSq (Qa y a) (allOnes n), allOnes n, allOnes_elliptope n, rfl⟩
    · rintro v ⟨X, hX, rfl⟩
      exact sdp_le y hfr a ha hk hn X hX
  · have hbdd : BddAbove {v : ℝ |
        ∃ X : Matrix (Fin n) (Fin n) ℝ, Elliptope X ∧ v = frobSq (Qa y a) X} := by
      refine ⟨a * (n : ℝ), ?_⟩
      rintro v ⟨X, hX, rfl⟩
      exact sdp_le y hfr a ha hk hn X hX
    have hmem : a * (n : ℝ) ∈ {v : ℝ |
        ∃ X : Matrix (Fin n) (Fin n) ℝ, Elliptope X ∧ v = frobSq (Qa y a) X} := by
      refine ⟨allOnes n, allOnes_elliptope n, ?_⟩
      exact (frobSq_Qa_allOnes y hfr a hn).symm
    exact le_csSup hbdd hmem

/-- **Lemma 4.3**：`OPT(Q_a) = SDP(Q_a) = a n`，且 `eeᵀ` 唯一。 -/
theorem Qa_optima (y : Fin n → Fin k → ℝ) (hfr : Frame y) (a : ℝ) (ha : 1 < a)
    (hk : 0 < k) (hn : 0 < n) :
    Fval (Qa y a) y = (n : ℝ) ∧ sdp (Qa y a) = a * (n : ℝ) ∧
    (∀ U : Fin n → Fin k → ℝ, UnitRows U → Fval (Qa y a) U ≤ a * (n : ℝ)) ∧
    (∃ U : Fin n → Fin k → ℝ, UnitRows U ∧ Fval (Qa y a) U = a * (n : ℝ)) ∧
    (∀ X, Elliptope X → frobSq (Qa y a) X = a * (n : ℝ) → X = allOnes n) := by
  have ha1 : 1 ≤ a := by linarith
  exact ⟨Fval_Qa y hfr a hk hn,
    sdp_Qa y hfr a ha1 hk hn,
    fun U hU => opt_le y hfr a ha1 hk hn U hU,
    opt_attained y hfr a hk hn,
    fun X hX hv => sdp_unique y hfr a ha hk hn X hX hv⟩

/-! ### Corollary 2.3：`OPT(Q) ≤ SDP(Q) ≤ k/(k−1)(F_Q(Y) + nτ̄/2)` -/

/-- 二元向量的外积矩阵 `x xᵀ`。 -/
noncomputable def outer (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => x i * x j

/-- `x ∈ {−1,1}ⁿ`。 -/
def Sign (x : Fin n → ℝ) : Prop := ∀ i, x i = 1 ∨ x i = -1

/-- `x ∈ {±1}ⁿ ⟹ x xᵀ` 是椭圆体可行点。 -/
theorem outer_elliptope (x : Fin n → ℝ) (hx : Sign x) : Elliptope (outer x) := by
  constructor
  · let u : Fin n → Fin 1 → ℝ := fun i _ => x i
    have hu : UnitRows u := by
      intro i
      simp only [u, Fin.sum_univ_one]
      rcases hx i with h | h <;> rw [h] <;> norm_num
    have hpsd := gram_posSemidef u hu
    have heq : gram u = outer x := by
      ext i j
      rw [show gram u i j = ∑ p : Fin 1, u i p * u j p from rfl]
      rw [Fin.sum_univ_one]
      rfl
    rw [← heq]
    exact hpsd
  · intro i
    simp only [outer]
    rcases hx i with h | h <;> rw [h] <;> norm_num

theorem frobSq_outer (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    frobSq Q (outer x) = ∑ i, ∑ j, Q i j * x i * x j := by
  simp only [frobSq, outer]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **`OPT(Q) ≤ SDP(Q)`**（逐二元向量表述）。 -/
theorem opt_le_sdp (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (y : Fin n → Fin k → ℝ) (hy : UnitRows y) (τ : ℝ) (hτ : 0 ≤ τ)
    (hk : 2 ≤ k) (hc : TauConcave Q y τ) (x : Fin n → ℝ) (hx : Sign x) :
    (∑ i, ∑ j, Q i j * x i * x j) ≤ sdp Q := by
  classical
  have hbdd : BddAbove {v : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ,
      Elliptope X ∧ v = frobSq Q X} := by
    refine ⟨(k : ℝ) / ((k : ℝ) - 1) * (Fval Q y + (n : ℝ) * τ / 2), ?_⟩
    rintro v ⟨X, hX, rfl⟩
    obtain ⟨u, rfl⟩ := psd_gram hX.1
    have hu : UnitRows u := by
      intro i
      simpa [gram, pow_two] using hX.2 i
    exact bound_certificate Q (quad_nonneg hQ) y hy τ hτ hk hc u hu
  have hmem : frobSq Q (outer x) ∈
      {v : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ, Elliptope X ∧ v = frobSq Q X} :=
    ⟨outer x, outer_elliptope x hx, rfl⟩
  rw [← frobSq_outer Q x]
  change frobSq Q (outer x) ≤
    sSup {v : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ, Elliptope X ∧ v = frobSq Q X}
  exact le_csSup hbdd hmem

/-- **Corollary 2.3**：可计算上界证书。 -/
theorem corollary23 (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (y : Fin n → Fin k → ℝ) (hy : UnitRows y) (τ : ℝ) (hτ : 0 ≤ τ)
    (hk : 2 ≤ k) (hc : TauConcave Q y τ) :
    (∀ x : Fin n → ℝ, Sign x →
      (∑ i, ∑ j, Q i j * x i * x j) ≤ sdp Q) ∧
    sdp Q ≤ (k : ℝ) / ((k : ℝ) - 1) * (Fval Q y + (n : ℝ) * τ / 2) :=
  ⟨fun x hx => opt_le_sdp Q hQ y hy τ hτ hk hc x hx,
   curvature_certificate Q hQ y hy τ hτ hk hc⟩

/-- `TauConcave` 对曲率上界单调。 -/
theorem TauConcave_mono (Q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin k → ℝ)
    (τ τ' : ℝ) (hle : τ ≤ τ') (hc : TauConcave Q y τ) : TauConcave Q y τ' := by
  intro V htan
  have h := hc V htan
  have hn : 0 ≤ ∑ i, ∑ p, (V i p) ^ 2 := by
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ => sq_nonneg _
  have hm : τ / 2 * (∑ i, ∑ p, (V i p) ^ 2)
      ≤ τ' / 2 * (∑ i, ∑ p, (V i p) ^ 2) := by nlinarith
  linarith

/-- **Corollary 2.3（数值误差版本）**：若特征值近似有可证加性误差 `η`，
可把 `τ̂+η` 截断到非负后代入上界。 -/
theorem corollary23_noisy (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (y : Fin n → Fin k → ℝ) (hy : UnitRows y) (hk : 2 ≤ k)
    (τ : ℝ) (hτ : 0 ≤ τ) (hc : TauConcave Q y τ) (τhat η : ℝ)
    (herr : τ ≤ max (τhat + η) 0) :
    sdp Q ≤ (k : ℝ) / ((k : ℝ) - 1) *
      (Fval Q y + (n : ℝ) * max (τhat + η) 0 / 2) := by
  exact curvature_certificate Q hQ y hy (max (τhat + η) 0)
    (le_max_right _ _) hk (TauConcave_mono Q y τ (max (τhat + η) 0) herr hc)

/-! ### Theorem 3.1：等号形式

论文结论是 `F_Q(Y) = SDP(Q)`。两个分支定理只证了 `SDP(Q) ≤ F_Q(Y)`
（即 `F_Q(Y)` 是 SDP 的上界）；下面用 `gram y` 的可行性补上反向，
得到完整等号。 -/

/-- **Theorem 3.1（`rank(Y)<k` 分支，等号形式）**。 -/
theorem cost_rank_threshold_rank_lt_eq (Q : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → Fin k → ℝ) (hy : UnitRows y)
    (hconc : TauConcave Q y 0)
    (z : Fin k → ℝ) (hz : z ≠ 0) (hYz : ∀ i, ∑ p, y i p * z p = 0) :
    sdp Q = Fval Q y := by
  refine sdp_eq_of_upper Q y hy ?_
  intro X hX
  obtain ⟨u, rfl⟩ := psd_gram hX.1
  have hu : UnitRows u := by
    intro i
    simpa [gram, pow_two] using hX.2 i
  simpa [frobSq, gram] using cost_rank_threshold_rank_lt Q y hconc z hz hYz u hu

/-- **Theorem 3.1（`rank(Y)=k` 分支，等号形式）**。 -/
theorem cost_rank_threshold_rank_eq_eq (Q : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → Fin k → ℝ) (hy : UnitRows y) (d : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hQsym : ∀ i j, Q i j = Q j i)
    (hstat : ∀ i p, ∑ j, Q i j * y j p = d i * y i p)
    (hspan : ∀ u : Fin n → ℝ, ∃ c : Fin k → ℝ,
      ∀ i, ∑ j, Q i j * u j = d i * ∑ p, c p * y i p)
    (hdeq : ∀ i, d i = dval Q y i) :
    sdp Q = Fval Q y := by
  refine sdp_eq_of_upper Q y hy ?_
  intro X hX
  obtain ⟨u, rfl⟩ := psd_gram hX.1
  have hu : UnitRows u := by
    intro i
    simpa [gram, pow_two] using hX.2 i
  simpa [frobSq, gram] using
    cost_rank_threshold_rank_eq Q y d hd hQsym hstat hspan hdeq u hu

end SDPFormal
