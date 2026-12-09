/-
**Theorem 4.5 的最终装配**：切空间的显式正交分解
```
V = W + Z,   W = cField b + aField As + rField Ks,   Z = V − W
```
其中 `b, As, Ks` 由矩映射 `Σ(V)`、`M(V) = Mmom y V` 显式反解，使得
`Σ(Z) = 0`、`M(Z) = 0`。由此
```
Z ⊥ C, R, A    （Theorem45Final.lean）
𝓛 Z = − Z      （Lop_Z）
𝓛 W = lamC·c + lamA·a   （Lop_Pb / Lop_PAy_of_fourth / Lop_skew）
```
进而得到**无条件的二次型恒等式**
```
⟨V,𝓛V⟩ = lamC·‖c‖² + lamA·‖a‖² − ‖Z‖²
```
这就是 Prop 4.4 的完整谱内容，并直接给出 Theorem 4.5 所需的一切。

本文件不引入任何新假设，也不使用占位符。
-/
import SDPFormal.Curvature.SdpValue
import SDPFormal.Spectrum.Theorem45Final

/-!
Module `SDPFormal.Spectrum.Theorem45Complete`: Final assembly of Theorem 4.5.

See `SDPFormal/Spectrum/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
variable {n k : ℕ}

/-! ### 两个特征值（半 Hessian 的特征值；Hessian 为 2 倍） -/

noncomputable def lamC (a : ℝ) (k : ℕ) : ℝ := a * ((k : ℝ) - 1) / (k : ℝ) - 1
noncomputable def lamA (k : ℕ) : ℝ := (k : ℝ) / ((k : ℝ) + 2) - 1

/-- 论文 Theorem 4.5(3) 的扰动成本参数 `a = k/(k−1)·(1+τ/2)`。 -/
noncomputable def tauCost (k : ℕ) (τ : ℝ) : ℝ :=
  (k : ℝ) / ((k : ℝ) - 1) * (1 + τ / 2)

/-! ### 矩矩阵的对称 / 反对称部分 -/

noncomputable def sdpSymPart (M : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ := fun p q => (M p q + M q p) / 2

noncomputable def sdpSkewPart (M : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ := fun p q => (M p q - M q p) / 2

theorem sdpSymPart_sym (M : Matrix (Fin k) (Fin k) ℝ) (p q : Fin k) :
    sdpSymPart M p q = sdpSymPart M q p := by
  simp only [sdpSymPart]
  ring

theorem sdpSkewPart_skew (M : Matrix (Fin k) (Fin k) ℝ) (p q : Fin k) :
    sdpSkewPart M q p = - sdpSkewPart M p q := by
  simp only [sdpSkewPart]
  ring

theorem sdpSymPart_add_sdpSkewPart (M : Matrix (Fin k) (Fin k) ℝ) (p q : Fin k) :
    sdpSymPart M p q + sdpSkewPart M p q = M p q := by
  simp only [sdpSymPart, sdpSkewPart]
  ring

theorem sdpSymPart_diag (M : Matrix (Fin k) (Fin k) ℝ) (p : Fin k) :
    sdpSymPart M p p = M p p := by
  simp only [sdpSymPart]
  ring

/-! ### 显式分解的对象 -/

/-- `b = (n − n/k)⁻¹ · Σ(V)`，使 `Σ(cField b) = Σ(V)`。 -/
noncomputable def decB {n k : ℕ} (_y : Fin n → Fin k → ℝ) (V : Fin n → Fin k → ℝ) :
    Fin k → ℝ := fun p => ((n : ℝ) - (n : ℝ) / (k : ℝ))⁻¹ * Sig V p

/-- `As = (k+2)·sym(M)`，使 `M(aField As) = sym(M)`。 -/
noncomputable def decAs {n k : ℕ} (y : Fin n → Fin k → ℝ) (V : Fin n → Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun p q => ((k : ℝ) + 2) * sdpSymPart (Mmom y V) p q

/-- `Ks = k·skew(M)`，使 `M(rField Ks) = skew(M)`。 -/
noncomputable def decKs {n k : ℕ} (y : Fin n → Fin k → ℝ) (V : Fin n → Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun p q => (k : ℝ) * sdpSkewPart (Mmom y V) p q

/-- `W`：V 在 `C ⊕ R ⊕ A` 上的分量。 -/
noncomputable def decW {n k : ℕ} (y : Fin n → Fin k → ℝ) (V : Fin n → Fin k → ℝ) :
    Fin n → Fin k → ℝ :=
  cField y (decB y V) + aField y (decAs y V) + rField y (decKs y V)

/-- `Z`：正交余分量。 -/
noncomputable def decZ {n k : ℕ} (y : Fin n → Fin k → ℝ) (V : Fin n → Fin k → ℝ) :
    Fin n → Fin k → ℝ := V - decW y V

theorem dec_add_eq {n k : ℕ} (y : Fin n → Fin k → ℝ) (V : Fin n → Fin k → ℝ) :
    decW y V + decZ y V = V := by
  funext i p
  simp only [decZ, Pi.add_apply, Pi.sub_apply]
  ring

theorem decW_apply {n k : ℕ} (y : Fin n → Fin k → ℝ) (V : Fin n → Fin k → ℝ) :
    decW y V = (cField y (decB y V) + aField y (decAs y V)) + rField y (decKs y V) := rfl

/-! ### 系数与除法恒等式 -/

theorem decCoeff_ne_zero {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    (n : ℝ) - (n : ℝ) / (k : ℝ) ≠ 0 := by
  have hk0 : 0 < k := by omega
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hk1R : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have he : (n : ℝ) - (n : ℝ) / (k : ℝ) = (n : ℝ) * ((k : ℝ) - 1) / (k : ℝ) := by
    field_simp [hkR]
  rw [he]
  exact ne_of_gt (div_pos (mul_pos hnR (by linarith)) (by exact_mod_cast hk0))

theorem decB_spec {n k : ℕ} (y : Fin n → Fin k → ℝ) (V : Fin n → Fin k → ℝ)
    (hn : 0 < n) (hk : 2 ≤ k) (p : Fin k) :
    ((n : ℝ) - (n : ℝ) / (k : ℝ)) * decB y V p = Sig V p := by
  have h := decCoeff_ne_zero hn hk
  simp only [decB]
  rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

theorem decAs_sym {n k : ℕ} (y : Fin n → Fin k → ℝ) (V : Fin n → Fin k → ℝ) (p q : Fin k) :
    decAs y V p q = decAs y V q p := by
  simp only [decAs]
  exact congrArg (fun t => ((k : ℝ) + 2) * t) (sdpSymPart_sym (Mmom y V) p q)

theorem decKs_skew {n k : ℕ} (y : Fin n → Fin k → ℝ) (V : Fin n → Fin k → ℝ) (p q : Fin k) :
    decKs y V q p = - decKs y V p q := by
  simp only [decKs]
  rw [sdpSkewPart_skew (Mmom y V) p q]
  ring

theorem decAs_div {n k : ℕ} (y : Fin n → Fin k → ℝ) (V : Fin n → Fin k → ℝ)
    (hk2 : ((k : ℝ) + 2) ≠ 0) (p q : Fin k) :
    decAs y V p q / ((k : ℝ) + 2) = sdpSymPart (Mmom y V) p q := by
  simp only [decAs]
  rw [show ((k : ℝ) + 2) * sdpSymPart (Mmom y V) p q / ((k : ℝ) + 2)
        = sdpSymPart (Mmom y V) p q * (((k : ℝ) + 2) / ((k : ℝ) + 2)) by ring]
  rw [div_self hk2, mul_one]

theorem decKs_div {n k : ℕ} (y : Fin n → Fin k → ℝ) (V : Fin n → Fin k → ℝ)
    (hkR : (k : ℝ) ≠ 0) (p q : Fin k) :
    decKs y V p q / (k : ℝ) = sdpSkewPart (Mmom y V) p q := by
  simp only [decKs]
  rw [show (k : ℝ) * sdpSkewPart (Mmom y V) p q / (k : ℝ)
        = sdpSkewPart (Mmom y V) p q * ((k : ℝ) / (k : ℝ)) by ring]
  rw [div_self hkR, mul_one]

/-! ### 矩映射：W 与 V 同矩，Z 的矩为零 -/

theorem tr_Mmom_eq_zero {n k : ℕ} (y : Fin n → Fin k → ℝ) (V : Fin n → Fin k → ℝ)
    (htan : IsTangent y V) : ∑ p : Fin k, Mmom y V p p = 0 := by
  simp only [Mmom]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hz : ∀ i : Fin n, (∑ p : Fin k, V i p * y i p) = 0 := by
    intro i
    rw [show (∑ p : Fin k, V i p * y i p) = ∑ p, y i p * V i p from
          Finset.sum_congr rfl fun p _ => by ring]
    exact htan i
  simp only [hz, Finset.sum_const_zero, mul_zero]

theorem decAs_tr {n k : ℕ} (y : Fin n → Fin k → ℝ) (V : Fin n → Fin k → ℝ)
    (htan : IsTangent y V) : ∑ p : Fin k, decAs y V p p = 0 := by
  calc
    ∑ p : Fin k, decAs y V p p = ((k : ℝ) + 2) * ∑ p : Fin k, Mmom y V p p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [decAs, sdpSymPart_diag]
    _ = 0 := by rw [tr_Mmom_eq_zero y V htan, mul_zero]

theorem Sig_decW {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (V : Fin n → Fin k → ℝ) (hn : 0 < n) (hk : 2 ≤ k) :
    Sig (decW y V) = Sig V := by
  classical
  rw [decW_apply, Sig_add, Sig_add]
  funext p
  simp only [Pi.add_apply]
  rw [Sig_cField y hfr (decB y V) p,
      Sig_aField y hfr h3 (decAs y V) p,
      Sig_rField y hfr (decKs y V) p]
  simp only [add_zero]
  exact decB_spec y V hn hk p

theorem Mmom_decW {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (V : Fin n → Fin k → ℝ) (hn : 0 < n) (hk : 2 ≤ k) (htan : IsTangent y V) :
    Mmom y (decW y V) = Mmom y V := by
  classical
  have hk0 : 0 < k := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hk2R : ((k : ℝ) + 2) ≠ 0 := by positivity
  have htrAs : ∑ p : Fin k, decAs y V p p = 0 := decAs_tr y V htan
  funext p q
  rw [decW_apply, Mmom_add, Mmom_add]
  simp only [Pi.add_apply, Matrix.add_apply]
  have h0 : Mmom y (cField y (decB y V)) p q = 0 := by
    rw [Mmom_cField y hfr h3 (decB y V) hnR]
    rfl
  have hA : Mmom y (aField y (decAs y V)) p q = sdpSymPart (Mmom y V) p q := by
    rw [Mmom_aField y hfr h3 h4m (decAs y V) (decAs_sym y V) htrAs p q hnR hkR hk2R]
    exact decAs_div y V hk2R p q
  have hR : Mmom y (rField y (decKs y V)) p q = sdpSkewPart (Mmom y V) p q := by
    rw [Mmom_rField y hfr (decKs y V) p q hnR hkR]
    exact decKs_div y V hkR p q
  rw [h0, hA, hR]
  simpa only [Matrix.zero_apply, zero_add] using
    (sdpSymPart_add_sdpSkewPart (Mmom y V) p q)

theorem Sig_decZ {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (V : Fin n → Fin k → ℝ) (hn : 0 < n) (hk : 2 ≤ k) :
    Sig (decZ y V) = 0 := by
  rw [show decZ y V = V - decW y V from rfl, Sig_sub]
  rw [Sig_decW y hfr h3 V hn hk]
  simp

theorem Mmom_decZ {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (V : Fin n → Fin k → ℝ) (hn : 0 < n) (hk : 2 ≤ k) (htan : IsTangent y V) :
    Mmom y (decZ y V) = 0 := by
  rw [show decZ y V = V - decW y V from rfl, Mmom_sub]
  rw [Mmom_decW y hfr h3 h4m V hn hk htan]
  simp

/-! ### 切向性 -/

/-- `yᵢ ⊥ Pᵢu`（单位行）。 -/
theorem tangent_Proj {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y) (i : Fin n)
    (u : Fin k → ℝ) : ∑ p : Fin k, y i p * (∑ q, Proj y i p q * u q) = 0 := by
  rw [show (∑ p : Fin k, y i p * (∑ q, Proj y i p q * u q))
        = ipVec (y i) (fun p => ∑ q, Proj y i p q * u q) from rfl]
  rw [proj_dot_right y i (y i) u]
  have hunit : ipVec (y i) (y i) = 1 := by
    simpa [ipVec, pow_two] using hfr.unit i
  rw [hunit]
  ring

theorem tangent_cField {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (b : Fin k → ℝ) (i : Fin n) : ∑ p : Fin k, y i p * cField y b i p = 0 := by
  simpa only [cField] using tangent_Proj y hfr i b

theorem tangent_aField {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (A : Matrix (Fin k) (Fin k) ℝ) (i : Fin n) :
    ∑ p : Fin k, y i p * aField y A i p = 0 := by
  simpa only [aField] using tangent_Proj y hfr i (fun q => ∑ r, A q r * y i r)

theorem tangent_rField {n k : ℕ} (y : Fin n → Fin k → ℝ)
    (K : Matrix (Fin k) (Fin k) ℝ) (hK : ∀ p q, K q p = - K p q) (i : Fin n) :
    ∑ p : Fin k, y i p * rField y K i p = 0 := by
  rw [show (∑ p : Fin k, y i p * rField y K i p) = ipVec (y i) (rField y K i) from rfl]
  exact skew_ipVec_zero y K hK i

theorem tangent_decW {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (V : Fin n → Fin k → ℝ) : IsTangent y (decW y V) := by
  intro i
  rw [decW_apply]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [tangent_cField y hfr (decB y V) i,
      tangent_aField y hfr (decAs y V) i,
      tangent_rField y (decKs y V) (decKs_skew y V) i]
  ring

theorem tangent_decZ {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (V : Fin n → Fin k → ℝ) (htan : IsTangent y V) : IsTangent y (decZ y V) := by
  intro i
  rw [show decZ y V = V - decW y V from rfl]
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [htan i, tangent_decW y hfr V i, sub_zero]

/-! ### 正交性与 𝓛 在两个分量上的作用 -/

theorem decZ_orth_cField {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (V : Fin n → Fin k → ℝ)
    (hn : 0 < n) (hk : 2 ≤ k) (htan : IsTangent y V) (b : Fin k → ℝ) :
    ipField (decZ y V) (cField y b) = 0 :=
  ipField_cField_zero y (decZ y V) (tangent_decZ y hfr V htan)
    (Sig_decZ y hfr h3 V hn hk) b

theorem decZ_orth_rField {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (V : Fin n → Fin k → ℝ) (hn : 0 < n) (hk : 2 ≤ k) (htan : IsTangent y V)
    (K : Matrix (Fin k) (Fin k) ℝ) : ipField (decZ y V) (rField y K) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  exact ipField_rField_zero y (decZ y V) (Mmom_decZ y hfr h3 h4m V hn hk htan) hnR K

theorem decZ_orth_aField {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (V : Fin n → Fin k → ℝ) (hn : 0 < n) (hk : 2 ≤ k) (htan : IsTangent y V)
    (A : Matrix (Fin k) (Fin k) ℝ) : ipField (decZ y V) (aField y A) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  exact ipField_aField_zero y (decZ y V) (tangent_decZ y hfr V htan)
    (Mmom_decZ y hfr h3 h4m V hn hk htan) hnR A

theorem decZ_orth_decW {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (V : Fin n → Fin k → ℝ) (hn : 0 < n) (hk : 2 ≤ k) (htan : IsTangent y V) :
    ipField (decZ y V) (decW y V) = 0 := by
  rw [decW_apply, ipField_add_right, ipField_add_right]
  rw [decZ_orth_cField y hfr h3 V hn hk htan (decB y V),
      decZ_orth_aField y hfr h3 h4m V hn hk htan (decAs y V),
      decZ_orth_rField y hfr h3 h4m V hn hk htan (decKs y V)]
  ring

theorem decW_orth_decZ {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (V : Fin n → Fin k → ℝ) (hn : 0 < n) (hk : 2 ≤ k) (htan : IsTangent y V) :
    ipField (decW y V) (decZ y V) = 0 := by
  rw [ipField_comm]
  exact decZ_orth_decW y hfr h3 h4m V hn hk htan

/-- **`𝓛` 在 Z 上等于 `−I`（Prop 4.4 的 Z 特征值）**。 -/
theorem Lop_decZ {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (V : Fin n → Fin k → ℝ) (a : ℝ) (hn : 0 < n) (hk : 2 ≤ k)
    (ha0 : a ≠ 0) (htan : IsTangent y V) :
    Lop y (decZ y V) a = -(decZ y V) := by
  have hk0 : 0 < k := by omega
  funext i
  exact Lop_Z y hfr h3 h4m (decZ y V) a ha0 hk0 hn
    (tangent_decZ y hfr V htan)
    (decZ_orth_cField y hfr h3 V hn hk htan)
    (fun A _ => decZ_orth_rField y hfr h3 h4m V hn hk htan A)
    (fun A _ _ => decZ_orth_aField y hfr h3 h4m V hn hk htan A) i

/-- **`𝓛` 在 W 上的作用**：`𝓛W = lamC·c + lamA·a`（r 分量被零化）。 -/
theorem Lop_decW {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (V : Fin n → Fin k → ℝ) (a : ℝ) (hn : 0 < n) (hk : 2 ≤ k) (htan : IsTangent y V) :
    Lop y (decW y V) a =
      lamC a k • cField y (decB y V) + lamA k • aField y (decAs y V) := by
  have hk0 : 0 < k := by omega
  funext i p
  rw [decW_apply]
  rw [Lop_add y (cField y (decB y V) + aField y (decAs y V)) (rField y (decKs y V)) a]
  rw [Lop_add y (cField y (decB y V)) (aField y (decAs y V)) a]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e1 : Lop y (cField y (decB y V)) a i p = lamC a k * cField y (decB y V) i p := by
    change Lop y (fun i p => ∑ q, Proj y i p q * decB y V q) a i p
      = (a * ((k : ℝ) - 1) / (k : ℝ) - 1) * (∑ q, Proj y i p q * decB y V q)
    exact Lop_Pb y hfr h3 (decB y V) a hk0 hn i p
  have e2 : Lop y (aField y (decAs y V)) a i p = lamA k * aField y (decAs y V) i p := by
    change Lop y (fun i p => ∑ q, Proj y i p q * (∑ r, decAs y V q r * y i r)) a i p
      = ((k : ℝ) / ((k : ℝ) + 2) - 1)
        * (∑ q, Proj y i p q * (∑ r, decAs y V q r * y i r))
    exact Lop_PAy_of_fourth y hfr h3 h4m (decAs y V) (decAs_sym y V)
      (decAs_tr y V htan) a hk0 hn i p
  have e3 : Lop y (rField y (decKs y V)) a i p = 0 := by
    change Lop y (fun i p => ∑ q, decKs y V p q * y i q) a i p = 0
    exact Lop_skew y hfr (decKs y V) (decKs_skew y V) a hk0 hn i p
  rw [e1, e2, e3]
  ring

/-! ### 无条件二次型恒等式 -/

/-- C、R、A 两两正交的六条交叉项。 -/
private theorem dec_cross_zeros {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (V : Fin n → Fin k → ℝ) (htan : IsTangent y V) :
    (ipField (cField y (decB y V)) (aField y (decAs y V)) = 0) ∧
    (ipField (aField y (decAs y V)) (cField y (decB y V)) = 0) ∧
    (ipField (cField y (decB y V)) (rField y (decKs y V)) = 0) ∧
    (ipField (rField y (decKs y V)) (cField y (decB y V)) = 0) ∧
    (ipField (rField y (decKs y V)) (aField y (decAs y V)) = 0) ∧
    (ipField (aField y (decAs y V)) (rField y (decKs y V)) = 0) := by
  have hCA : ipField (cField y (decB y V)) (aField y (decAs y V)) = 0 :=
    C_orth_A y hfr h3 (decB y V) (decAs y V) (decAs_sym y V) (decAs_tr y V htan)
  have hCR : ipField (cField y (decB y V)) (rField y (decKs y V)) = 0 :=
    C_orth_R y hfr (decB y V) (decKs y V) (decKs_skew y V)
  have hRA : ipField (rField y (decKs y V)) (aField y (decAs y V)) = 0 :=
    R_orth_A y hfr (decKs y V) (decAs y V) (decKs_skew y V) (decAs_sym y V)
  refine ⟨hCA, ?_, hCR, ?_, hRA, ?_⟩ <;> (rw [ipField_comm]; assumption)

/-- **`⟨W,𝓛W⟩ = lamC·‖c‖² + lamA·‖a‖²`**。 -/
theorem Lop_quad_decW_eq {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (V : Fin n → Fin k → ℝ) (a : ℝ) (hn : 0 < n) (hk : 2 ≤ k) (htan : IsTangent y V) :
    ipField (decW y V) (Lop y (decW y V) a)
      = lamC a k * ipField (cField y (decB y V)) (cField y (decB y V))
        + lamA k * ipField (aField y (decAs y V)) (aField y (decAs y V)) := by
  rcases dec_cross_zeros y hfr h3 V htan with ⟨hCA, hAC, hCR, hRC, hRA, hAR⟩
  have hWc : ipField (decW y V) (cField y (decB y V))
      = ipField (cField y (decB y V)) (cField y (decB y V)) := by
    rw [decW_apply, ipField_add_left, ipField_add_left, hAC, hRC]
    ring
  have hWa : ipField (decW y V) (aField y (decAs y V))
      = ipField (aField y (decAs y V)) (aField y (decAs y V)) := by
    rw [decW_apply, ipField_add_left, ipField_add_left, hCA, hRA]
    ring
  rw [Lop_decW y hfr h3 h4m V a hn hk htan]
  rw [ipField_add_right, ipField_smul_right, ipField_smul_right, hWc, hWa]

/-- **勾股定理**：`‖V‖² = ‖c‖² + ‖a‖² + ‖r‖² + ‖Z‖²`。 -/
theorem ipField_dec_decomposition {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (V : Fin n → Fin k → ℝ) (hn : 0 < n) (hk : 2 ≤ k) (htan : IsTangent y V) :
    ipField V V = ipField (cField y (decB y V)) (cField y (decB y V))
      + ipField (aField y (decAs y V)) (aField y (decAs y V))
      + ipField (rField y (decKs y V)) (rField y (decKs y V))
      + ipField (decZ y V) (decZ y V) := by
  rcases dec_cross_zeros y hfr h3 V htan with ⟨hCA, hAC, hCR, hRC, hRA, hAR⟩
  have hWW : ipField (decW y V) (decW y V)
      = ipField (cField y (decB y V)) (cField y (decB y V))
        + ipField (aField y (decAs y V)) (aField y (decAs y V))
        + ipField (rField y (decKs y V)) (rField y (decKs y V)) := by
    rw [decW_apply]
    simp only [ipField_add_left, ipField_add_right]
    rw [hCA, hCR, hAC, hAR, hRC, hRA]
    ring
  have hWZ := decW_orth_decZ y hfr h3 h4m V hn hk htan
  have hZW := decZ_orth_decW y hfr h3 h4m V hn hk htan
  calc
    ipField V V = ipField (decW y V + decZ y V) (decW y V + decZ y V) := by
      rw [dec_add_eq y V]
    _ = ipField (decW y V) (decW y V) + ipField (decW y V) (decZ y V)
        + ipField (decZ y V) (decW y V) + ipField (decZ y V) (decZ y V) := by
      simp only [ipField_add_left, ipField_add_right]
      ring
    _ = ipField (decW y V) (decW y V) + ipField (decZ y V) (decZ y V) := by
      rw [hWZ, hZW]
      ring
    _ = ipField (cField y (decB y V)) (cField y (decB y V))
        + ipField (aField y (decAs y V)) (aField y (decAs y V))
        + ipField (rField y (decKs y V)) (rField y (decKs y V))
        + ipField (decZ y V) (decZ y V) := by
      rw [hWW]

/-- **`⟨V,𝓛V⟩` 的无条件谱分解**（Prop 4.4 的完整内容）。 -/
theorem Lop_quad_decomposition {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (V : Fin n → Fin k → ℝ) (a : ℝ) (hn : 0 < n) (hk : 2 ≤ k)
    (ha0 : a ≠ 0) (htan : IsTangent y V) :
    ipField V (Lop y V a)
      = lamC a k * ipField (cField y (decB y V)) (cField y (decB y V))
        + lamA k * ipField (aField y (decAs y V)) (aField y (decAs y V))
        - ipField (decZ y V) (decZ y V) := by
  have hWZ := decW_orth_decZ y hfr h3 h4m V hn hk htan
  have hZW := decZ_orth_decW y hfr h3 h4m V hn hk htan
  have hcrossW : ipField (decW y V) (Lop y (decZ y V) a) = 0 := by
    rw [Lop_decZ y hfr h3 h4m V a hn hk ha0 htan, ipField_neg_right, hWZ]
    norm_num
  have hcrossZ : ipField (decZ y V) (Lop y (decW y V) a) = 0 := by
    rw [Lop_decW y hfr h3 h4m V a hn hk htan]
    rw [ipField_add_right, ipField_smul_right, ipField_smul_right]
    rw [decZ_orth_cField y hfr h3 V hn hk htan (decB y V),
        decZ_orth_aField y hfr h3 h4m V hn hk htan (decAs y V)]
    ring
  have hZZ : ipField (decZ y V) (Lop y (decZ y V) a)
      = - ipField (decZ y V) (decZ y V) := by
    rw [Lop_decZ y hfr h3 h4m V a hn hk ha0 htan, ipField_neg_right]
  calc
    ipField V (Lop y V a)
        = ipField (decW y V + decZ y V) (Lop y (decW y V + decZ y V) a) := by
          rw [dec_add_eq y V]
    _ = ipField (decW y V) (Lop y (decW y V) a)
        + ipField (decW y V) (Lop y (decZ y V) a)
        + ipField (decZ y V) (Lop y (decW y V) a)
        + ipField (decZ y V) (Lop y (decZ y V) a) := by
          rw [Lop_add y (decW y V) (decZ y V) a]
          simp only [ipField_add_left, ipField_add_right]
          ring
    _ = ipField (decW y V) (Lop y (decW y V) a)
        + ipField (decZ y V) (Lop y (decZ y V) a) := by
          rw [hcrossW, hcrossZ]
          ring
    _ = lamC a k * ipField (cField y (decB y V)) (cField y (decB y V))
        + lamA k * ipField (aField y (decAs y V)) (aField y (decAs y V))
        - ipField (decZ y V) (decZ y V) := by
          rw [Lop_quad_decW_eq y hfr h3 h4m V a hn hk htan, hZZ]
          ring

/-! ### Theorem 4.5：无条件半负定性与测地线结论 -/

/-- 两个特征值系数的符号。 -/
theorem lamC_nonpos {n k : ℕ} (a : ℝ) (hn : 0 < n) (hk : 2 ≤ k)
    (ha : a ≤ (k : ℝ) / ((k : ℝ) - 1)) : lamC a k ≤ 0 := by
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hk1R : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  simp only [lamC]
  have hnum : a * ((k : ℝ) - 1) ≤ (k : ℝ) := by
    have h := mul_le_mul_of_nonneg_right ha (le_of_lt hk1R)
    have he : ((k : ℝ) / ((k : ℝ) - 1)) * ((k : ℝ) - 1) = (k : ℝ) := by
      field_simp
    linarith [h, he.le, he.ge]
  have hdiv : a * ((k : ℝ) - 1) / (k : ℝ) ≤ 1 := by
    rw [div_le_one hkR]
    exact hnum
  linarith

theorem lamA_nonpos {k : ℕ} (hk : 2 ≤ k) : lamA k ≤ 0 := by
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  simp only [lamA]
  have h : (k : ℝ) / ((k : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  linarith

/-- **`𝓛` 在整个切空间上半负定**（此前的 `Theorem45_reduced` 把它当假设）。 -/
theorem Lop_nonpos_tangent {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (V : Fin n → Fin k → ℝ) (a : ℝ) (hn : 0 < n) (hk : 2 ≤ k)
    (ha0 : a ≠ 0) (ha : a ≤ (k : ℝ) / ((k : ℝ) - 1)) (htan : IsTangent y V) :
    ipField V (Lop y V a) ≤ 0 := by
  rw [Lop_quad_decomposition y hfr h3 h4m V a hn hk ha0 htan]
  have hC := lamC_nonpos a hn hk ha
  have hA := lamA_nonpos hk
  have hcc : 0 ≤ ipField (cField y (decB y V)) (cField y (decB y V)) :=
    ipField_self_nonneg _
  have haa : 0 ≤ ipField (aField y (decAs y V)) (aField y (decAs y V)) :=
    ipField_self_nonneg _
  have hzz : 0 ≤ ipField (decZ y V) (decZ y V) := ipField_self_nonneg _
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hC hcc,
    mul_nonpos_of_nonpos_of_nonneg hA haa]

/-- **Theorem 4.5（核心结论，无条件）**：`1 < a ≤ k/(k−1)` 时，
在 4-design 框架 `Y` 处，任何单位行切向 `U` 都满足 `F_{Q_a}(U) ≤ F_{Q_a}(Y) = n`。 -/
theorem Theorem45_geodesic {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (hn : 0 < n) (hk : 2 ≤ k) (a : ℝ) (ha1 : 1 < a)
    (ha : a ≤ (k : ℝ) / ((k : ℝ) - 1))
    (U : Fin n → Fin k → ℝ) (hU : UnitRows U) (htan : IsTangent y U) :
    Fval (Qa y a) U ≤ (n : ℝ) := by
  have hk0 : 0 < k := by omega
  have ha0 : a ≠ 0 := by linarith
  have hsub := Fval_Qa_sub_n_pos y a U hn hk0 hU htan
  have hnp := Lop_nonpos_tangent y hfr h3 h4m U a hn hk ha0 ha htan
  linarith

/-! ### Theorem 4.5(1)：模正交轨道的严格负定性 -/

/-- `⟨V,V⟩ = 0 ⟺ V = 0`。 -/
theorem ipField_self_eq_zero {n k : ℕ} (V : Fin n → Fin k → ℝ) :
    ipField V V = 0 ↔ V = 0 := by
  constructor
  · intro h
    unfold ipField ipVec at h
    have hinner : ∀ i : Fin n, (∑ p : Fin k, V i p * V i p) = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg (fun p _ => mul_self_nonneg (V i p)))] at h
      exact fun i => h i (Finset.mem_univ i)
    funext i p
    exact (Finset.sum_mul_self_eq_zero_iff (s := (Finset.univ : Finset (Fin k)))
      (f := fun p => V i p)).mp (by simpa using hinner i) p (Finset.mem_univ p)
  · intro h
    rw [h]
    simp [ipField, ipVec]

theorem lamC_neg {n k : ℕ} (a : ℝ) (hn : 0 < n) (hk : 2 ≤ k)
    (ha : a < (k : ℝ) / ((k : ℝ) - 1)) : lamC a k < 0 := by
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hk1R : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  simp only [lamC]
  have hnum : a * ((k : ℝ) - 1) < (k : ℝ) := by
    have h := mul_lt_mul_of_pos_right ha hk1R
    have he : ((k : ℝ) / ((k : ℝ) - 1)) * ((k : ℝ) - 1) = (k : ℝ) := by
      field_simp
    linarith [h, he.le, he.ge]
  have hdiv : a * ((k : ℝ) - 1) / (k : ℝ) < 1 := by
    rw [div_lt_iff₀ hkR]
    nlinarith
  linarith

theorem lamA_neg {k : ℕ} (hk : 2 ≤ k) : lamA k < 0 := by
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  simp only [lamA]
  have h : (k : ℝ) / ((k : ℝ) + 2) < 1 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < (k : ℝ) + 2)]
    linarith
  linarith

/-- **严格负定**：`1 < a < k/(k−1)` 时，任何不落在正交轨道 `R` 上的切方向
都满足 `⟨V,𝓛V⟩ < 0`。这正是「模 `O(k)` 轨道严格局部极大」的 Hessian 内容。 -/
theorem Theorem45_strict_neg {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (V : Fin n → Fin k → ℝ) (a : ℝ) (hn : 0 < n) (hk : 2 ≤ k)
    (ha1 : 1 < a) (ha : a < (k : ℝ) / ((k : ℝ) - 1))
    (htan : IsTangent y V) (hnot : ¬ SkewOrbit y V) :
    ipField V (Lop y V a) < 0 := by
  have ha0 : a ≠ 0 := by linarith
  rw [Lop_quad_decomposition y hfr h3 h4m V a hn hk ha0 htan]
  have hClt : lamC a k < 0 := lamC_neg a hn hk ha
  have hAlt : lamA k < 0 := lamA_neg hk
  have hcc : 0 ≤ ipField (cField y (decB y V)) (cField y (decB y V)) :=
    ipField_self_nonneg _
  have haa : 0 ≤ ipField (aField y (decAs y V)) (aField y (decAs y V)) :=
    ipField_self_nonneg _
  have hzz : 0 ≤ ipField (decZ y V) (decZ y V) := ipField_self_nonneg _
  have h1 : lamC a k * ipField (cField y (decB y V)) (cField y (decB y V)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt hClt) hcc
  have h2 : lamA k * ipField (aField y (decAs y V)) (aField y (decAs y V)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt hAlt) haa
  have h3' : -ipField (decZ y V) (decZ y V) ≤ 0 := by linarith
  have horbit : ipField (cField y (decB y V)) (cField y (decB y V)) = 0 →
      ipField (aField y (decAs y V)) (aField y (decAs y V)) = 0 →
      ipField (decZ y V) (decZ y V) = 0 → SkewOrbit y V := by
    intro hc0 ha0' hz0
    have hcZ : cField y (decB y V) = 0 := (ipField_self_eq_zero _).mp hc0
    have haZ : aField y (decAs y V) = 0 := (ipField_self_eq_zero _).mp ha0'
    have hzZ : decZ y V = 0 := (ipField_self_eq_zero _).mp hz0
    refine ⟨decKs y V, decKs_skew y V, ?_⟩
    calc
      V = decW y V + decZ y V := (dec_add_eq y V).symm
      _ = (cField y (decB y V) + aField y (decAs y V) + rField y (decKs y V))
          + decZ y V := by rw [decW_apply]
      _ = rField y (decKs y V) := by rw [hcZ, haZ, hzZ]; simp
  by_contra hnlt
  have hge : 0 ≤ lamC a k * ipField (cField y (decB y V)) (cField y (decB y V))
      + lamA k * ipField (aField y (decAs y V)) (aField y (decAs y V))
      - ipField (decZ y V) (decZ y V) := not_lt.mp hnlt
  have he1 : lamC a k * ipField (cField y (decB y V)) (cField y (decB y V)) = 0 := by
    nlinarith
  have he2 : lamA k * ipField (aField y (decAs y V)) (aField y (decAs y V)) = 0 := by
    nlinarith
  have hz0 : ipField (decZ y V) (decZ y V) = 0 := by nlinarith
  have hc0 : ipField (cField y (decB y V)) (cField y (decB y V)) = 0 :=
    (mul_eq_zero.mp he1).resolve_left (ne_of_lt hClt)
  have ha0' : ipField (aField y (decAs y V)) (aField y (decAs y V)) = 0 :=
    (mul_eq_zero.mp he2).resolve_left (ne_of_lt hAlt)
  exact hnot (horbit hc0 ha0' hz0)

/-! ### Theorem 4.5(3)：`λ_max(Hess) = τ` 与曲率界取等 -/

theorem lamC_tauCost {k : ℕ} (hk : 2 ≤ k) (τ : ℝ) : lamC (tauCost k τ) k = τ / 2 := by
  have hk0 : 0 < k := by omega
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hk1R : ((k : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  simp only [lamC, tauCost]
  field_simp [hkR, hk1R]; ring

theorem tauCost_pos {k : ℕ} (hk : 2 ≤ k) (τ : ℝ) (hτ : 0 ≤ τ) : 0 < tauCost k τ := by
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hk1R : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  exact mul_pos (div_pos hkR hk1R) (by linarith : (0 : ℝ) < 1 + τ / 2)

theorem tauCost_ge_one {k : ℕ} (hk : 2 ≤ k) (τ : ℝ) (hτ : 0 ≤ τ) :
    1 ≤ tauCost k τ := by
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hk1R : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hdiv : 1 ≤ (k : ℝ) / ((k : ℝ) - 1) := by
    rw [le_div_iff₀ hk1R]
    linarith
  have hone : 1 ≤ 1 + τ / 2 := by linarith
  have hm := mul_le_mul hdiv hone (by norm_num : (0 : ℝ) ≤ 1)
    (le_of_lt (div_pos hkR hk1R))
  dsimp [tauCost]
  nlinarith

/-- **Rayleigh 上界**：`a = k/(k−1)(1+τ/2)` 时，对所有切方向
`⟨V,𝓛V⟩ ≤ (τ/2)‖V‖²`，即 `λ_max(Hess) ≤ τ`。 -/
theorem Theorem45_rayleigh {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (hn : 0 < n) (hk : 2 ≤ k) (τ : ℝ) (hτ : 0 ≤ τ)
    (V : Fin n → Fin k → ℝ) (htan : IsTangent y V) :
    ipField V (Lop y V (tauCost k τ)) ≤ τ / 2 * ipField V V := by
  have ha0 : tauCost k τ ≠ 0 := ne_of_gt (tauCost_pos hk τ hτ)
  rw [Lop_quad_decomposition y hfr h3 h4m V (tauCost k τ) hn hk ha0 htan]
  rw [ipField_dec_decomposition y hfr h3 h4m V hn hk htan]
  rw [lamC_tauCost hk τ]
  have hT : 0 ≤ τ / 2 := by linarith
  have hA0 := lamA_nonpos hk
  have hcc : 0 ≤ ipField (cField y (decB y V)) (cField y (decB y V)) :=
    ipField_self_nonneg _
  have haa : 0 ≤ ipField (aField y (decAs y V)) (aField y (decAs y V)) :=
    ipField_self_nonneg _
  have hrr : 0 ≤ ipField (rField y (decKs y V)) (rField y (decKs y V)) :=
    ipField_self_nonneg _
  have hzz : 0 ≤ ipField (decZ y V) (decZ y V) := ipField_self_nonneg _
  have h1 : lamA k * ipField (aField y (decAs y V)) (aField y (decAs y V)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hA0 haa
  have h2 : 0 ≤ (τ / 2) * ipField (aField y (decAs y V)) (aField y (decAs y V)) :=
    mul_nonneg hT haa
  have h3' : 0 ≤ (τ / 2) * ipField (rField y (decKs y V)) (rField y (decKs y V)) :=
    mul_nonneg hT hrr
  have h4 : 0 ≤ (τ / 2) * ipField (decZ y V) (decZ y V) := mul_nonneg hT hzz
  have h5 : -ipField (decZ y V) (decZ y V) ≤ 0 := by linarith
  nlinarith

/-- **`λ_max(Hess) = τ`**：上界对所有切方向成立，且在 `C` 方向取到等号。 -/
theorem Theorem45_lambda_max {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (hn : 0 < n) (hk : 2 ≤ k) (τ : ℝ) (hτ : 0 ≤ τ) :
    (∀ V : Fin n → Fin k → ℝ, IsTangent y V →
      ipField V (Lop y V (tauCost k τ)) ≤ τ / 2 * ipField V V) ∧
    (∃ V : Fin n → Fin k → ℝ, IsTangent y V ∧ V ≠ 0 ∧
      ipField V (Lop y V (tauCost k τ)) = τ / 2 * ipField V V) := by
  constructor
  · intro V htan
    exact Theorem45_rayleigh y hfr h3 h4m hn hk τ hτ V htan
  · have hk0 : 0 < k := by omega
    let p0 : Fin k := ⟨0, hk0⟩
    let b : Fin k → ℝ := fun p => if p = p0 then 1 else 0
    let c : Fin n → Fin k → ℝ := cField y b
    have hbne : b ≠ 0 := by
      intro hb
      have hh := congrFun hb p0
      simp [b, p0] at hh
    have hcne : c ≠ 0 := by
      intro hc
      have hzero : cField y (0 : Fin k → ℝ) = 0 := by
        funext i p
        simp [cField]
      have hbc : cField y b = cField y (0 : Fin k → ℝ) := by
        rw [hzero]
        simpa [c] using hc
      exact hbne (cField_injective y hfr hn (by omega) b 0 hbc)
    refine ⟨c, ?_, hcne, ?_⟩
    · intro i
      change (∑ p : Fin k, y i p * cField y b i p) = 0
      exact tangent_cField y hfr b i
    · have hq := Lop_quad_C y hfr h3 b (tauCost k τ) hn hk0
      change ipField c (Lop y c (tauCost k τ)) = τ / 2 * ipField c c
      rw [show ipField c (Lop y c (tauCost k τ))
            = lamC (tauCost k τ) k * ipField c c by
          simpa [c, lamC] using hq]
      rw [lamC_tauCost hk τ]

/-- **Theorem 4.5(3) 的取等公式**：
`F_{Q_a}(Y) = (k−1)/k · SDP(Q_a) − nτ/2`。 -/
theorem Theorem45_value_equality {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (hn : 0 < n) (hk : 2 ≤ k) (τ : ℝ) (hτ : 0 ≤ τ) :
    Fval (Qa y (tauCost k τ)) y
      = ((k : ℝ) - 1) / (k : ℝ) * sdp (Qa y (tauCost k τ)) - (n : ℝ) * τ / 2 := by
  have hk0 : 0 < k := by omega
  have ha1 : 1 ≤ tauCost k τ := tauCost_ge_one hk τ hτ
  have hsdp := sdp_Qa y hfr (tauCost k τ) ha1 hk0 hn
  have hF := Fval_Qa y hfr (tauCost k τ) hk0 hn
  rw [hsdp, hF]
  dsimp [tauCost]
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hkm1 : ((k : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  field_simp [hkR, hkm1]; ring

/-! ### Theorem 4.5(1)：值比与下确界 -/

/-- **目标值比**：`F_{Q_a}(Y)/SDP(Q_a) = 1/a`（同时等于相对 OPT 的比）。 -/
theorem Theorem45_ratio {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (a : ℝ) (hn : 0 < n) (hk : 0 < k) (ha : 1 < a) :
    Fval (Qa y a) y / sdp (Qa y a) = 1 / a := by
  have ha1 : 1 ≤ a := by linarith
  rw [Fval_Qa y hfr a hk hn, sdp_Qa y hfr a ha1 hk hn]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have haR : a ≠ 0 := by linarith
  field_simp [haR, hnR]

/-- **下确界 `(k−1)/k`**：族 `1/a`（`1<a<k/(k−1)`）的下确界恰为 `(k−1)/k`。
第一条给出严格下界（与 Theorem 2.2 的普适界一致），第二条给出任意精度逼近。 -/
theorem Theorem45_infimum {k : ℕ} (hk : 2 ≤ k) :
    (∀ a : ℝ, 1 < a → a < (k : ℝ) / ((k : ℝ) - 1) →
      ((k : ℝ) - 1) / (k : ℝ) < 1 / a) ∧
    (∀ ε : ℝ, 0 < ε → ∃ a : ℝ,
      1 < a ∧ a < (k : ℝ) / ((k : ℝ) - 1) ∧
      1 / a < ((k : ℝ) - 1) / (k : ℝ) + ε) := by
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hk1R : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  constructor
  · intro a ha1 ha2
    have hapos : (0 : ℝ) < a := by linarith
    have hnum : a * ((k : ℝ) - 1) < (k : ℝ) := by
      have h := mul_lt_mul_of_pos_right ha2 hk1R
      have he : ((k : ℝ) / ((k : ℝ) - 1)) * ((k : ℝ) - 1) = (k : ℝ) := by
        field_simp
      linarith [h, he.le, he.ge]
    rw [div_lt_iff₀ hkR]
    have hnum' : (k : ℝ) - 1 < (k : ℝ) / a := by
      rw [lt_div_iff₀ hapos]
      nlinarith
    calc
      (k : ℝ) - 1 < (k : ℝ) / a := hnum'
      _ = (1 / a) * (k : ℝ) := by ring
  · intro ε hε
    let t : ℝ := ((k : ℝ) - 1) / (k : ℝ)
    let δ : ℝ := min (ε / 2) (1 / (2 * (k : ℝ)))
    let a : ℝ := 1 / (t + δ)
    have htpos : 0 < t := by
      dsimp [t]
      exact div_pos hk1R hkR
    have ht1 : 1 - t = 1 / (k : ℝ) := by
      dsimp [t]
      field_simp [hkR.ne']; ring
    have h2k : (k : ℝ) < 2 * (k : ℝ) := by linarith
    have hhalf : 1 / (2 * (k : ℝ)) < 1 - t := by
      rw [ht1]
      exact one_div_lt_one_div_of_lt hkR h2k
    have hδpos : 0 < δ := by
      dsimp [δ]
      exact lt_min (by linarith) (one_div_pos.mpr (by positivity : (0 : ℝ) < 2 * (k : ℝ)))
    have hδle1 : δ ≤ 1 / (2 * (k : ℝ)) := by
      dsimp [δ]
      exact min_le_right _ _
    have hδleε : δ ≤ ε / 2 := by
      dsimp [δ]
      exact min_le_left _ _
    have htdlt : t + δ < 1 := by nlinarith
    have htδpos : 0 < t + δ := by linarith
    have ha_gt1 : 1 < a := by
      dsimp [a]
      rw [lt_div_iff₀ htδpos]
      nlinarith
    have htinv : 1 / t = (k : ℝ) / ((k : ℝ) - 1) := by
      dsimp [t]
      field_simp [hkR.ne', hk1R.ne']
    have ha_lt : a < (k : ℝ) / ((k : ℝ) - 1) := by
      dsimp [a]
      rw [← htinv]
      exact one_div_lt_one_div_of_lt htpos (by linarith : t < t + δ)
    have hone_a : 1 / a = t + δ := by
      dsimp [a]
      field_simp [ne_of_gt htδpos]
    refine ⟨a, ha_gt1, ha_lt, ?_⟩
    rw [hone_a]
    dsimp [t]
    nlinarith

/-! ### Proposition 4.4：`Z` = 矩映射的核（完备性） -/

/-- 矩为零 ⟹ 显式分解中的 `W = 0`，故 `Z = V`。 -/
theorem decW_eq_zero_of_moments {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (V : Fin n → Fin k → ℝ) (hn : 0 < n) (hk : 2 ≤ k) (htan : IsTangent y V)
    (hSig : Sig V = 0) (hM : Mmom y V = 0) : decW y V = 0 := by
  have hb : decB y V = 0 := by
    funext p
    dsimp [decB]
    rw [show Sig V p = 0 from congrFun hSig p]
    ring
  have hAs : decAs y V = 0 := by
    funext p q
    dsimp [decAs, sdpSymPart]
    rw [hM]
    simp
  have hKs : decKs y V = 0 := by
    funext p q
    dsimp [decKs, sdpSkewPart]
    rw [hM]
    simp
  rw [decW_apply, hb, hAs, hKs]
  funext i p
  simp [cField, aField, rField]

theorem decZ_eq_self_of_moments {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (V : Fin n → Fin k → ℝ) (hn : 0 < n) (hk : 2 ≤ k) (htan : IsTangent y V)
    (hSig : Sig V = 0) (hM : Mmom y V = 0) : decZ y V = V := by
  rw [show decZ y V = V - decW y V from rfl,
    decW_eq_zero_of_moments y hfr h3 h4m V hn hk htan hSig hM]
  simp

/-- **完备性**：切向量 `V` 的矩映射为零，当且仅当 `V ⊥ C, R, A`。
这是论文 Prop 4.4 证明中「`Z` 恰为三者正交补」的形式化。 -/
theorem Prop44_zero_moments_iff {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (V : Fin n → Fin k → ℝ) (hn : 0 < n) (hk : 2 ≤ k) (htan : IsTangent y V) :
    (Sig V = 0 ∧ Mmom y V = 0) ↔
    (∀ b : Fin k → ℝ, ipField V (cField y b) = 0) ∧
    (∀ K : Matrix (Fin k) (Fin k) ℝ, (∀ p q, K q p = -K p q) →
      ipField V (rField y K) = 0) ∧
    (∀ A : Matrix (Fin k) (Fin k) ℝ, (∀ p q, A p q = A q p) →
      (∑ p, A p p = 0) → ipField V (aField y A) = 0) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  constructor
  · rintro ⟨hSig, hM⟩
    exact ⟨fun b => ipField_cField_zero y V htan hSig b,
      fun K hK => ipField_rField_zero y V hM hnR K,
      fun A hA ht => ipField_aField_zero y V htan hM hnR A⟩
  · rintro ⟨hC, hR, hA⟩
    constructor
    · funext p
      have hv := vbar_eq_zero y V htan hC p
      simp only [vbar, Sig] at hv
      exact (mul_eq_zero.mp hv).resolve_left (inv_ne_zero hnR)
    · have hR' : ∀ A : Matrix (Fin k) (Fin k) ℝ,
          (∀ p q, A q p = -A p q) → ∑ p, ∑ q, A p q * Wmat y V p q = 0 := by
        intro A hA1
        rw [← ipField_rField_W y V A]
        exact hR A hA1
      have hWsym := sym_of_skew_frob_zero (Wmat y V) hR'
      have htrW : ∑ p : Fin k, Wmat y V p p = 0 := by
        simp only [Wmat]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [show (∑ p : Fin k, V i p * y i p) = ∑ p, y i p * V i p from
              Finset.sum_congr rfl fun p _ => by ring]
        exact htan i
      have hA' : ∀ A : Matrix (Fin k) (Fin k) ℝ,
          (∀ p q, A p q = A q p) → (∑ p, A p p = 0) →
          ∑ p, ∑ q, A p q * Wmat y V p q = 0 := by
        intro A hA1 ht
        rw [← ipField_aField_W y V A htan]
        exact hA A hA1 ht
      have hWW : ∑ p, ∑ q, Wmat y V p q * Wmat y V p q = 0 :=
        hA' (Wmat y V) hWsym htrW
      have hW0 : ∀ p q, Wmat y V p q = 0 :=
        sum_sq_double_eq_zero (k := k) hWW
      funext p q
      have hw := Wmat_eq y V p q hnR
      rw [hW0 p q] at hw
      exact (mul_eq_zero.mp hw.symm).resolve_left hnR

/-- 矩为零的切方向上 `𝓛 = −I`（Prop 4.4 的 `Z` 特征值，用矩表述）。 -/
theorem Lop_eq_neg_of_zero_moments {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (V : Fin n → Fin k → ℝ) (a : ℝ) (hn : 0 < n) (hk : 2 ≤ k)
    (ha0 : a ≠ 0) (htan : IsTangent y V)
    (hSig : Sig V = 0) (hM : Mmom y V = 0) : Lop y V a = -V := by
  have hk0 : 0 < k := by omega
  have horth := (Prop44_zero_moments_iff y hfr h3 h4m V hn hk htan).mp ⟨hSig, hM⟩
  funext i
  exact Lop_Z y hfr h3 h4m V a ha0 hk0 hn htan horth.1 horth.2.1 horth.2.2 i

/-! ### Proposition 4.4：完整谱内容汇总 -/

/-- **Prop 4.4（谱部分）**：三族两两正交；`𝓛` 在 `C, R, A, Z` 上的
特征值分别为 `lamC`、`0`、`lamA`、`−1`；且任意切向量都有显式正交分解，
`Z` 分量的矩映射为零。 -/
theorem Prop44_complete_spectrum {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (h3 : ThirdMoment (n := n) y) (h4m : FourthMoment (n := n) y)
    (a : ℝ) (hn : 0 < n) (hk : 2 ≤ k) (ha0 : a ≠ 0) :
    (∀ b : Fin k → ℝ, ∀ K : Matrix (Fin k) (Fin k) ℝ,
      (∀ p q, K q p = -K p q) → ipField (cField y b) (rField y K) = 0) ∧
    (∀ b : Fin k → ℝ, ∀ A : Matrix (Fin k) (Fin k) ℝ,
      (∀ p q, A p q = A q p) → (∑ p, A p p = 0) →
      ipField (cField y b) (aField y A) = 0) ∧
    (∀ K A : Matrix (Fin k) (Fin k) ℝ,
      (∀ p q, K q p = -K p q) → (∀ p q, A p q = A q p) →
      ipField (rField y K) (aField y A) = 0) ∧
    (∀ b : Fin k → ℝ, ipField (cField y b) (Lop y (cField y b) a)
      = lamC a k * ipField (cField y b) (cField y b)) ∧
    (∀ K : Matrix (Fin k) (Fin k) ℝ, (∀ p q, K q p = -K p q) →
      ipField (rField y K) (Lop y (rField y K) a) = 0) ∧
    (∀ A : Matrix (Fin k) (Fin k) ℝ,
      (∀ p q, A p q = A q p) → (∑ p, A p p = 0) →
      ipField (aField y A) (Lop y (aField y A) a)
        = lamA k * ipField (aField y A) (aField y A)) ∧
    (∀ V : Fin n → Fin k → ℝ, IsTangent y V →
      (∀ b, ipField V (cField y b) = 0) →
      (∀ K, (∀ p q, K q p = -K p q) → ipField V (rField y K) = 0) →
      (∀ A, (∀ p q, A p q = A q p) → (∑ p, A p p = 0) →
        ipField V (aField y A) = 0) →
      Lop y V a = -V) ∧
    (∀ V : Fin n → Fin k → ℝ, IsTangent y V →
      Sig (decZ y V) = 0 ∧ Mmom y (decZ y V) = 0 ∧
      V = decW y V + decZ y V ∧
      ipField V (Lop y V a)
        = lamC a k * ipField (cField y (decB y V)) (cField y (decB y V))
          + lamA k * ipField (aField y (decAs y V)) (aField y (decAs y V))
          - ipField (decZ y V) (decZ y V)) := by
  have hk0 : 0 < k := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b K hK
    exact C_orth_R y hfr b K hK
  · intro b A hA htr
    exact C_orth_A y hfr h3 b A hA htr
  · intro K A hK hA
    exact R_orth_A y hfr K A hK hA
  · intro b
    simpa only [lamC] using Lop_quad_C y hfr h3 b a hn hk0
  · intro K hK
    exact Lop_quad_R y hfr K hK a hn hk0
  · intro A hA htr
    simpa only [lamA] using Lop_quad_A y hfr h3 h4m A hA htr a hn hk0
  · intro V htan hC hR hA
    funext i
    exact Lop_Z y hfr h3 h4m V a ha0 hk0 hn htan hC hR hA i
  · intro V htan
    refine ⟨Sig_decZ y hfr h3 V hn hk,
      Mmom_decZ y hfr h3 h4m V hn hk htan,
      (dec_add_eq y V).symm,
      Lop_quad_decomposition y hfr h3 h4m V a hn hk ha0 htan⟩

/-! ### Theorem 4.5(1)：`nonglobal`

论文断言 `Y` 是 **nonglobal** 局部最大。严格负定（`Theorem45_strict_neg`）
只给出「局部」的充分条件；「非全局」需要显式的更优点，由
`OPT(Q_a) = a·n > n = F_{Q_a}(Y)`（`a>1`）直接给出。 -/

/-- **`Y` 非全局最大**：存在单位行矩阵 `U` 使 `F_{Q_a}(U) > F_{Q_a}(Y)`。 -/
theorem Qa_nonglobal {n k : ℕ} (y : Fin n → Fin k → ℝ) (hfr : Frame y)
    (a : ℝ) (hn : 0 < n) (hk : 0 < k) (ha : 1 < a) :
    ∃ U : Fin n → Fin k → ℝ, UnitRows U ∧ Fval (Qa y a) y < Fval (Qa y a) U := by
  obtain ⟨U, hU, hval⟩ := opt_attained y hfr a hk hn
  refine ⟨U, hU, ?_⟩
  rw [Fval_Qa y hfr a hk hn, hval]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  nlinarith

end SDPFormal
