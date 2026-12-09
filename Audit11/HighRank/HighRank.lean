/-
Sharpness at every cost rank k+c, paper Section 6.

Section 6.1 uses `B Y = 0` to preserve the multiplier and `I - B ⪰ 0`
to bound the added half-Hessian by `ε ‖V‖²`. The older estimates for sums
of arbitrary unit rank-one terms are retained below.
-/
import Audit11.Geometry.StrictOrbitMaximum
import Audit11.Geometry.Sharp

/-!
Module `Audit11.HighRank.HighRank`: Higher-rank sharpness of Section 6.

See `Audit11/HighRank/README.md` for the group layout.
-/

open Finset SDPFormal
noncomputable section
namespace SDPFormal.Audit11

variable {n k c : ℕ}

/-! ### Squared Frobenius norm of a field -/

/-- Squared Frobenius norm of a tangent field, as a double sum. -/
def nrm2 (v : Fin n → Fin k → ℝ) : ℝ := ∑ i, ∑ p, (v i p) ^ 2

lemma nrm2_eq_ipField (v : Fin n → Fin k → ℝ) : nrm2 v = ipField v v := by
  simp [nrm2, ipField, ipVec, pow_two]

lemma nrm2_nonneg (v : Fin n → Fin k → ℝ) : 0 ≤ nrm2 v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Pulling a scalar out of a double sum. -/
lemma mul_sum_sum (r : ℝ) (f : Fin n → Fin k → ℝ) :
    (∑ i, ∑ p, r * f i p) = r * ∑ i, ∑ p, f i p := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

lemma nrm2_smul (r : ℝ) (v : Fin n → Fin k → ℝ) : nrm2 (r • v) = r ^ 2 * nrm2 v := by
  simp only [nrm2, Pi.smul_apply, smul_eq_mul, mul_pow]
  exact mul_sum_sum (r ^ 2) (fun i p => (v i p) ^ 2)

lemma hessForm_smul (q : Matrix (Fin n) (Fin n) ℝ) (y v : Fin n → Fin k → ℝ) (r : ℝ) :
    hessForm q y (r • v) = r ^ 2 * hessForm q y v := by
  have hpt : ∀ i p, (r * v i p) * (∑ j, q i j * (r * v j p))
      = r ^ 2 * (v i p * ∑ j, q i j * v j p) := by
    intro i p
    have hsum : ∑ j, q i j * (r * v j p) = r * ∑ j, q i j * v j p := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]; ring
  have hp2 : ∀ i, ∑ p, (r * v i p) ^ 2 = r ^ 2 * ∑ p, (v i p) ^ 2 := by
    intro i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hq : (∑ i, ∑ p, (r * v i p) * (∑ j, q i j * (r * v j p)))
      = r ^ 2 * ∑ i, ∑ p, v i p * ∑ j, q i j * v j p := by
    rw [show (∑ i, ∑ p, (r * v i p) * (∑ j, q i j * (r * v j p)))
          = ∑ i, ∑ p, r ^ 2 * (v i p * ∑ j, q i j * v j p) from by
        simp only [hpt]]
    exact mul_sum_sum (r ^ 2) (fun i p => v i p * ∑ j, q i j * v j p)
  have hd : (∑ i, dval q y i * ∑ p, (r * v i p) ^ 2)
      = r ^ 2 * ∑ i, dval q y i * ∑ p, (v i p) ^ 2 := by
    calc (∑ i, dval q y i * ∑ p, (r * v i p) ^ 2)
        = ∑ i, dval q y i * (r ^ 2 * ∑ p, (v i p) ^ 2) := by simp only [hp2]
      _ = ∑ i, r ^ 2 * (dval q y i * ∑ p, (v i p) ^ 2) :=
            Finset.sum_congr rfl fun i _ => by ring
      _ = r ^ 2 * ∑ i, dval q y i * ∑ p, (v i p) ^ 2 := by
            rw [← Finset.mul_sum]
  simp only [hessForm, Pi.smul_apply, smul_eq_mul, hq, hd]
  ring

/-! ### The perturbed cost: multiplier and quadratic form -/

/-- If `B Y = 0` then the multiplier `d` is unchanged by `q ↦ q + ε • B`. -/
theorem dval_add_smul {q B : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → Fin k → ℝ} {ε : ℝ}
    (hB : ∀ i p, ∑ j, B i j * y j p = 0) (i : Fin n) :
    dval (q + ε • B) y i = dval q y i := by
  have hrow : ∀ p, QYrow (q + ε • B) y i p = QYrow q y i p := by
    intro p
    have hterm : ∀ j, (q + ε • B) i j * y j p = q i j * y j p + ε * (B i j * y j p) := by
      intro j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    simp only [QYrow, hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hB i p, mul_zero,
      add_zero]
  simp only [dval, hrow]

/-- The Hessian quadratic form of `q + ε • B` splits off an explicit `ε`-term when `B Y = 0`. -/
theorem hessForm_add_smul {q B : Matrix (Fin n) (Fin n) ℝ} {y V : Fin n → Fin k → ℝ}
    {ε : ℝ} (hB : ∀ i p, ∑ j, B i j * y j p = 0) :
    hessForm (q + ε • B) y V
      = hessForm q y V + ε * (∑ i, ∑ p, V i p * (∑ j, B i j * V j p)) := by
  have hd : ∀ i, dval (q + ε • B) y i = dval q y i := fun i => dval_add_smul hB i
  have hsplit : ∀ i p, V i p * (∑ j, (q + ε • B) i j * V j p)
      = V i p * (∑ j, q i j * V j p) + ε * (V i p * (∑ j, B i j * V j p)) := by
    intro i p
    have h1 : ∑ j, (q + ε • B) i j * V j p
        = (∑ j, q i j * V j p) + ε * ∑ j, B i j * V j p := by
      have ht : ∀ j, (q + ε • B) i j * V j p = q i j * V j p + ε * (B i j * V j p) := by
        intro j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      simp only [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1]; ring
  simp only [hessForm, hd, hsplit, Finset.sum_add_distrib]
  rw [mul_sum_sum]
  ring

/-- The upper matrix bound on the perturbation gives the Frobenius quadratic bound. -/
theorem perturbation_quad_le_of_contraction {B : Paper11.Mat n n}
    (hcontract : ((1 : Paper11.Mat n n) - B).PosSemidef) (V : Paper11.Mat n k) :
    (∑ i, ∑ p, V i p * (∑ j, B i j * V j p)) ≤ nrm2 V := by
  calc
    (∑ i, ∑ p, V i p * (∑ j, B i j * V j p))
        = ∑ p, ∑ i, V i p * (∑ j, B i j * V j p) := Finset.sum_comm
    _ ≤ ∑ p, ∑ i, (V i p) ^ 2 := by
      refine Finset.sum_le_sum fun p _ => ?_
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hcontract).2 (fun i => V i p)
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at h
      simp only [star_trivial, dotProduct, Matrix.mulVec] at h
      simpa only [pow_two] using sub_nonneg.mp h
    _ = nrm2 V := Finset.sum_comm

/-! ### The quadratic form of a sum of rank-one terms -/

/-- For `B i j = Σ_l u l i * u l j`, the quadratic form of `B` is a sum of squares. -/
theorem quadForm_rank_one_sum (u : Fin c → Fin n → ℝ) (V : Fin n → Fin k → ℝ) :
    (∑ i, ∑ p, V i p * (∑ j, (∑ l, u l i * u l j) * V j p))
      = ∑ l, ∑ p, (∑ i, u l i * V i p) ^ 2 := by
  have hp : ∀ i p, V i p * (∑ j, (∑ l, u l i * u l j) * V j p)
      = ∑ l, (u l i * V i p) * (∑ j, u l j * V j p) := by
    intro i p
    have h1 : (∑ j, (∑ l, u l i * u l j) * V j p)
        = ∑ l, u l i * ∑ j, u l j * V j p := by
      rw [show (∑ j, (∑ l, u l i * u l j) * V j p)
            = ∑ j, ∑ l, (u l i * u l j) * V j p from
          Finset.sum_congr rfl fun j _ => Finset.sum_mul .., Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [hp]
  calc (∑ i, ∑ p, ∑ l, (u l i * V i p) * (∑ j, u l j * V j p))
      = ∑ i, ∑ l, ∑ p, (u l i * V i p) * (∑ j, u l j * V j p) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ p, (u l i * V i p) * (∑ j, u l j * V j p) := Finset.sum_comm
    _ = ∑ l, ∑ p, (∑ i, u l i * V i p) ^ 2 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => by
          rw [← Finset.sum_mul]; ring

/-- Cauchy–Schwarz: `Σ_l Σ_p (Σ_i u_l i V_i p)^2 ≤ c ‖V‖²` for unit vectors `u_l`. -/
theorem sum_sq_le_of_unit (u : Fin c → Fin n → ℝ) (hu : ∀ l, ∑ i, (u l i) ^ 2 = 1)
    (V : Fin n → Fin k → ℝ) :
    (∑ l, ∑ p, (∑ i, u l i * V i p) ^ 2) ≤ c * nrm2 V := by
  have hterm : ∀ l, (∑ p, (∑ i, u l i * V i p) ^ 2) ≤ ∑ p, ∑ i, (V i p) ^ 2 := by
    intro l
    refine Finset.sum_le_sum fun p _ => ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (u l)
      (fun i => V i p)
    have hu1 : ∑ i, (u l i) ^ 2 = 1 := hu l
    calc (∑ i, u l i * V i p) ^ 2
        ≤ (∑ i, (u l i) ^ 2) * ∑ i, (V i p) ^ 2 := by simpa using h
      _ = ∑ i, (V i p) ^ 2 := by rw [hu1, one_mul]
  calc (∑ l, ∑ p, (∑ i, u l i * V i p) ^ 2)
      ≤ ∑ l, ∑ p, ∑ i, (V i p) ^ 2 := Finset.sum_le_sum fun l _ => hterm l
    _ = c * nrm2 V := by
        have hswap : (∑ p, ∑ i, (V i p) ^ 2) = nrm2 V := by
          rw [nrm2, Finset.sum_comm]
        simp only [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The perturbation `B = Σ_l u_l u_lᵀ` as a matrix. -/
def rankOneSum (u : Fin c → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ l, u l i * u l j

/-- The perturbed Hessian quadratic form is at most the original plus `ε c ‖V‖²`. -/
theorem hessForm_perturb_le {q : Matrix (Fin n) (Fin n) ℝ} {y V : Fin n → Fin k → ℝ}
    {ε : ℝ} (u : Fin c → Fin n → ℝ) (hu : ∀ l, ∑ i, (u l i) ^ 2 = 1)
    (hB : ∀ i p, ∑ j, (∑ l, u l i * u l j) * y j p = 0) (hε : 0 ≤ ε) :
    hessForm (q + ε • rankOneSum u) y V ≤ hessForm q y V + ε * c * nrm2 V := by
  have h := hessForm_add_smul (q := q) (B := rankOneSum u) (y := y) (V := V) (ε := ε) hB
  simp only [rankOneSum] at h ⊢
  rw [h, quadForm_rank_one_sum]
  have hb := sum_sq_le_of_unit u hu V
  nlinarith [mul_le_mul_of_nonneg_left hb hε]



/-! ### The uniform spectral margin and the transfer of strict negativity -/

lemma nrm2_eq_zero_iff (V : Fin n → Fin k → ℝ) : nrm2 V = 0 ↔ V = 0 := by
  constructor
  · intro h
    funext i p
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ ∑ p, (V i p) ^ 2 :=
      fun i _ => Finset.sum_nonneg fun p _ => sq_nonneg (V i p)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h i (Finset.mem_univ i)
    have hp := (Finset.sum_eq_zero_iff_of_nonneg
      (fun p _ => sq_nonneg (V i p))).mp hi p (Finset.mem_univ p)
    simpa using hp
  · intro h
    simp [h, nrm2]

lemma nrm2_pos_of_ne_zero {V : Fin n → Fin k → ℝ} (hV : V ≠ 0) : 0 < nrm2 V :=
  lt_of_le_of_ne (nrm2_nonneg V) (fun h => hV ((nrm2_eq_zero_iff V).mp h.symm))

lemma isTangent_smul {y V : Fin n → Fin k → ℝ} (hV : IsTangent y V) (r : ℝ) :
    IsTangent y (r • V) := by
  intro i
  have hterm : ∀ p, y i p * (r * V i p) = r * (y i p * V i p) := fun p => by ring
  simp only [Pi.smul_apply, smul_eq_mul, hterm, ← Finset.mul_sum, hV i, mul_zero]

lemma ipField_smul_left' (r : ℝ) (V W : Fin n → Fin k → ℝ) :
    ipField (r • V) W = r * ipField V W := by
  simp only [ipField, ipVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
  ring

lemma normalToOrbit_smul {y V : Fin n → Fin k → ℝ} (hV : Paper11.normalToOrbit y V)
    (r : ℝ) : Paper11.normalToOrbit y (r • V) := by
  intro a ha
  rw [ipField_smul_left', hV a ha, mul_zero]

private theorem nrm2_one_isCompact : IsCompact {v : Fin n → Fin k → ℝ | nrm2 v = 1} := by
  have he : Continuous (nrm2 : (Fin n → Fin k → ℝ) → ℝ) := by unfold nrm2; fun_prop
  have hc : IsClosed {v : Fin n → Fin k → ℝ | nrm2 v = 1} := isClosed_eq he continuous_const
  apply (isCompact_univ_pi fun _ : Fin n =>
    isCompact_univ_pi fun _ : Fin k => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset hc
  intro v hv
  refine Set.mem_pi.mpr fun i _ => Set.mem_pi.mpr fun p _ => ?_
  have hp : (v i p) ^ 2 ≤ ∑ j, (v i j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v i j)) (Finset.mem_univ p)
  have hi : (∑ j, (v i j) ^ 2) ≤ nrm2 v :=
    Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun l _ => sq_nonneg (v j l))
      (Finset.mem_univ i)
  rw [hv] at hi
  exact ⟨by nlinarith, by nlinarith⟩

theorem isClosed_tangent (y : Fin n → Fin k → ℝ) :
    IsClosed {V : Fin n → Fin k → ℝ | IsTangent y V} := by
  have h (i : Fin n) : Continuous (fun V : Fin n → Fin k → ℝ => ∑ p, y i p * V i p) := by
    fun_prop
  have heq : {V : Fin n → Fin k → ℝ | IsTangent y V}
      = ⋂ i : Fin n, {V : Fin n → Fin k → ℝ | ∑ p, y i p * V i p = 0} := by
    ext V
    simp [IsTangent]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_eq (h i) continuous_const

theorem isClosed_normal (y : Fin n → Fin k → ℝ) :
    IsClosed {V : Fin n → Fin k → ℝ | Paper11.normalToOrbit y V} := by
  have h (a : Matrix (Fin k) (Fin k) ℝ) :
      Continuous (fun v : Fin n → Fin k → ℝ => ipField v (rField y a)) := by
    unfold ipField ipVec
    fun_prop
  have heq : {v : Fin n → Fin k → ℝ | Paper11.normalToOrbit y v}
      = ⋂ a : Matrix (Fin k) (Fin k) ℝ,
          ⋂ _ : (∀ i j, a j i = -a i j), {v : Fin n → Fin k → ℝ | ipField v (rField y a) = 0} := by
    ext v
    simp [Paper11.normalToOrbit]
  rw [heq]
  exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_eq (h a) continuous_const

/-- Strict negativity at every nonzero tangent field orthogonal to the orbit upgrades to a
uniform margin, by compactness of the unit sphere intersected with these constraints. -/
theorem exists_margin {q : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → Fin k → ℝ}
    (hneg : ∀ V, IsTangent y V → Paper11.normalToOrbit y V → V ≠ 0 → hessForm q y V < 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ V, IsTangent y V → Paper11.normalToOrbit y V →
      hessForm q y V ≤ -μ * nrm2 V := by
  have hcont : Continuous (hessForm q y) := by unfold hessForm; fun_prop
  have hclosed : IsClosed {V : Fin n → Fin k → ℝ | IsTangent y V ∧ Paper11.normalToOrbit y V} :=
    (isClosed_tangent y).inter (isClosed_normal y)
  have hcomp : IsCompact {V : Fin n → Fin k → ℝ | nrm2 V = 1 ∧ IsTangent y V ∧
      Paper11.normalToOrbit y V} := nrm2_one_isCompact.inter_right hclosed
  by_cases hne : ({V : Fin n → Fin k → ℝ | nrm2 V = 1 ∧ IsTangent y V ∧
      Paper11.normalToOrbit y V}).Nonempty
  · obtain ⟨v0, hv0, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
    have hv0ne : v0 ≠ 0 := fun h => by
      rw [h] at hv0
      simp [nrm2] at hv0
    have hlt : hessForm q y v0 < 0 := hneg v0 hv0.2.1 hv0.2.2 hv0ne
    refine ⟨-hessForm q y v0, by linarith, fun V hV hn => ?_⟩
    rcases eq_or_ne V 0 with rfl | hV0
    · simp [hessForm, nrm2]
    · have hpos : 0 < nrm2 V := nrm2_pos_of_ne_zero hV0
      have hroot : 0 < Real.sqrt (nrm2 V) := Real.sqrt_pos.mpr hpos
      set r : ℝ := (Real.sqrt (nrm2 V))⁻¹ with hr
      have hnorm : nrm2 (r • V) = 1 := by
        rw [nrm2_smul, hr, inv_pow, Real.sq_sqrt hpos.le]
        field_simp
      have hr2 : r ^ 2 * nrm2 V = 1 := by
        rw [← nrm2_smul]
        exact hnorm
      have hmem : r • V ∈ {W : Fin n → Fin k → ℝ | nrm2 W = 1 ∧ IsTangent y W ∧
          Paper11.normalToOrbit y W} :=
        ⟨hnorm, isTangent_smul hV r, normalToOrbit_smul hn r⟩
      have hle : hessForm q y (r • V) ≤ hessForm q y v0 := hmax hmem
      have hkey : hessForm q y V = nrm2 V * hessForm q y (r • V) := by
        have h1 : hessForm q y (r • V) = r ^ 2 * hessForm q y V := hessForm_smul q y V r
        rw [h1, ← mul_assoc, mul_comm (nrm2 V) (r ^ 2), hr2, one_mul]
      rw [hkey]
      have := mul_le_mul_of_nonneg_left hle hpos.le
      nlinarith [this, hlt, hpos]
  · refine ⟨1, one_pos, fun V hV hn => ?_⟩
    by_cases hV0 : V = 0
    · subst hV0; simp [hessForm, nrm2]
    · have hpos : 0 < nrm2 V := nrm2_pos_of_ne_zero hV0
      have hroot : 0 < Real.sqrt (nrm2 V) := Real.sqrt_pos.mpr hpos
      set r : ℝ := (Real.sqrt (nrm2 V))⁻¹ with hr
      have hnorm : nrm2 (r • V) = 1 := by
        rw [nrm2_smul, hr, inv_pow, Real.sq_sqrt hpos.le]
        field_simp
      exact absurd ⟨r • V, hnorm, isTangent_smul hV r, normalToOrbit_smul hn r⟩ hne

/-- Lemma 6.1 of the paper: for every sufficiently small `ε > 0`, adding `ε B` preserves
strict local maximality, provided `B` is a sum of `c` rank-one terms with unit vectors that
annihilate `Y`. -/
theorem exists_eps_strictMaximum {q : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin n) (Fin k) ℝ}
    (hq : ∀ i j, q i j = q j i) (hy : UnitRows y) (hs : Paper11.stationary q y)
    (hneg : ∀ V, IsTangent y V → Paper11.normalToOrbit y V → V ≠ 0 → hessForm q y V < 0)
    (u : Fin c → Fin n → ℝ) (hu : ∀ l, ∑ i, (u l i) ^ 2 = 1)
    (hB : ∀ i p, ∑ j, rankOneSum u i j * y j p = 0)
    (hsym : ∀ i j, rankOneSum u i j = rankOneSum u j i) :
    ∃ eps0 : ℝ, 0 < eps0 ∧ ∀ ε : ℝ, 0 < ε → ε < eps0 →
      Paper11.strictMaximum (q + ε • rankOneSum u) y := by
  obtain ⟨μ, hμ, hmargin⟩ := exists_margin hneg
  refine ⟨μ / (2 * ((c : ℝ) + 1)), by positivity, fun ε hε heps0 => ?_⟩
  have hstat : Paper11.stationary (q + ε • rankOneSum u) y := by
    intro i p
    have hrow : QYrow (q + ε • rankOneSum u) y i p
        = QYrow q y i p + ε * (∑ j, rankOneSum u i j * y j p) := by
      have hterm : ∀ j, (q + ε • rankOneSum u) i j * y j p
          = q i j * y j p + ε * (rankOneSum u i j * y j p) := by
        intro j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      simp only [QYrow, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hrow, hB i p, mul_zero, add_zero, dval_add_smul hB i]
    exact hs i p
  refine Paper11.strictMaximum_of_transverse_neg (q + ε • rankOneSum u) y ?_ hy hstat ?_
  · intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hq i j, hsym i j]
  · intro V hV hn hV0
    have h1 := hessForm_perturb_le (q := q) (y := y) (V := V) (ε := ε) u hu hB hε.le
    have h2 := hmargin V hV hn
    have h3 : ε * (c : ℝ) ≤ μ / 2 := by
      have hc1 : (c : ℝ) ≤ (c : ℝ) + 1 := by linarith
      have h4 : ε * ((c : ℝ) + 1) < μ / 2 := by
        calc ε * ((c : ℝ) + 1) < (μ / (2 * ((c : ℝ) + 1))) * ((c : ℝ) + 1) :=
              mul_lt_mul_of_pos_right heps0 (by positivity)
          _ = μ / 2 := by
              field_simp
      nlinarith [mul_le_mul_of_nonneg_left hc1 hε.le, h4]
    have hpos : 0 < nrm2 V := nrm2_pos_of_ne_zero hV0
    have h4 : ε * (c : ℝ) * nrm2 V ≤ (μ / 2) * nrm2 V :=
      mul_le_mul_of_nonneg_right h3 hpos.le
    nlinarith [h1, h2, h4]



def unitTransverse (y : Fin n → Fin k → ℝ) : Set (Fin n → Fin k → ℝ) :=
  {V | nrm2 V = 1 ∧ IsTangent y V ∧ Paper11.normalToOrbit y V}

theorem exists_exact_transverse_margin {q : Paper11.Mat n n} {y : Paper11.Mat n k}
    (hne : (unitTransverse y).Nonempty)
    (hneg : ∀ V, IsTangent y V → Paper11.normalToOrbit y V → V ≠ 0 → hessForm q y V < 0) :
    ∃ μ : ℝ, 0 < μ ∧
      IsGreatest ((fun V => 2 * hessForm q y V) '' unitTransverse y) (-μ) := by
  have hclosed : IsClosed {V | IsTangent y V ∧ Paper11.normalToOrbit y V} :=
    (isClosed_tangent y).inter (isClosed_normal y)
  have hcompact : IsCompact (unitTransverse y) := nrm2_one_isCompact.inter_right hclosed
  have hcont : Continuous (fun V => 2 * hessForm q y V) := by unfold hessForm; fun_prop
  obtain ⟨v, hv, hmax⟩ := hcompact.exists_isMaxOn hne hcont.continuousOn
  have hv0 : v ≠ 0 := by
    intro h
    have hn : nrm2 v = 1 := hv.1
    simp [h, nrm2] at hn
  have hlt := hneg v hv.2.1 hv.2.2 hv0
  refine ⟨-(2 * hessForm q y v), by linarith, ?_⟩
  rw [neg_neg]
  refine ⟨⟨v, hv, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hmax hw

/-- Lemma 6.1: the full-Hessian gap controls the explicit perturbation threshold. -/
theorem perturbation_preserves_geometry {q : Paper11.Mat n n} {y : Paper11.Mat n k}
    (hs : q * y = Dmat q y * y) (u : Fin c → Fin n → ℝ)
    (hu : ∀ l, ∑ i, (u l i) ^ 2 = 1)
    (hB : rankOneSum u * y = 0) {μ ε : ℝ}
    (hμ : IsGreatest ((fun V => 2 * hessForm q y V) '' unitTransverse y) (-μ))
    (hε : 0 ≤ ε) (hsmall : 2 * ε * c < μ) :
    let qε := q + ε • rankOneSum u
    qε * y = Dmat q y * y ∧ Dmat qε y = Dmat q y ∧
      ∀ V, IsTangent y V → Paper11.normalToOrbit y V → V ≠ 0 → hessForm qε y V < 0 := by
  have hB' (i p) : (∑ j, rankOneSum u i j * y j p) = 0 :=
    congrFun (congrFun hB i) p
  dsimp only
  refine ⟨?_, congrArg Matrix.diagonal (funext (dval_add_smul hB')), ?_⟩
  · rw [Matrix.add_mul, Matrix.smul_mul, hB, smul_zero, add_zero, hs]
  · intro V ht hnormal hV
    have hvpos := nrm2_pos_of_ne_zero hV
    let s := (Real.sqrt (nrm2 V))⁻¹
    have hnorm : nrm2 (s • V) = 1 := by
      rw [nrm2_smul, inv_pow, Real.sq_sqrt hvpos.le]
      field_simp
    have hnorm' : s ^ 2 * nrm2 V = 1 := by rwa [← nrm2_smul]
    have hup := hμ.2 ⟨s • V, ⟨hnorm, isTangent_smul ht s, normalToOrbit_smul hnormal s⟩, rfl⟩
    have hbound := mul_le_mul_of_nonneg_left hup hvpos.le
    have heq : nrm2 V * (2 * hessForm q y (s • V)) = 2 * hessForm q y V := by
      rw [hessForm_smul q (show Fin n → Fin k → ℝ from y) V s]
      linear_combination (2 * hessForm q y V) * hnorm'
    change nrm2 V * (2 * hessForm q y (s • V)) ≤ nrm2 V * (-μ) at hbound
    rw [heq] at hbound
    have hpert := hessForm_perturb_le (q := q) (y := y) (V := V) u hu hB' hε
    have hstrict := mul_lt_mul_of_pos_right hsmall hvpos
    nlinarith [hbound, hpert, hstrict]

/-- The §6.1 stability estimate using the upper bound `I - B ⪰ 0`. -/
theorem perturbation_preserves_geometry_of_contraction
    {q B : Paper11.Mat n n} {y : Paper11.Mat n k}
    (hs : q * y = Dmat q y * y) (hB : B * y = 0)
    (hcontract : ((1 : Paper11.Mat n n) - B).PosSemidef) {μ ε : ℝ}
    (hmargin : ∀ V, IsTangent y V → Paper11.normalToOrbit y V →
      2 * hessForm q y V ≤ -μ * nrm2 V)
    (hε : 0 ≤ ε) (hsmall : 2 * ε < μ) :
    let qε := q + ε • B
    qε * y = Dmat q y * y ∧ Dmat qε y = Dmat q y ∧
      ∀ V, IsTangent y V → Paper11.normalToOrbit y V → V ≠ 0 → hessForm qε y V < 0 := by
  have hB' (i p) : (∑ j, B i j * y j p) = 0 :=
    congrFun (congrFun hB i) p
  dsimp only
  refine ⟨?_, congrArg Matrix.diagonal (funext (dval_add_smul hB')), ?_⟩
  · rw [Matrix.add_mul, Matrix.smul_mul, hB, smul_zero, add_zero, hs]
  · intro V ht hn hV
    rw [hessForm_add_smul hB']
    have hpert := mul_le_mul_of_nonneg_left (perturbation_quad_le_of_contraction hcontract V) hε
    have hstrict := mul_lt_mul_of_pos_right hsmall (nrm2_pos_of_ne_zero hV)
    linarith [hmargin V ht hn]

/-- The explicit step bound `2 * ε < μ` preserves strict maximality modulo the orbit. -/
theorem strictMaximum_of_contractive_perturbation
    {q B : Paper11.Mat n n} {y : Paper11.Mat n k}
    (hq : ∀ i j, q i j = q j i) (hy : UnitRows y)
    (hs : q * y = Dmat q y * y) (hB : B * y = 0)
    (hcontract : ((1 : Paper11.Mat n n) - B).PosSemidef) {μ ε : ℝ}
    (hmargin : ∀ V, IsTangent y V → Paper11.normalToOrbit y V →
      2 * hessForm q y V ≤ -μ * nrm2 V)
    (hε : 0 ≤ ε) (hsmall : 2 * ε < μ) :
    Paper11.strictMaximum (q + ε • B) y := by
  obtain ⟨hstat, hD, hneg⟩ :=
    perturbation_preserves_geometry_of_contraction hs hB hcontract hmargin hε hsmall
  refine Paper11.strictMaximum_of_transverse_neg _ y ?_ hy ?_ hneg
  · intro i j
    have hherm : B.IsHermitian := by
      simpa only [sub_sub_cancel] using Matrix.isHermitian_one.sub hcontract.isHermitian
    have hsym : B i j = B j i := by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using
        congrFun (congrFun hherm j) i
    simp only [Matrix.add_apply, Matrix.smul_apply, hq i j, hsym]
  · intro i p
    have hs' : (q + ε • B) * y = Dmat (q + ε • B) y * y := by
      rw [hD]
      exact hstat
    have h : QYrow (q + ε • B) y i p =
        (Matrix.diagonal (dval (q + ε • B) y) * y) i p :=
      congrFun (congrFun hs' i) p
    rwa [Matrix.diagonal_mul] at h

end SDPFormal.Audit11

#print axioms SDPFormal.Audit11.dval_add_smul
#print axioms SDPFormal.Audit11.hessForm_add_smul
#print axioms SDPFormal.Audit11.quadForm_rank_one_sum
#print axioms SDPFormal.Audit11.sum_sq_le_of_unit
#print axioms SDPFormal.Audit11.hessForm_perturb_le
#print axioms SDPFormal.Audit11.exists_margin
#print axioms SDPFormal.Audit11.exists_eps_strictMaximum
