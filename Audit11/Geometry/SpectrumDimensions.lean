import SDPFormal.Spectrum.DimCount
import SDPFormal.Spectrum.Theorem45Complete

/-!
Module `Audit11.Geometry.SpectrumDimensions`: Summary of spectral block dimensions.

See `Audit11/Geometry/README.md` for the group layout.
-/

open Finset
namespace SDPFormal
noncomputable section

variable {n k : ℕ}
private abbrev MatK (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

def skewMatrices (k : ℕ) : Submodule ℝ (MatK k) where
  carrier := {A | ∀ i j, A j i = -A i j}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB i j
    change (A+B) j i = -(A+B) i j
    simp [hA i j, hB i j, add_comm]
  smul_mem' := by
    intro c A hA i j
    change (c • A) j i = -(c • A) i j
    simp [hA i j]

private abbrev Upper (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}

private theorem card_upper (k : ℕ) : Fintype.card (Upper k) = k*(k-1)/2 := by
  unfold Upper
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin, Nat.choose_two_right]

private def skewUpper (k : ℕ) : skewMatrices k →ₗ[ℝ] (Upper k → ℝ) where
  toFun A p := A.val p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem skewUpper_bijective (k : ℕ) : Function.Bijective (skewUpper k) := by
  constructor
  · intro A B h
    apply Subtype.ext
    ext i j
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact congrFun h ⟨(i,j), hlt⟩
    · subst j
      have hA : A.val i i = -A.val i i := A.property i i
      have hB : B.val i i = -B.val i i := B.property i i
      linarith
    · have hAB : A.val j i = B.val j i := congrFun h ⟨(j,i), hgt⟩
      exact (A.property j i).trans ((congrArg Neg.neg hAB).trans (B.property j i).symm)
  · intro f
    let A : MatK k := fun i j => if h : i < j then f ⟨(i,j), h⟩
      else if h : j < i then -f ⟨(j,i), h⟩ else 0
    have hA : A ∈ skewMatrices k := by
      intro i j
      rcases lt_trichotomy i j with hlt | he | hgt
      · simp [A, hlt, hlt.asymm]
      · subst j; simp [A]
      · simp [A, hgt, hgt.asymm]
    refine ⟨⟨A,hA⟩, ?_⟩
    funext p
    change A p.val.1 p.val.2 = f p
    simp [A, p.property]

theorem finrank_skewMatrices (k : ℕ) : Module.finrank ℝ (skewMatrices k) = k * (k-1) / 2 := by
  calc
    _ = Module.finrank ℝ (Upper k → ℝ) := (LinearEquiv.ofBijective _ (skewUpper_bijective k)).finrank_eq
    _ = _ := by
      rw [Module.finrank_fintype_fun_eq_card, card_upper]

def symmMatrices (k : ℕ) : Submodule ℝ (MatK k) where
  carrier := {A | ∀ i j, A i j = A j i}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB i j
    change (A+B) i j = (A+B) j i
    simp [hA i j, hB i j]
  smul_mem' := by
    intro c A hA i j
    change (c • A) i j = (c • A) j i
    simp [hA i j]

private def symmCoords (k : ℕ) : symmMatrices k →ₗ[ℝ] (Upper k → ℝ) × (Fin k → ℝ) where
  toFun A := (fun p => A.val p.val.1 p.val.2, fun i => A.val i i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem symmCoords_bijective (k : ℕ) : Function.Bijective (symmCoords k) := by
  constructor
  · intro A B he
    apply Subtype.ext
    ext i j
    rcases lt_trichotomy i j with hlt | h | hgt
    · exact congrFun (congrArg Prod.fst he) ⟨(i,j), hlt⟩
    · subst j; exact congrFun (congrArg Prod.snd he) i
    · rw [show A.val i j = A.val j i from A.property i j,
        show B.val i j = B.val j i from B.property i j]
      exact congrFun (congrArg Prod.fst he) ⟨(j,i), hgt⟩
  · rintro ⟨f,d⟩
    let A : MatK k := fun i j => if h : i < j then f ⟨(i,j), h⟩
      else if h : j < i then f ⟨(j,i), h⟩ else d i
    have hA : A ∈ symmMatrices k := by
      intro i j
      rcases lt_trichotomy i j with hlt | he | hgt
      · simp [A, hlt, hlt.asymm]
      · subst j; rfl
      · simp [A, hgt, hgt.asymm]
    refine ⟨⟨A,hA⟩, Prod.ext ?_ ?_⟩
    · funext p
      change A p.val.1 p.val.2 = f p
      simp [A, p.property]
    · funext i
      change A i i = d i
      simp [A]

def traceOnSymm (k : ℕ) : symmMatrices k →ₗ[ℝ] ℝ :=
  (Matrix.traceLinearMap (Fin k) ℝ ℝ).comp (symmMatrices k).subtype

theorem finrank_traceFreeSymm (hk : 0 < k) :
    Module.finrank ℝ (LinearMap.ker (traceOnSymm k)) = k*(k+1)/2 - 1 := by
  have hsurj : Function.Surjective (traceOnSymm k) := by
    intro r
    let p : Fin k := ⟨0,hk⟩
    let A : MatK k := Matrix.diagonal fun i => if i = p then r else 0
    have hA : A ∈ symmMatrices k := by
      intro i j
      by_cases h : i = j
      · subst j; rfl
      · simp [A, h, Ne.symm h]
    refine ⟨⟨A,hA⟩, ?_⟩
    change (∑ i, A i i) = r
    simp [A]
  have hd := (traceOnSymm k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hd
  have hsym : Module.finrank ℝ (symmMatrices k) = k*(k-1)/2 + k := by
    rw [(LinearEquiv.ofBijective _ (symmCoords_bijective k)).finrank_eq,
      Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      card_upper, Fintype.card_fin]
  rw [hsym] at hd
  have hh : k * (k+1) = k * (k-1) + 2*k := by
    cases k with
    | zero => simp
    | succ l => simp [Nat.mul_add]; omega
  omega

def rotationFieldMap (y : Fin n → Fin k → ℝ) : skewMatrices k →ₗ[ℝ] (Fin n → Fin k → ℝ) where
  toFun A := rField y A.val
  map_add' A B := by funext i p; simp [rField, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by funext i p; simp [rField, Matrix.smul_apply, Finset.mul_sum, mul_assoc]

def symmetricFieldMap (y : Fin n → Fin k → ℝ) :
    LinearMap.ker (traceOnSymm k) →ₗ[ℝ] (Fin n → Fin k → ℝ) where
  toFun A := aField y A.val.val
  map_add' A B := by funext i p; simp [aField, Matrix.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c A := by
    funext i p
    simp only [aField, Submodule.coe_smul, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring

theorem finrank_R (y : Fin n → Fin k → ℝ) (hf : Frame y) (hn : 0 < n) (hk : 0 < k) :
    Module.finrank ℝ (LinearMap.range (rotationFieldMap y)) = k*(k-1)/2 := by
  rw [LinearMap.finrank_range_of_inj, finrank_skewMatrices]
  intro A B h
  exact Subtype.ext (rField_injective y hf hn hk A.val B.val h)

theorem finrank_A (y : Fin n → Fin k → ℝ) (hf : Frame y) (h4 : FourthMoment y)
    (hn : 0 < n) (hk : 0 < k) :
    Module.finrank ℝ (LinearMap.range (symmetricFieldMap y)) = k*(k+1)/2 - 1 := by
  rw [LinearMap.finrank_range_of_inj, finrank_traceFreeSymm hk]
  intro A B h
  apply Subtype.ext
  apply Subtype.ext
  exact aField_injective y hf h4 hn hk A.val.val B.val.val A.val.property B.val.property
    (LinearMap.mem_ker.mp A.property) (LinearMap.mem_ker.mp B.property) h

def rowPairing (y : Fin n → Fin k → ℝ) : (Fin n → Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := ∑ p, y i p * v i p
  map_add' v w := by funext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring

theorem finrank_tangent (y : Fin n → Fin k → ℝ) (hy : UnitRows y) :
    Module.finrank ℝ (LinearMap.ker (rowPairing y)) = n*(k-1) := by
  have hsurj : Function.Surjective (rowPairing y) := by
    intro c
    refine ⟨fun i p => c i * y i p, ?_⟩
    funext i
    change (∑ p, y i p * (c i * y i p)) = c i
    rw [show (∑ p, y i p * (c i * y i p)) = c i * ∑ p, (y i p)^2 by
      simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring, hy i, mul_one]
  have h := (rowPairing y).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have hs : n*(k-1) = n*k-n := Nat.mul_sub_left_distrib n k 1 |>.trans (by simp)
  omega

abbrev traceZeroMatrices (k : ℕ) := LinearMap.ker (Matrix.traceLinearMap (Fin k) ℝ ℝ)

def tangentMoments (y : Fin n → Fin k → ℝ) :
    LinearMap.ker (rowPairing y) →ₗ[ℝ] (Fin k → ℝ) × traceZeroMatrices k where
  toFun v := (Sig v.val, ⟨Mmom y v.val, tr_Mmom_eq_zero y v.val (fun i =>
    congrFun (LinearMap.mem_ker.mp v.property) i)⟩)
  map_add' v w := by
    apply Prod.ext
    · exact Sig_add v.val w.val
    · exact Subtype.ext (Mmom_add y v.val w.val)
  map_smul' c v := by
    apply Prod.ext
    · funext p
      change (∑ i, c * v.val i p) = c * ∑ i, v.val i p
      rw [Finset.mul_sum]
    · apply Subtype.ext
      ext p q
      change (n:ℝ)⁻¹ * (∑ i, (c * v.val i p) * y i q) = c * ((n:ℝ)⁻¹ * ∑ i, v.val i p * y i q)
      simp only [mul_assoc, ← Finset.mul_sum]
      ring

theorem tangentMoments_surjective (y : Fin n → Fin k → ℝ) (hf : Frame y) (h3 : ThirdMoment y)
    (h4 : FourthMoment y) (hn : 0 < n) (hk : 2 ≤ k) : Function.Surjective (tangentMoments y) := by
  rintro ⟨s,m⟩
  let w : Fin k → ℝ := fun p => ((n:ℝ) - n/(k:ℝ))⁻¹ * s p
  let A : MatK k := fun p q => ((k:ℝ)+2) * sdpSymPart m.val p q
  let K : MatK k := fun p q => (k:ℝ) * sdpSkewPart m.val p q
  let v := cField y w + aField y A + rField y K
  have hK (p q : Fin k) : K q p = -K p q := by simp [K, sdpSkewPart_skew m.val p q]
  have hA (p q : Fin k) : A p q = A q p := by simp [A, sdpSymPart_sym m.val p q]
  have htr : ∑ p, A p p = 0 := by
    have hm : ∑ p, m.val p p = 0 := LinearMap.mem_ker.mp m.property
    simp [A, sdpSymPart_diag, ← Finset.mul_sum, hm]
  have ht : IsTangent y v := by
    intro i
    simp only [v, Pi.add_apply, mul_add, Finset.sum_add_distrib, tangent_cField y hf,
      tangent_aField y hf, tangent_rField y K hK, add_zero]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast (show 0 < k by omega).ne'
  have hk2 : (k:ℝ)+2 ≠ 0 := by positivity
  refine ⟨⟨v, LinearMap.mem_ker.mpr (funext ht)⟩, Prod.ext ?_ ?_⟩
  · change Sig (cField y w + aField y A + rField y K) = s
    rw [Sig_add, Sig_add]
    funext p
    simp only [Pi.add_apply, Sig_cField y hf, Sig_aField y hf h3, Sig_rField y hf, add_zero, w]
    rw [← mul_assoc, mul_inv_cancel₀ (decCoeff_ne_zero hn hk), one_mul]
  · apply Subtype.ext
    change Mmom y (cField y w + aField y A + rField y K) = m.val
    rw [Mmom_add, Mmom_add, Mmom_cField y hf h3 w hn', zero_add]
    ext p q
    simp only [Matrix.add_apply, Mmom_aField y hf h3 h4 A hA htr p q hn' hk' hk2,
      Mmom_rField y hf K p q hn' hk']
    have h := sdpSymPart_add_sdpSkewPart m.val p q
    dsimp [A, K]
    simpa only [mul_div_cancel_left₀ _ hk2, mul_div_cancel_left₀ _ hk'] using h

theorem finrank_Z (y : Fin n → Fin k → ℝ) (hf : Frame y) (h3 : ThirdMoment y)
    (h4 : FourthMoment y) (hn : 0 < n) (hk : 2 ≤ k) :
    Module.finrank ℝ (LinearMap.ker (tangentMoments y)) = n*(k-1)-(k*k+k-1) := by
  have htr : Function.Surjective (Matrix.traceLinearMap (Fin k) ℝ ℝ) := by
    intro r
    let p : Fin k := ⟨0, by omega⟩
    refine ⟨Matrix.diagonal (fun i => if i = p then r else 0), ?_⟩
    simp [Matrix.traceLinearMap, Matrix.trace]
  have hm := (Matrix.traceLinearMap (Fin k) ℝ ℝ).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr htr, finrank_top, Module.finrank_self] at hm
  have hfull : Module.finrank ℝ (MatK k) = k*k := by
    change Module.finrank ℝ (Fin k → Fin k → ℝ) = _
    rw [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card]
    simp
  rw [hfull] at hm
  have hz := (tangentMoments y).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (tangentMoments_surjective y hf h3 h4 hn hk), finrank_top,
    Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    finrank_tangent y hf.unit] at hz
  change 1 + Module.finrank ℝ (traceZeroMatrices k) = k*k at hm
  omega

/-- The kernel defining `Z` is the orthogonal complement of the other three blocks
    within the tangent space. -/
theorem tangentMoments_zero_iff (y : Fin n → Fin k → ℝ) (hn : 0 < n)
    (v : LinearMap.ker (rowPairing y)) : tangentMoments y v = 0 ↔
    (∀ b, ipField v.val (cField y b) = 0) ∧
    (∀ K : MatK k, (∀ i j, K j i = -K i j) → ipField v.val (rField y K) = 0) ∧
    (∀ A : MatK k, (∀ i j, A i j = A j i) → (∑ p, A p p = 0) → ipField v.val (aField y A) = 0) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ht : IsTangent y v.val := fun i => congrFun (LinearMap.mem_ker.mp v.property) i
  constructor
  · intro h
    have hs : Sig v.val = 0 := congrArg Prod.fst h
    have hm : Mmom y v.val = 0 := congrArg (fun x => (Prod.snd x).val) h
    exact ⟨ipField_cField_zero y v.val ht hs, fun K _ => ipField_rField_zero y v.val hm hn' K,
      fun A _ _ => ipField_aField_zero y v.val ht hm hn' A⟩
  · rintro ⟨hC, hR, hA⟩
    apply Prod.ext
    · change Sig v.val = 0
      funext p
      have h := vbar_eq_zero y v.val ht hC p
      change (n:ℝ)⁻¹ * (∑ i, v.val i p) = 0 at h
      exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hn')
    · apply Subtype.ext
      change Mmom y v.val = 0
      have hR' (K : MatK k) (hK : ∀ i j, K j i = -K i j) :
          ∑ p, ∑ q, K p q * Wmat y v.val p q = 0 := by
        rw [← ipField_rField_W y v.val K]; exact hR K hK
      have hw : ∀ i j, Wmat y v.val i j = Wmat y v.val j i := sym_of_skew_frob_zero _ hR'
      have hwtr : ∑ p, Wmat y v.val p p = 0 := by
        simp only [Wmat]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun i _ => by simpa only [mul_comm] using ht i
      have hsq := hA (Wmat y v.val) hw hwtr
      rw [ipField_aField_W y v.val _ ht] at hsq
      have hz := sum_sq_double_eq_zero hsq
      ext i j
      change (n:ℝ)⁻¹ * Wmat y v.val i j = 0
      rw [hz i j, mul_zero]

abbrev SpectrumParameters (y : Fin n → Fin k → ℝ) := (Fin k → ℝ) × (skewMatrices k ×
  (LinearMap.ker (traceOnSymm k) × LinearMap.ker (tangentMoments y)))

def spectrumSynthesis (y : Fin n → Fin k → ℝ) (hf : Frame y) :
    SpectrumParameters y →ₗ[ℝ] LinearMap.ker (rowPairing y) where
  toFun x := ⟨cFieldLM y x.1 + rotationFieldMap y x.2.1 + symmetricFieldMap y x.2.2.1 +
    x.2.2.2.val.val, LinearMap.mem_ker.mpr (funext fun i => by
      have hz (i : Fin n) : (∑ p, y i p * x.2.2.2.val.val i p) = 0 :=
        congrFun (LinearMap.mem_ker.mp x.2.2.2.val.property) i
      change ∑ p, y i p * (cField y x.1 i p + rField y x.2.1.val i p +
        aField y x.2.2.1.val.val i p + x.2.2.2.val.val i p) = 0
      simp only [mul_add, Finset.sum_add_distrib, tangent_cField y hf,
        tangent_rField y _ x.2.1.property, tangent_aField y hf, hz, add_zero])⟩
  map_add' x z := by
    apply Subtype.ext
    simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
    abel
  map_smul' c x := by
    apply Subtype.ext
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Submodule.coe_smul, smul_add, RingHom.id_apply]

theorem spectrumSynthesis_bijective (y : Fin n → Fin k → ℝ) (hf : Frame y) (h3 : ThirdMoment y)
    (h4 : FourthMoment y) (hn : 0 < n) (hk : 2 ≤ k) : Function.Bijective (spectrumSynthesis y hf) := by
  have hk' : 0 < k := by omega
  constructor
  · suffices hh : ∀ x : SpectrumParameters y, spectrumSynthesis y hf x = 0 → x = 0 by
      intro s t he
      exact sub_eq_zero.mp (hh (s-t) ((map_sub (spectrumSynthesis y hf) s t).trans
        (sub_eq_zero.mpr he)))
    rintro ⟨c, K, A, z⟩ hm
    have h := congrArg Subtype.val hm
    change cField y c + rField y K.val + aField y A.val.val + z.val.val = 0 at h
    obtain ⟨hzC, hzR, hzA⟩ := (tangentMoments_zero_iff y hn z.val).mp (LinearMap.mem_ker.mp z.property)
    have htrace : ∑ p, A.val.val p p = 0 := LinearMap.mem_ker.mp A.property
    have hcr := C_orth_R y hf c K.val K.property
    have hca := C_orth_A y hf h3 c A.val.val A.val.property htrace
    have hra := R_orth_A y hf K.val A.val.val K.property A.val.property
    have ipField_zero_left (w : Fin n → Fin k → ℝ) : ipField 0 w = 0 := by
      rw [ipField_comm, ipField_zero_right]
    have hc : cField y c = 0 := by
      apply (ipField_self_eq_zero _).mp
      have hh := congrArg (fun w => ipField w (cField y c)) h
      simpa only [ipField_add_left, ipField_zero_left, ipField_comm (rField y K.val) (cField y c), hcr,
        ipField_comm (aField y A.val.val) (cField y c), hca, hzC c, add_zero] using hh
    have hK : rField y K.val = 0 := by
      apply (ipField_self_eq_zero _).mp
      have hh := congrArg (fun w => ipField w (rField y K.val)) h
      simpa only [ipField_add_left, ipField_zero_left, hcr,
        ipField_comm (aField y A.val.val) (rField y K.val), hra, hzR K.val K.property, add_zero, zero_add] using hh
    have ha : aField y A.val.val = 0 := by
      apply (ipField_self_eq_zero _).mp
      have hh := congrArg (fun w => ipField w (aField y A.val.val)) h
      simpa only [ipField_add_left, ipField_zero_left, hca, hra,
        hzA A.val.val A.val.property htrace, add_zero, zero_add] using hh
    have hz : z.val.val = 0 := by simpa only [hc, hK, ha, zero_add] using h
    have hc' : c = 0 := (cField_injective y hf hn (by omega) c 0)
      (hc.trans (map_zero (cFieldLM y)).symm)
    have hK' : K = 0 := Subtype.ext <| rField_injective y hf hn hk' _ _
      (hK.trans (map_zero (rotationFieldMap y)).symm)
    have ha' : A = 0 := Subtype.ext <| Subtype.ext <| aField_injective y hf h4 hn hk' _ _
      A.val.property (by simp) htrace (by simp [trMat]) (ha.trans (map_zero (symmetricFieldMap y)).symm)
    have hz' : z = 0 := Subtype.ext (Subtype.ext hz)
    simp [hc', hK', ha', hz']
  · intro v
    have ht : IsTangent y v.val := fun i => congrFun (LinearMap.mem_ker.mp v.property) i
    let K : skewMatrices k := ⟨decKs y v.val, decKs_skew y v.val⟩
    let A : LinearMap.ker (traceOnSymm k) :=
      ⟨⟨decAs y v.val, decAs_sym y v.val⟩, decAs_tr y v.val ht⟩
    let z : LinearMap.ker (rowPairing y) := ⟨decZ y v.val,
      LinearMap.mem_ker.mpr (funext (tangent_decZ y hf v.val ht))⟩
    have hz : z ∈ LinearMap.ker (tangentMoments y) := LinearMap.mem_ker.mpr (Prod.ext
      (Sig_decZ y hf h3 v.val hn hk) (Subtype.ext (Mmom_decZ y hf h3 h4 v.val hn hk ht)))
    refine ⟨(decB y v.val, K, A, ⟨z,hz⟩), Subtype.ext ?_⟩
    change cField y (decB y v.val) + rField y (decKs y v.val) + aField y (decAs y v.val) +
      decZ y v.val = v.val
    calc
      _ = decW y v.val + decZ y v.val := by rw [decW_apply]; abel
      _ = _ := dec_add_eq y v.val

def spectrumEquiv (y : Fin n → Fin k → ℝ) (hf : Frame y) (h3 : ThirdMoment y)
    (h4 : FourthMoment y) (hn : 0 < n) (hk : 2 ≤ k) :
    SpectrumParameters y ≃ₗ[ℝ] LinearMap.ker (rowPairing y) :=
  LinearEquiv.ofBijective _ (spectrumSynthesis_bijective y hf h3 h4 hn hk)

private def spectralDiagonal (y : Fin n → Fin k → ℝ) (a : ℝ) : Module.End ℝ (SpectrumParameters y) :=
  ((2 * lamC a k) • LinearMap.id).prodMap <| ((0:ℝ) • (LinearMap.id : Module.End ℝ (skewMatrices k))).prodMap <|
    ((2 * lamA k) • LinearMap.id).prodMap ((-2 : ℝ) • LinearMap.id)

/-- Full Hessian on the tangent space, represented in the direct-sum decomposition. -/
def momentFrameHessian (y : Fin n → Fin k → ℝ) (hf : Frame y) (h3 : ThirdMoment y)
    (h4 : FourthMoment y) (hn : 0 < n) (hk : 2 ≤ k) (a : ℝ) :
    Module.End ℝ (LinearMap.ker (rowPairing y)) :=
  (spectrumEquiv y hf h3 h4 hn hk).conj (spectralDiagonal y a)

theorem momentFrameHessian_apply (y : Fin n → Fin k → ℝ) (hf : Frame y) (h3 : ThirdMoment y)
    (h4 : FourthMoment y) (hn : 0 < n) (hk : 2 ≤ k) (a : ℝ) (ha : a ≠ 0)
    (v : LinearMap.ker (rowPairing y)) :
    (momentFrameHessian y hf h3 h4 hn hk a v).val = (2:ℝ) • Lop y v.val a := by
  let e := spectrumEquiv y hf h3 h4 hn hk
  obtain ⟨⟨c,K,A,z⟩,rfl⟩ := e.surjective v
  have hk' : 0 < k := by omega
  have hzT : IsTangent y z.val.val := fun i => congrFun (LinearMap.mem_ker.mp z.val.property) i
  obtain ⟨hzC,hzR,hzA⟩ := (tangentMoments_zero_iff y hn z.val).mp (LinearMap.mem_ker.mp z.property)
  have hA : ∑ p, A.val.val p p = 0 := LinearMap.mem_ker.mp A.property
  have hactC : Lop y (cField y c) a = lamC a k • cField y c := by
    funext i p
    exact Lop_Pb y hf h3 c a hk' hn i p
  have hactK : Lop y (rField y K.val) a = 0 := by
    funext i p
    exact Lop_skew y hf K.val K.property a hk' hn i p
  have hactA : Lop y (aField y A.val.val) a = lamA k • aField y A.val.val := by
    funext i p
    exact Lop_PAy_of_fourth y hf h3 h4 A.val.val A.val.property hA a hk' hn i p
  have hactZ : Lop y z.val.val a = -z.val.val := by
    funext i
    exact Lop_Z y hf h3 h4 z.val.val a ha hk' hn hzT hzC hzR hzA i
  change ((e.conj (spectralDiagonal y a)) (e (c,K,A,z))).val = _
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
  change cFieldLM y ((2 * lamC a k) • c) + rotationFieldMap y ((0:ℝ) • K) +
    symmetricFieldMap y ((2 * lamA k) • A) + ((-2:ℝ) • z).val.val =
    (2:ℝ) • Lop y (cField y c + rField y K.val + aField y A.val.val + z.val.val) a
  rw [Lop_add, Lop_add, Lop_add, hactC, hactK, hactA, hactZ]
  simp only [map_smul, map_zero, zero_smul, Submodule.coe_smul, Submodule.coe_neg, add_zero, smul_add, smul_smul, smul_neg,
    neg_smul, cFieldLM, symmetricFieldMap, LinearMap.coe_mk, AddHom.coe_mk]

private theorem charpoly_scalar (E : Type*) [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (t : ℝ) : (t • (LinearMap.id : Module.End ℝ E)).charpoly =
    (Polynomial.X - Polynomial.C t) ^ Module.finrank ℝ E := by
  let b := Module.finBasis ℝ E
  rw [← LinearMap.charpoly_toMatrix _ b, map_smul, LinearMap.toMatrix_id,
    Matrix.smul_one_eq_diagonal, Matrix.charpoly_diagonal]
  simp

private theorem charpoly_four_scalar_blocks {P Q R S T : Type*}
    [AddCommGroup P] [Module ℝ P] [Module.Finite ℝ P]
    [AddCommGroup Q] [Module ℝ Q] [Module.Finite ℝ Q]
    [AddCommGroup R] [Module ℝ R] [Module.Finite ℝ R]
    [AddCommGroup S] [Module ℝ S] [Module.Finite ℝ S]
    [AddCommGroup T] [Module ℝ T] [Module.Finite ℝ T]
    (e : (P × (Q × (R × S))) ≃ₗ[ℝ] T) (a b c d : ℝ) :
    (e.conj (((a • (LinearMap.id : Module.End ℝ P)).prodMap
      ((b • LinearMap.id).prodMap ((c • LinearMap.id).prodMap (d • LinearMap.id)))))).charpoly =
    (Polynomial.X - Polynomial.C a)^Module.finrank ℝ P *
    (Polynomial.X - Polynomial.C b)^Module.finrank ℝ Q *
    (Polynomial.X - Polynomial.C c)^Module.finrank ℝ R *
    (Polynomial.X - Polynomial.C d)^Module.finrank ℝ S := by
  rw [LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap, LinearMap.charpoly_prodMap,
    LinearMap.charpoly_prodMap, charpoly_scalar, charpoly_scalar, charpoly_scalar, charpoly_scalar]
  simp [mul_assoc]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- The exact characteristic polynomial records all geometric block sizes, even at
    parameters where eigenvalues coincide. -/
theorem momentFrameHessian_charpoly (y : Fin n → Fin k → ℝ) (hf : Frame y)
    (h3 : ThirdMoment y) (h4 : FourthMoment y) (hn : 0 < n) (hk : 2 ≤ k) (a : ℝ) :
    (momentFrameHessian y hf h3 h4 hn hk a).charpoly =
      (Polynomial.X - Polynomial.C (2 * lamC a k))^k * Polynomial.X^(k*(k-1)/2) *
      (Polynomial.X - Polynomial.C (-4/((k:ℝ)+2)))^(k*(k+1)/2-1) *
      (Polynomial.X - Polynomial.C (-2))^(n*(k-1)-(k*k+k-1)) := by
  have hA : 2 * lamA k = -4 / ((k:ℝ)+2) := by
    unfold lamA
    field_simp
    ring
  have h := charpoly_four_scalar_blocks (P := Fin k → ℝ) (Q := skewMatrices k)
    (R := LinearMap.ker (traceOnSymm k)) (S := LinearMap.ker (tangentMoments y))
    (T := LinearMap.ker (rowPairing y)) (spectrumEquiv y hf h3 h4 hn hk) (2*lamC a k) 0 (2*lamA k) (-2)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, finrank_skewMatrices,
    finrank_traceFreeSymm (by omega : 0 < k), finrank_Z y hf h3 h4 hn hk] at h
  exact h.trans (by rw [hA]; simp)

#print axioms finrank_R
#print axioms finrank_A
#print axioms finrank_tangent
#print axioms finrank_Z
#print axioms tangentMoments_zero_iff
#print axioms spectrumSynthesis_bijective
#print axioms momentFrameHessian_apply
#print axioms momentFrameHessian_charpoly

end
end SDPFormal
