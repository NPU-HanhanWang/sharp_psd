import Audit11.Cube.CubeTangent
import Audit11.Cube.WeightedCube

/-!
Module `Audit11.Cube.CubeDispersion`: Dispersion estimates on the cube.

See `Audit11/Cube/README.md` for the group layout.
-/

open Finset Filter
open scoped Topology
noncomputable section
namespace Paper11

variable {k : ℕ}

private def eNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖

private theorem eNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ eNorm v := norm_nonneg _

private theorem eNorm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) : eNorm v ^ 2 = ∑ i, (v i)^2 :=
  EuclideanSpace.real_norm_sq_eq _

private theorem eNorm_eq (v : Fin k → ℝ) : eNorm v = Real.sqrt (energy v) := by
  unfold energy
  rw [← eNorm_sq v, Real.sqrt_sq (eNorm_nonneg v)]

private theorem eNorm_add_le {ι : Type*} [Fintype ι] (v w : ι → ℝ) :
    eNorm (v+w) ≤ eNorm v + eNorm w := norm_add_le _ _

private theorem eNorm_sub_le {ι : Type*} [Fintype ι] (v w : ι → ℝ) :
    eNorm (v-w) ≤ eNorm v + eNorm w := norm_sub_le _ _

private theorem eNorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (v : ι → ℝ) :
    eNorm (c • v) = |c| * eNorm v := norm_smul c _

private theorem eNorm_of_sq_bound {ι : Type*} [Fintype ι] (v : ι → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (h : ∑ i, (v i)^2 ≤ R^2) : eNorm v ≤ R :=
  (sq_le_sq₀ (eNorm_nonneg v) hR).mp ((eNorm_sq v) ▸ h)

private theorem matrix_action_sq_bound (m : Fin k → Fin k → ℝ) (v : Fin k → ℝ) :
    energy (fun i => ∑ j, m i j * v j) ≤ (∑ i, energy (m i)) * energy v := by
  unfold energy
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ (m i) v

private theorem coeff_sub_rows (x y : Cube k → Fin k → ℝ) (A : Finset (Fin k)) :
    coeff (x-y) A = coeff x A - coeff y A := by
  funext p
  exact four_sub (fun s => x s p) (fun s => y s p) A

theorem weighted_coeff (w : Fin k → ℝ) (A : Finset (Fin k)) (p : Fin k) :
    coeff (weighted w) A p = if A = {p} then Real.sqrt (w p) else 0 := by
  change four (fun s => sgn (s p) * Real.sqrt (w p)) A = _
  rw [show (fun s : Cube k => sgn (s p) * Real.sqrt (w p)) =
    fun s => Real.sqrt (w p) * chi {p} s from funext fun s => by simp [chi, mul_comm]]
  rw [four_scale, four_character]
  simp [mul_ite]

theorem weighted_mean_zero (p : Fin k → ℝ) : coeff (weighted p) ∅ = 0 := by
  funext p
  simp [weighted_coeff]

theorem weighted_degreeOne (w : Fin k → ℝ) : degreeOne (weighted w) = weighted w := by
  funext s p
  change (∑ i, sgn (s i) * coeff (weighted w) {i} p) = sgn (s p) * Real.sqrt (w p)
  simp [weighted_coeff, mul_ite]

private theorem balanced_coeff (A : Finset (Fin k)) (p : Fin k) :
    coeff (balanced k) A p = if A = {p} then Real.sqrt (1/(k:ℝ)) else 0 :=
  weighted_coeff _ _ _

theorem balanced_mean_zero (k : ℕ) : coeff (balanced k) ∅ = 0 := weighted_mean_zero _

theorem balanced_degreeOne (k : ℕ) : degreeOne (balanced k) = balanced k := weighted_degreeOne _

private def coefficientError (x y : Cube k → Fin k → ℝ) (l : Fin k) : Fin k → ℝ :=
  coeff (x - y) {l}

private theorem near_coeff_bounds (x y : Cube k → Fin k → ℝ) (ε : ℝ) (hy : coeff y ∅ = 0)
    (hnear : nearCube ε x y) : 0 ≤ ε ∧ eNorm (coeff x ∅) ≤ ε ∧
    (∑ l, energy (coefficientError x y l)) ≤ ε^2 := by
  have he : 0 ≤ ε := (Real.sqrt_nonneg _).trans (hnear (fun _ => true))
  have hpt (s : Cube k) : energy ((x-y) s) ≤ ε^2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) he).mpr (hnear s)
    rw [Real.sq_sqrt (energy_nonneg _)] at h
    exact h
  have htotal : (∑ A, energy (coeff (x-y) A)) ≤ ε^2 := by
    rw [← energy_parseval (x-y)]
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^k)).mpr
    calc
      _ ≤ ∑ _ : Cube k, ε^2 := Finset.sum_le_sum fun s _ => hpt s
      _ = _ := by simp [Fintype.card_pi, mul_comm]
  rw [split_degrees] at htotal
  have hh : 0 ≤ higher (x-y) := higher_nonneg _
  have hm : 0 ≤ energy (coeff (x-y) ∅) := energy_nonneg _
  have hE : 0 ≤ ∑ l, energy (coefficientError x y l) := Finset.sum_nonneg fun _ _ => energy_nonneg _
  have hmean : coeff (x-y) ∅ = coeff x ∅ := by simp [coeff_sub_rows, hy]
  change energy (coeff (x-y) ∅) + (∑ l, energy (coefficientError x y l)) +
    higher (x-y) ≤ ε^2 at htotal
  rw [hmean] at htotal hm
  refine ⟨he, eNorm_of_sq_bound _ he ?_, by linarith⟩
  change energy (coeff x ∅) ≤ _
  linarith

private theorem higherResidual_energy (x : Cube k → Fin k → ℝ) :
    (∑ s, energy (higherResidual x s)) / (2:ℝ)^k = higher x := by
  rw [energy_parseval]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases ha : 2 ≤ A.card <;> simp [energy, higherResidual_coeff, ha]

private theorem higherResidual_near_degreeOne (x y : Cube k → Fin k → ℝ) (ε : ℝ)
    (hy : coeff y ∅ = 0) (hy1 : degreeOne y = y) (hnear : nearCube ε x y) (s : Cube k) :
    eNorm (higherResidual x s) ≤ (2 + Real.sqrt k) * ε := by
  obtain ⟨he,hb,hE⟩ := near_coeff_bounds x y ε hy hnear
  let d := x-y
  let t : Fin k → ℝ := fun l => sgn (s l)
  let u : Fin k → ℝ := fun p => ∑ l, coefficientError x y l p * t l
  have hu : eNorm u ≤ Real.sqrt k * ε := by
    have hex : (∑ p, energy (fun l => coefficientError x y l p)) = ∑ l, energy (coefficientError x y l) := by
      unfold energy
      exact Finset.sum_comm
    have ht : energy t = k := by simp [energy, t, sgn_square]
    have hh := matrix_action_sq_bound (fun p l => coefficientError x y l p) t
    rw [hex, ht] at hh
    apply eNorm_of_sq_bound _ (by positivity)
    change energy u ≤ _
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), mul_comm (k:ℝ)]
    exact hh.trans (mul_le_mul_of_nonneg_right hE (Nat.cast_nonneg k))
  have hrow : higherResidual x s = d s - coeff x ∅ - u := by
    funext p
    have hh : u p = degreeOne x s p - y s p := by
      have hbal := congrFun (congrFun hy1 s) p
      rw [← hbal]
      simp only [u, t, coefficientError, coeff_sub_rows, Pi.sub_apply,
        mul_comm _ (sgn (s _)), mul_sub, Finset.sum_sub_distrib, degreeOne]
    simp only [higherResidual, residual, Pi.sub_apply, d, hh]
    ring
  have hd : eNorm (d s) ≤ ε := by rw [eNorm_eq]; exact hnear s
  rw [hrow]
  linarith [eNorm_sub_le (d s - coeff x ∅) u, eNorm_sub_le (d s) (coeff x ∅)]

private def residualSingletons (x : Cube k → Fin k → ℝ) (i : Fin k) : ℝ :=
  four (fun s => energy (higherResidual x s)) {i}

private theorem residual_singletons_bound (x y : Cube k → Fin k → ℝ) (ε : ℝ)
    (hy : coeff y ∅ = 0) (hy1 : degreeOne y = y) (hnear : nearCube ε x y) :
    eNorm (residualSingletons x) ≤ (2+Real.sqrt k)*ε*Real.sqrt (higher x) := by
  let R := (2+Real.sqrt k)*ε
  let f := fun s => energy (higherResidual x s)
  have hε : 0 ≤ ε := (near_coeff_bounds x y ε hy hnear).1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hpt (s : Cube k) : f s ≤ R^2 := by
    have h := (sq_le_sq₀ (eNorm_nonneg _) hR).mpr (higherResidual_near_degreeOne x y ε hy hy1 hnear s)
    simpa only [eNorm_sq, f, energy] using h
  have hs := parseval_pair f f (k := k)
  simp only [← pow_two] at hs
  rw [split_degrees] at hs
  have hn : (0:ℝ) < 2^k := by positivity
  have hsum : (∑ s, (f s)^2)/(2:ℝ)^k ≤ R^2 * higher x := by
    have hh : (∑ s, (f s)^2) ≤ R^2 * ∑ s, f s := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right (hpt s) (energy_nonneg (higherResidual x s))
    have hr := higherResidual_energy x
    change (∑ s, f s)/(2:ℝ)^k = higher x at hr
    rw [← hr, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hh hn.le
  have h0 : 0 ≤ four f ∅ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ∑ A : Finset (Fin k), if 2 ≤ A.card then four f A ^ 2 else 0 :=
    Finset.sum_nonneg fun _ _ => by split <;> positivity
  apply eNorm_of_sq_bound _ (mul_nonneg hR (Real.sqrt_nonneg _))
  change (∑ i, (four f {i})^2) ≤ (R * Real.sqrt (higher x))^2
  rw [mul_pow, Real.sq_sqrt (higher_nonneg x)]
  linarith

private def degreeTwoLinear (x : Cube k → Fin k → ℝ) (u : Fin k → Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ l ∈ (univ : Finset (Fin k)).erase i, ∑ p, u l p * coeff x {i,l} p

private theorem degreeTwo_error_bound (x y : Cube k → Fin k → ℝ) (ε : ℝ) (hk : 2 ≤ k)
    (hy : coeff y ∅ = 0) (hnear : nearCube ε x y) :
    eNorm (degreeTwoLinear x (coefficientError x y)) ≤
      Real.sqrt ((k:ℝ)-1)*ε*Real.sqrt (higher x) := by
  let E := coefficientError x y
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  obtain ⟨he, _, hE⟩ := near_coeff_bounds x y ε hy hnear
  let b (i l : Fin k) := ∑ p, E l p * coeff x {i,l} p
  have hrow (i l : Fin k) : (b i l)^2 ≤ energy (E l) * energy (coeff x {i,l}) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hsum (i : Fin k) : (degreeTwoLinear x E i)^2 ≤ ((k:ℝ)-1) *
      ∑ l ∈ (univ : Finset (Fin k)).erase i, energy (E l) * energy (coeff x {i,l}) :=
    (cube_offdiag_sum_sq_le b (by omega) i).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hrow i l) (sub_nonneg.mpr hkR))
  have hslots := cube_degree_two_slots_le (fun A l => energy (E l) * energy (coeff x A))
    (fun A l => mul_nonneg (energy_nonneg (E l)) (energy_nonneg (coeff x A)))
  have hprod : (∑ A : Finset (Fin k), if 2 ≤ A.card then
      ∑ l, energy (E l) * energy (coeff x A) else 0) = (∑ l, energy (E l))*higher x := by
    simp only [higher, mul_sum, sum_mul]
    exact Finset.sum_congr rfl fun A _ => by split <;> simp
  rw [hprod] at hslots
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin k))) => hsum i)
  simp only [← Finset.mul_sum] at hh
  apply eNorm_of_sq_bound _ (by positivity)
  simp only [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hkR), Real.sq_sqrt (higher_nonneg x)]
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (hslots.trans (mul_le_mul_of_nonneg_right hE (higher_nonneg x))) (sub_nonneg.mpr hkR))

private theorem degreeTwo_balanced_bound (x : Cube k → Fin k → ℝ) (hk : 2 ≤ k) :
    eNorm (degreeTwoLinear x (fun l => coeff (balanced k) {l})) ≤
      Real.sqrt (1/(k:ℝ)) * Real.sqrt ((k:ℝ)-1) * Real.sqrt (higher x) := by
  let c := Real.sqrt (1/(k:ℝ))
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hh (i : Fin k) : degreeTwoLinear x (fun l => coeff (balanced k) {l}) i =
      c * ∑ l ∈ (univ : Finset (Fin k)).erase i, coeff x {i,l} l := by
    simp [degreeTwoLinear, balanced_coeff, c, ite_mul, mul_sub, Finset.mul_sum]
  have hrow (i : Fin k) : (degreeTwoLinear x (fun l => coeff (balanced k) {l}) i)^2 ≤
      c^2 * (((k:ℝ)-1) * ∑ l ∈ (univ : Finset (Fin k)).erase i, (coeff x {i,l} l)^2) := by
    rw [hh, mul_pow]
    exact mul_le_mul_of_nonneg_left (cube_offdiag_sum_sq_le (fun i l => coeff x {i,l} l) (by omega) i)
      (sq_nonneg c)
  have hsum := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin k))) => hrow i)
  simp only [← Finset.mul_sum] at hsum
  apply eNorm_of_sq_bound _ (by positivity)
  simp only [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hkR), Real.sq_sqrt (higher_nonneg x)]
  change _ ≤ c^2 * ((k:ℝ)-1) * higher x
  rw [mul_assoc]
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cube_degree_two_slot_bound x) (sub_nonneg.mpr hkR)) (sq_nonneg c))

private theorem dispersion_from_base (x y : Cube k → Fin k → ℝ) (hk : 2 ≤ k) (hx : sphere x)
    (hy : coeff y ∅ = 0) (hy1 : degreeOne y = y) (ε c q : ℝ) (hnear : nearCube ε x y)
    (hbase : c * eNorm (coeff x ∅) ≤ eNorm (fun i : Fin k => ∑ p, coeff y {i} p * coeff x ∅ p))
    (hquad : eNorm (degreeTwoLinear x (fun l => coeff y {l})) ≤ q * Real.sqrt (higher x)) :
    (c-ε)*eNorm (coeff x ∅) ≤
      (q + Real.sqrt ((k:ℝ)-1)*ε + ((2+Real.sqrt k)*ε)/2)*Real.sqrt (higher x) := by
  obtain ⟨he, _, hE⟩ := near_coeff_bounds x y ε hy hnear
  let d := Real.sqrt (k:ℝ)
  let S := Real.sqrt ((k:ℝ)-1)
  let H := Real.sqrt (higher x)
  let b := coeff x ∅
  let U := fun l : Fin k => coeff x {l}
  let U₀ := fun l : Fin k => coeff y {l}
  let E := coefficientError x y
  let transposeAction (a : Fin k → Fin k → ℝ) := fun i : Fin k => ∑ p, a i p * b p
  have hU (i p : Fin k) : U i p = U₀ i p + E i p := by
    simp [U, U₀, E, coefficientError, coeff_sub_rows]
  have hvec : transposeAction U₀ = transposeAction U - transposeAction E := by
    funext i
    simp only [Pi.sub_apply, transposeAction, hU, add_mul, Finset.sum_add_distrib]
    ring
  have hEb : eNorm (transposeAction E) ≤ ε * eNorm b := by
    apply eNorm_of_sq_bound _ (mul_nonneg he (eNorm_nonneg b))
    rw [mul_pow, eNorm_sq]
    exact (matrix_action_sq_bound E b).trans (mul_le_mul_of_nonneg_right hE (energy_nonneg b))
  have hleft : c * eNorm b ≤ eNorm (transposeAction U) + ε*eNorm b := by
    have h := eNorm_sub_le (transposeAction U) (transposeAction E)
    rw [← hvec] at h
    exact hbase.trans (h.trans (add_le_add le_rfl hEb))
  have ht : degreeTwoLinear x U = degreeTwoLinear x U₀ + degreeTwoLinear x E := by
    funext i
    simp only [degreeTwoLinear, Pi.add_apply, hU, add_mul, Finset.sum_add_distrib]
  have horig (i : Fin k) : transposeAction U i + degreeTwoLinear x U i + residualSingletons x i / 2 = 0 := by
    have h := cube_walsh_singleton x hx i
    have hsum : (∑ l : Fin k, if l = i then 0 else ∑ p, coeff x {l} p * coeff x {i,l} p) =
        degreeTwoLinear x U i := by
      unfold degreeTwoLinear U
      rw [show (univ : Finset (Fin k)).erase i = univ.filter (fun l => l ≠ i) by ext l; simp,
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun l _ => by by_cases hl : l = i <;> simp [hl]
    rw [hsum] at h
    simpa only [transposeAction, U, b, residualSingletons, mul_comm (b _) (U _ _)] using
      (show (∑ p, b p * U i p) + degreeTwoLinear x U i + residualSingletons x i / 2 = 0 from h)
  have hrhs : transposeAction U = -(degreeTwoLinear x U + (1/2:ℝ) • residualSingletons x) := by
    funext i
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [horig i]
  have hU_b : eNorm (transposeAction U) ≤ (q + S*ε + ((2+d)*ε)/2)*H := by
    have h₁ := eNorm_add_le (degreeTwoLinear x U) ((1/2:ℝ) • residualSingletons x)
    have h₂ := eNorm_add_le (degreeTwoLinear x U₀) (degreeTwoLinear x E)
    rw [← ht] at h₂
    rw [eNorm_smul, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))] at h₁
    have h₃ : eNorm (transposeAction U) = eNorm (degreeTwoLinear x U + (1/2:ℝ) • residualSingletons x) := by
      rw [hrhs]
      exact norm_neg _
    have h₄ : eNorm (degreeTwoLinear x U₀) ≤ q*H := hquad
    have h₅ : eNorm (degreeTwoLinear x E) ≤ S*ε*H := degreeTwo_error_bound x y ε hk hy hnear
    have h₆ : eNorm (residualSingletons x) ≤ (2+d)*ε*H := residual_singletons_bound x y ε hy hy1 hnear
    rw [h₃]
    linarith
  linarith

/-- The full quantitative inequality of Theorem 5.4 with exactly the stated constants. -/
theorem cube_mean_dispersion : meanDispersion := by
  intro k hk ε x hx hnear hε
  change nearCube ε x (balanced k) at hnear
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let d := Real.sqrt (k:ℝ)
  let S := Real.sqrt ((k:ℝ)-1)
  let c := Real.sqrt (1/(k:ℝ))
  let H := Real.sqrt (higher x)
  let b := coeff x ∅
  have hd : 0 < d := Real.sqrt_pos.mpr hkR
  have hd2 : d^2 = k := Real.sq_sqrt hkR.le
  have hc : c = 1/d := by simp [c, d, Real.sqrt_div]
  have hcd : d*c = 1 := by rw [hc, mul_one_div_cancel hd.ne']
  have hden : 0 < 1-d*ε := by
    have h := (lt_div_iff₀ hd).mp hε
    linarith
  have hbase : (fun i : Fin k => ∑ p, coeff (balanced k) {i} p * b p) = c • b := by
    funext i
    simp [balanced_coeff, c, ite_mul]
  have hbal : c * eNorm b ≤ eNorm (fun i : Fin k => ∑ p, coeff (balanced k) {i} p * b p) := by
    rw [hbase, eNorm_smul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hfin := dispersion_from_base x (balanced k) hk hx (balanced_mean_zero k) (balanced_degreeOne k)
    ε c (c*S) hnear hbal (degreeTwo_balanced_bound x hk)
  change (c-ε)*eNorm b ≤ (c*S + S*ε + ((2+d)*ε)/2)*H at hfin
  have hh := mul_le_mul_of_nonneg_left hfin hd.le
  have hfactor : d*(c-ε) = 1-d*ε := by linear_combination hcd
  have hconst : d*(c*S + S*ε + ((2+d)*ε)/2) = S + Ck k * ε := by
    unfold Ck
    rw [Real.sqrt_mul hkR.le]
    change _ = S + (d*S+d+(k:ℝ)/2)*ε
    linear_combination S * hcd + (ε/2) * hd2
  have hout : (1-d*ε)*eNorm b ≤ (S+Ck k*ε)*H := by
    simpa only [← mul_assoc, hfactor, hconst] using hh
  rw [← eNorm_eq]
  change eNorm b ≤ ((S+Ck k*ε)/(1-d*ε))*H
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hden).mpr (by simpa only [mul_comm (eNorm b)] using hout)

private theorem flat_iff_higher_zero_near_base (x y : Cube k → Fin k → ℝ) (hx : sphere x)
    (hy : coeff y ∅ = 0) (ε M : ℝ) (hnear : nearCube ε x y)
    (hdiag : ∀ i, ε < coeff y {i} i) (hb : eNorm (coeff x ∅) ≤ M * Real.sqrt (higher x)) :
    flat x ↔ higher x = 0 := by
  constructor
  · rintro ⟨u, _, _, _, hu⟩
    apply higher_zero_of_affine x 0 u
    simpa using hu
  · intro hh
    rw [hh, Real.sqrt_zero, mul_zero] at hb
    have hmean : coeff x ∅ = 0 := (energy_zero_iff _).mp (by
      unfold energy
      rw [← eNorm_sq (coeff x ∅), le_antisymm hb (eNorm_nonneg _)]; norm_num)
    obtain ⟨_, ho, hn⟩ := affine_cube_coefficients_orthogonal x hx hh
    let u : Mat k k := fun i p => coeff x {i} p
    refine ⟨u, ?_, ho, ?_, ?_⟩
    · intro i
      have hnonneg := energy_nonneg (u i)
      by_contra! h
      have hzero : u i = 0 := (energy_zero_iff _).mp (h.antisymm hnonneg)
      obtain ⟨he, _, hE⟩ := near_coeff_bounds x y ε hy hnear
      let c := coeff y {i} i
      let E := coefficientError x y
      have hslot : (E i i)^2 ≤ energy (E i) :=
        Finset.single_le_sum (fun j _ => sq_nonneg (E i j)) (mem_univ i)
      have hcol : energy (E i) ≤ ∑ l, energy (E l) :=
        Finset.single_le_sum (fun j _ => energy_nonneg (E j)) (mem_univ i)
      have hh : coeff x {i} i = 0 := congrFun hzero i
      have hp : E i i = -c := by simp [E, coefficientError, coeff_sub_rows, hh, c]
      rw [hp, neg_sq] at hslot
      have hlt : ε < c := hdiag i
      exact (not_le_of_gt ((sq_lt_sq₀ he (he.trans hlt.le)).mpr hlt))
        (hslot.trans (hcol.trans hE))
    · simpa [hmean, energy] using hn
    · intro s p
      simpa [hmean, degreeOne, u] using affine_of_higher_zero x hh s p

private theorem flat_iff_higher_zero_near (x : Cube k → Fin k → ℝ) (hx : sphere x) (hk : 2 ≤ k)
    (ε : ℝ) (hnear : nearCube ε x (balanced k)) (hsmall : ε < 1/Real.sqrt k) :
    flat x ↔ higher x = 0 := by
  refine flat_iff_higher_zero_near_base x (balanced k) hx (balanced_mean_zero k) ε (Kk k ε) hnear ?_ ?_
  · intro i
    simpa [balanced_coeff, Real.sqrt_div] using hsmall
  · rw [eNorm_eq]
    exact cube_mean_dispersion k hk ε x hx hnear hsmall

theorem flat_mean_zero (x : Cube k → Fin k → ℝ) (hf : flat x) : coeff x ∅ = 0 := by
  obtain ⟨u, _, _, _, hu⟩ := hf
  funext p
  change four (fun s => x s p) ∅ = 0
  have hrow : (fun s => x s p) = fun s => ∑ l, u l p * chi {l} s := by
    funext s
    simp [hu, chi, mul_comm]
  rw [hrow, four_sum]
  simp only [four_scale, four_character]
  exact Finset.sum_eq_zero fun l _ => by simp

private theorem flat_higher_zero (x : Cube k → Fin k → ℝ) (hf : flat x) : higher x = 0 := by
  obtain ⟨u, _, _, _, hu⟩ := hf
  exact higher_zero_of_affine x 0 u (by simpa using hu)

theorem flat_degreeOne (x : Cube k → Fin k → ℝ) (hf : flat x) : degreeOne x = x := by
  funext s p
  simpa only [flat_mean_zero x hf, Pi.zero_apply, zero_add] using
    (affine_of_higher_zero x (flat_higher_zero x hf) s p).symm

private theorem flat_value (x : Cube k → Fin k → ℝ) (hx : sphere x) (hf : flat x) (a : ℝ) :
    cubeValue a x = 1 := by
  simp [value_dispersion x hx, flat_mean_zero x hf, flat_higher_zero x hf, energy]

private theorem degreeTwo_weighted_bound (x : Cube k → Fin k → ℝ) (p : Fin k → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) (μ : ℝ) (hμ : μ ≤ 1) (hmin : ∀ j, μ ≤ p j) :
    eNorm (degreeTwoLinear x (fun l => coeff (weighted p) {l})) ≤
      Real.sqrt (1-μ) * Real.sqrt (higher x) := by
  have hrow (i : Fin k) : degreeTwoLinear x (fun l => coeff (weighted p) {l}) i =
      ∑ l ∈ (univ : Finset (Fin k)).erase i, Real.sqrt (p l) * coeff x {i,l} l := by
    unfold degreeTwoLinear
    exact Finset.sum_congr rfl fun l _ => by simp [weighted_coeff, ite_mul]
  have hsumw (i : Fin k) : ∑ l ∈ (univ : Finset (Fin k)).erase i, p l = 1 - p i := by
    have h := Finset.sum_erase_add (univ : Finset (Fin k)) p (mem_univ i)
    rw [hsum] at h
    linarith
  have hcs (i : Fin k) : (degreeTwoLinear x (fun l => coeff (weighted p) {l}) i)^2 ≤
      (1-μ) * ∑ l ∈ (univ : Finset (Fin k)).erase i, (coeff x {i,l} l)^2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ.erase i) (fun l => Real.sqrt (p l))
      (fun l => coeff x {i,l} l)
    simp only [Real.sq_sqrt (hp _)] at h
    rw [hsumw] at h
    rw [hrow]
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith [hmin i]) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin k))) => hcs i)
  rw [← Finset.mul_sum] at h
  apply eNorm_of_sq_bound _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hμ), Real.sq_sqrt (higher_nonneg x)]
  exact h.trans (mul_le_mul_of_nonneg_left (cube_degree_two_slot_bound x) (sub_nonneg.mpr hμ))

/-- A local bound at a weighted cube, with `μ` any positive lower bound on the weights. -/
def weightedDispersionFactor (k : ℕ) (μ ε : ℝ) : ℝ :=
  (Real.sqrt (1-μ) + Real.sqrt ((k:ℝ)-1)*ε + ((2+Real.sqrt k)*ε)/2) / (Real.sqrt μ-ε)

theorem weighted_cube_mean_dispersion (x : Cube k → Fin k → ℝ) (hk : 2 ≤ k) (hx : sphere x)
    (p : Fin k → ℝ) (hsum : ∑ j, p j = 1) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hmin : ∀ j, μ ≤ p j)
    (ε : ℝ) (hnear : nearCube ε x (weighted p)) (hε : ε < Real.sqrt μ) :
    Real.sqrt (energy (coeff x ∅)) ≤ weightedDispersionFactor k μ ε * Real.sqrt (higher x) := by
  let b := coeff x ∅
  have hp (j : Fin k) : 0 ≤ p j := hμ.le.trans (hmin j)
  have hact : (fun i : Fin k => ∑ j, coeff (weighted p) {i} j * b j) = fun i => Real.sqrt (p i)*b i := by
    funext i
    simp [weighted_coeff, ite_mul]
  have hlower : Real.sqrt μ * eNorm b ≤ eNorm (fun i : Fin k => ∑ j, coeff (weighted p) {i} j * b j) := by
    rw [hact]
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (eNorm_nonneg _)) (eNorm_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hμ.le, eNorm_sq, eNorm_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by rw [mul_pow, Real.sq_sqrt (hp j)]; exact mul_le_mul_of_nonneg_right (hmin j) (sq_nonneg _)
  have h := dispersion_from_base x (weighted p) hk hx (weighted_mean_zero p) (weighted_degreeOne p)
    ε (Real.sqrt μ) (Real.sqrt (1-μ)) hnear hlower (degreeTwo_weighted_bound x p hp hsum μ hμ₁ hmin)
  rw [← eNorm_eq, weightedDispersionFactor, div_mul_eq_mul_div]
  exact (le_div_iff₀ (sub_pos.mpr hε)).mpr (by simpa only [mul_comm (eNorm (coeff x ∅))] using h)

private theorem weighted_factor_continuousAt (μ : ℝ) (hμ : 0 < μ) :
    ContinuousAt (weightedDispersionFactor k μ) 0 := by
  have h₁ : ContinuousAt (fun ε : ℝ => Real.sqrt (1-μ) + Real.sqrt ((k:ℝ)-1)*ε + ((2+Real.sqrt k)*ε)/2) 0 :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add
      ((continuousAt_const.mul continuousAt_id).div_const 2)
  have h₂ : ContinuousAt (fun ε : ℝ => Real.sqrt μ-ε) 0 := continuousAt_const.sub continuousAt_id
  exact h₁.div h₂ (by change Real.sqrt μ - 0 ≠ 0; simp [(Real.sqrt_pos.mpr hμ).ne'])

theorem weighted_cube_local_equality (hk : 2 ≤ k) (p : Fin k → ℝ) (hp : ∀ j, 0 < p j)
    (hsum : ∑ j, p j=1) (a : ℝ) (hcrit : ∀ j, a * (1-p j) < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, sphere x → nearCube ε x (weighted p) →
      cubeValue a x ≤ 1 ∧ (cubeValue a x = 1 ↔ flat x) := by
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image univ p hne
  let μ := p j
  let f := weightedDispersionFactor k μ
  let t := max (a-1) 0
  have hμ : 0 < μ := hp j
  have hμ₁ : μ ≤ 1 := hsum ▸ Finset.single_le_sum (fun i _ => (hp i).le) (mem_univ j)
  have hmin (i : Fin k) : μ ≤ p i := hj i (mem_univ i)
  have ht : 0 ≤ t := le_max_right _ _
  have hn : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hf : f 0 ^ 2 = (1-μ)/μ := by
    simp [f, weightedDispersionFactor, div_pow, Real.sq_sqrt hμ.le, Real.sq_sqrt (sub_nonneg.mpr hμ₁)]
  have hstart : t * f 0 ^ 2 < 1 := by
    rw [hf]
    by_cases ha : 1 ≤ a
    · rw [show t = a-1 from max_eq_left (sub_nonneg.mpr ha), ← mul_div_assoc, div_lt_iff₀ hμ]
      nlinarith [hcrit j]
    · have hh : t = 0 := max_eq_right (by linarith)
      simp [hh]
  have hcont : ContinuousAt (fun ε => t * f ε ^ 2) 0 :=
    continuousAt_const.mul ((weighted_factor_continuousAt μ hμ).pow 2)
  have hlt : ∀ᶠ ε in 𝓝 (0:ℝ), t * f ε ^ 2 < 1 := hcont.eventually_lt continuousAt_const hstart
  obtain ⟨r,hr,hrb⟩ := Metric.eventually_nhds_iff.mp hlt
  let ε := min r (Real.sqrt μ)/2
  have he : 0 < ε := by dsimp [ε]; positivity
  have hr' : ε < r := by dsimp [ε]; linarith [min_le_left r (Real.sqrt μ)]
  have hs' : ε < Real.sqrt μ := by dsimp [ε]; linarith [min_le_right r (Real.sqrt μ), Real.sqrt_pos.mpr hμ]
  have hstrong := hrb (show dist ε 0 < r by simpa [Real.dist_eq, abs_of_pos he] using hr')
  have hK : 0 ≤ f ε := by
    unfold f weightedDispersionFactor
    exact div_nonneg (by positivity) (sub_nonneg.mpr hs'.le)
  refine ⟨ε, he, fun x hx hnear => ?_⟩
  have hb := weighted_cube_mean_dispersion x hk hx p hsum μ hμ hμ₁ hmin ε hnear hs'
  change _ ≤ f ε * Real.sqrt (higher x) at hb
  have hflat : flat x ↔ higher x = 0 := by
    refine flat_iff_higher_zero_near_base x (weighted p) hx (weighted_mean_zero p) ε (f ε) hnear ?_ ?_
    · intro i
      simpa [weighted_coeff] using hs'.trans_le (Real.sqrt_le_sqrt (hmin i))
    · simpa only [eNorm_eq] using hb
  have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hK (Real.sqrt_nonneg _))).mpr hb
  rw [Real.sq_sqrt (energy_nonneg _), mul_pow, Real.sq_sqrt (higher_nonneg x)] at hsquare
  have hgain : (1-t*(f ε)^2)*higher x ≤ 1-cubeValue a x := by
    rw [value_dispersion x hx]
    nlinarith only [mul_le_mul_of_nonneg_left hsquare ht,
      mul_le_mul_of_nonneg_right (le_max_left (a-1) 0) (energy_nonneg (coeff x ∅))]
  have hpos : 0 < 1-t*f ε^2 := sub_pos.mpr hstrong
  refine ⟨by linarith [mul_nonneg hpos.le (higher_nonneg x)], ?_⟩
  refine ⟨fun h => hflat.mpr ?_, fun h => flat_value x hx h a⟩
  rw [h, sub_self] at hgain
  exact (nonpos_of_mul_nonpos_right hgain hpos).antisymm (higher_nonneg x)

/-- Both directions of the sharp weighted-cube threshold, including failure at equality. -/
theorem weighted_cube_stability : weightedStability := by
  intro k hk p a hp hsum ha
  constructor
  · rintro ⟨ε,he,hl⟩ j
    by_contra! h
    obtain ⟨x,hx,hnear,hgain⟩ := weighted_threshold_necessary hk p hp hsum a ha j h ε he
    exact (not_lt_of_ge (hl x hx hnear)) hgain
  · intro h
    obtain ⟨ε,he,hl⟩ := weighted_cube_local_equality hk p hp hsum a h
    exact ⟨ε,he,fun x hx ht => (hl x hx ht).1⟩

private def firstCoefficientAction (x : Cube k → Fin k → ℝ) (v : Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ j, coeff x {i} j * v j

private theorem near_balanced_action_bounds (x : Cube k → Fin k → ℝ) (ε : ℝ)
    (hnear : nearCube ε x (balanced k)) (v : Fin k → ℝ) :
    let c := Real.sqrt (1/(k:ℝ))
    (c-ε)*eNorm v ≤ eNorm (firstCoefficientAction x v) ∧
    eNorm (firstCoefficientAction x v) ≤ (c+ε)*eNorm v := by
  intro c
  obtain ⟨he, _, hE⟩ := near_coeff_bounds x (balanced k) ε (balanced_mean_zero k) hnear
  let u : Fin k → ℝ := fun i => ∑ j, coefficientError x (balanced k) i j * v j
  have hu : eNorm u ≤ ε * eNorm v := by
    apply eNorm_of_sq_bound _ (mul_nonneg he (eNorm_nonneg v))
    rw [mul_pow, eNorm_sq]
    exact (matrix_action_sq_bound _ v).trans (mul_le_mul_of_nonneg_right hE (energy_nonneg v))
  have hact : firstCoefficientAction x v = c • v + u := by
    funext i
    have hrow (j : Fin k) : coeff x {i} j = coeff (balanced k) {i} j + coefficientError x (balanced k) i j := by
      simp [coefficientError, coeff_sub_rows]
    simp [firstCoefficientAction, hrow, Finset.sum_add_distrib, add_mul, balanced_coeff, ite_mul, c, u]
  have hc : eNorm (c • v) = c * eNorm v := by rw [eNorm_smul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsub : firstCoefficientAction x v - u = c • v := by rw [hact, add_sub_cancel_right]
  have hl := eNorm_sub_le (firstCoefficientAction x v) u
  rw [hsub, hc] at hl
  have hh := eNorm_add_le (c • v) u
  rw [← hact, hc] at hh
  constructor <;> linarith

private theorem cube_two_full_character (A : Finset (Fin 2)) : 2 ≤ A.card ↔ A = univ := by
  have hcard : A.card ≤ 2 := by simpa using A.card_le_univ
  rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
  omega

private theorem cube_two_higher_energy (x : Cube 2 → Fin 2 → ℝ) :
    higher x = energy (coeff x univ) := by
  simp [higher, cube_two_full_character]

private theorem cube_two_residual_singletons_zero (x : Cube 2 → Fin 2 → ℝ) : residualSingletons x = 0 := by
  have hres (s : Cube 2) (p : Fin 2) : higherResidual x s p = coeff x univ p * chi univ s := by
    have h := (inversion (fun s => higherResidual x s p) s).symm
    change higherResidual x s p = ∑ A, coeff (higherResidual x) A p * chi A s at h
    simpa [higherResidual_coeff, cube_two_full_character, ite_mul] using h
  have hen (s : Cube 2) : energy (higherResidual x s) = energy (coeff x univ) := by
    simp [energy, hres, mul_pow, chi_square]
  funext i
  simp only [residualSingletons, hen, Pi.zero_apply]
  calc
    four (fun _ => energy (coeff x univ)) {i} = energy (coeff x univ) * four (fun _ => 1) {i} := by
      simpa using four_scale (energy (coeff x univ)) (fun _ => 1) {i}
    _ = 0 := by simp [four_one]

private theorem cube_two_action_balance (x : Cube 2 → Fin 2 → ℝ) (hx : sphere x) :
    eNorm (firstCoefficientAction x (coeff x univ)) ≤ eNorm (firstCoefficientAction x (coeff x ∅)) := by
  let w := firstCoefficientAction x (coeff x univ)
  let b := firstCoefficientAction x (coeff x ∅)
  have hpair : ({(0:Fin 2),1} : Finset (Fin 2)) = univ := by decide
  have h₀ := cube_walsh_singleton x hx 0
  have h₁ := cube_walsh_singleton x hx 1
  have hz (i : Fin 2) : four (fun s => energy (higherResidual x s)) {i} = 0 :=
    congrFun (cube_two_residual_singletons_zero x) i
  have h₀' : b 0 + w 1 = 0 := by
    simpa [b, w, firstCoefficientAction, Fin.sum_univ_two, hz, hpair, mul_comm] using h₀
  have h₁' : b 1 + w 0 = 0 := by
    simpa [b, w, firstCoefficientAction, Fin.sum_univ_two, hz, Finset.pair_comm (1:Fin 2) 0, hpair, mul_comm] using h₁
  change eNorm w ≤ eNorm b
  apply (sq_le_sq₀ (eNorm_nonneg _) (eNorm_nonneg _)).mp
  rw [eNorm_sq, eNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two,
    show w 0 = -b 1 by linarith, show w 1 = -b 0 by linarith]
  simp [add_comm]

/-- The supercritical balanced square is a local minimum, with equality exactly on the flat family. -/
theorem cube_two_supercritical_minimum (a : ℝ) (ha : 2 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Cube 2 → Fin 2 → ℝ, sphere x → nearCube ε x (balanced 2) →
      1 ≤ cubeValue a x ∧ (cubeValue a x = 1 ↔ flat x) := by
  let c := Real.sqrt (1/(2:ℝ))
  let f := fun ε : ℝ => ((c+ε)/(c-ε))^2
  have hc : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hf0 : f 0 = 1 := by simp [f, hc.ne']
  have hcont : ContinuousAt f 0 := by
    have hp : ContinuousAt (fun ε : ℝ => c+ε) 0 := continuousAt_const.add continuousAt_id
    have hm : ContinuousAt (fun ε : ℝ => c-ε) 0 := continuousAt_const.sub continuousAt_id
    exact (hp.div hm (by simpa using hc.ne')).pow 2
  have hlt : ∀ᶠ ε in 𝓝 (0:ℝ), f ε < a-1 := hcont.eventually_lt continuousAt_const (by rw [hf0]; linarith)
  obtain ⟨r,hr,hrb⟩ := Metric.eventually_nhds_iff.mp hlt
  let ε := min r c / 2
  have he : 0 < ε := by dsimp [ε]; positivity
  have hr' : ε < r := by dsimp [ε]; linarith [min_le_left r c]
  have hsmall : ε < c := by dsimp [ε]; linarith [min_le_right r c]
  have hfε : f ε < a-1 := hrb (show dist ε 0 < r by simpa [Real.dist_eq, abs_of_pos he] using hr')
  refine ⟨ε,he,fun x hx hnear => ?_⟩
  let b := coeff x ∅
  let w := coeff x univ
  have hb := (near_balanced_action_bounds x ε hnear b).2
  have hw := (near_balanced_action_bounds x ε hnear w).1
  have hrange : eNorm w ≤ ((c+ε)/(c-ε)) * eNorm b := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sub_pos.mpr hsmall)).mpr
    exact (mul_comm _ _).le.trans (hw.trans ((cube_two_action_balance x hx).trans hb))
  have hrnonneg : 0 ≤ ((c+ε)/(c-ε))*eNorm b :=
    mul_nonneg (div_nonneg (add_nonneg hc.le he.le) (sub_nonneg.mpr hsmall.le)) (eNorm_nonneg b)
  have hs := (sq_le_sq₀ (eNorm_nonneg _) hrnonneg).mpr hrange
  have heq (v : Fin 2 → ℝ) : eNorm v ^ 2 = energy v := eNorm_sq v
  rw [mul_pow, heq, heq, ← cube_two_higher_energy] at hs
  have hgap : (a-1-f ε)*energy b ≤ cubeValue a x-1 := by
    rw [value_dispersion x hx]
    change higher x ≤ f ε * energy b at hs
    nlinarith only [hs]
  have hp : 0 < a-1-f ε := sub_pos.mpr hfε
  refine ⟨by linarith [mul_nonneg hp.le (energy_nonneg b)], ?_⟩
  have hsmall' : ε < 1/Real.sqrt (2:ℝ) := by simpa [c, Real.sqrt_div] using hsmall
  have hflat := flat_iff_higher_zero_near x hx (by omega) ε hnear hsmall'
  refine ⟨fun h => hflat.mpr ?_, fun h => flat_value x hx h a⟩
  rw [h, sub_self] at hgap
  have hb0 : energy b = 0 := (nonpos_of_mul_nonpos_right hgap hp).antisymm (energy_nonneg b)
  rw [hb0, mul_zero] at hs
  exact hs.antisymm (higher_nonneg x)

def cubeSubcriticalRadius (k : ℕ) (a : ℝ) : ℝ :=
  (1/Real.sqrt (a-1) - Real.sqrt ((k:ℝ)-1)) / (Ck k + Real.sqrt k * (1/Real.sqrt (a-1)))

private theorem criticalRadius_control (k : ℕ) (hk : 2 ≤ k) (a : ℝ) (ha : 1 < a)
    (ha' : a < (k:ℝ)/((k:ℝ)-1)) :
    0 < cubeSubcriticalRadius k a ∧ ∀ ε : ℝ, 0 < ε → ε < cubeSubcriticalRadius k a →
      ε < 1/Real.sqrt k ∧ 0 ≤ Kk k ε ∧ 0 < 1 - (a-1)*(Kk k ε)^2 := by
  let L := 1/Real.sqrt (a-1)
  let d := Real.sqrt (k:ℝ)
  let S := Real.sqrt ((k:ℝ)-1)
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : 0 < (k:ℝ)-1 := by linarith
  have ha1 : 0 < a-1 := sub_pos.mpr ha
  have hL : 0 < L := one_div_pos.mpr (Real.sqrt_pos.mpr ha1)
  have hd : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hs : 0 ≤ S := Real.sqrt_nonneg _
  have hLsq : (a-1)*L^2 = 1 := by
    dsimp [L]
    rw [div_pow, one_pow, Real.sq_sqrt ha1.le]
    field_simp
  have hSs : S^2 = (k:ℝ)-1 := Real.sq_sqrt hk1.le
  have hsL : S < L := by
    have halim := (lt_div_iff₀ hk1).mp ha'
    apply (sq_lt_sq₀ hs hL.le).mp
    refine lt_of_mul_lt_mul_left ?_ ha1.le
    rw [hSs, hLsq]
    nlinarith
  have hC : 0 < Ck k := by
    unfold Ck
    have : (0:ℝ) < k := by linarith
    positivity
  have hdC : 0 < Ck k+d*L := add_pos hC (mul_pos hd hL)
  refine ⟨div_pos (sub_pos.mpr hsL) hdC, fun ε he hε => ?_⟩
  have hb := (lt_div_iff₀ hdC).mp hε
  have hsmall : ε < 1/d := by
    apply (lt_div_iff₀ hd).mpr
    have h := mul_pos he hC
    have h2 : ε*d*L < L := by nlinarith
    exact (lt_of_mul_lt_mul_right (by simpa using h2 : (ε*d)*L < 1*L) hL.le)
  have hden : 0 < 1-d*ε := by linarith [(lt_div_iff₀ hd).mp hsmall]
  have hK0 : 0 ≤ Kk k ε := div_nonneg (add_nonneg hs (mul_nonneg hC.le he.le)) hden.le
  have hKL : Kk k ε < L := by
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  have hsq := (sq_lt_sq₀ hK0 hL.le).mpr hKL
  exact ⟨hsmall, hK0, sub_pos.mpr ((mul_lt_mul_of_pos_left hsq ha1).trans_eq hLsq)⟩

theorem cube_subcritical_quantitative (x : Cube k → Fin k → ℝ) (hx : sphere x) (hk : 2 ≤ k)
    (a ε : ℝ) (ha : 1 < a) (ha' : a < (k:ℝ)/((k:ℝ)-1)) (he : 0 < ε)
    (hε : ε < cubeSubcriticalRadius k a) (hnear : nearCube ε x (balanced k)) :
    0 < 1 - (a-1)*(Kk k ε)^2 ∧
    (1 - (a-1)*(Kk k ε)^2)*higher x ≤ 1-cubeValue a x := by
  obtain ⟨hsmall, hK, hpositive⟩ := (criticalRadius_control k hk a ha ha').2 ε he hε
  have h := cube_mean_dispersion k hk ε x hx hnear hsmall
  have hB := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hK (Real.sqrt_nonneg _))).mpr h
  rw [Real.sq_sqrt (energy_nonneg _), mul_pow, Real.sq_sqrt (higher_nonneg x)] at hB
  refine ⟨hpositive, ?_⟩
  rw [value_dispersion x hx]
  nlinarith only [mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr ha.le)]

theorem cube_subcritical_local_equality : subcriticalEquality := by
  intro k hk a ha ha'
  by_cases h1 : 1 < a
  · have hp := (criticalRadius_control k hk a h1 ha').1
    let ε := cubeSubcriticalRadius k a / 2
    have he : 0 < ε := by dsimp [ε]; positivity
    have hr : ε < cubeSubcriticalRadius k a := by dsimp [ε]; linarith
    have hsmall := ((criticalRadius_control k hk a h1 ha').2 ε he hr).1
    refine ⟨ε, he, fun x hx hn => ?_⟩
    obtain ⟨hpos, hb⟩ := cube_subcritical_quantitative x hx hk a ε h1 ha' he hr hn
    refine ⟨by linarith [mul_nonneg hpos.le (higher_nonneg x)], ?_⟩
    refine ⟨fun h => (flat_iff_higher_zero_near x hx hk ε hn hsmall).mpr ?_, fun h => flat_value x hx h a⟩
    rw [h, sub_self] at hb
    exact (nonpos_of_mul_nonpos_right hb hpos).antisymm (higher_nonneg x)
  · let ε := (1/Real.sqrt (k:ℝ))/2
    have hkR : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hh := one_div_pos.mpr (Real.sqrt_pos.mpr hkR)
    have he : 0 < ε := by dsimp [ε]; positivity
    have hsmall : ε < 1/Real.sqrt k := by dsimp [ε]; linarith
    refine ⟨ε, he, fun x hx hn => ?_⟩
    have hp : higher x ≤ 1-cubeValue a x := by
      rw [value_dispersion x hx]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h1)) (energy_nonneg (coeff x ∅))]
    refine ⟨by linarith [higher_nonneg x], ?_⟩
    exact ⟨fun h => (flat_iff_higher_zero_near x hx hk ε hn hsmall).mpr
      ((by rwa [h, sub_self] at hp : higher x ≤ 0).antisymm (higher_nonneg x)),
      fun h => flat_value x hx h a⟩

/-- Ratio appearing in Corollary 5.8, expressed by the mean and higher Walsh energies. -/
def cubeDispersionRatio (x : Cube k → Fin k → ℝ) : ℝ := 1 + higher x / energy (coeff x ∅)

theorem cubeDispersionRatio_eq_residual (x : Cube k → Fin k → ℝ) (hb : 0 < energy (coeff x ∅)) :
    (∑ s, energy (residual x s)) / ((2:ℝ)^k * energy (coeff x ∅)) = cubeDispersionRatio x := by
  have h := residual_energy x
  unfold cubeDispersionRatio
  rw [← div_div, h, add_div, div_self hb.ne']

/-- The neighborhood characterization of the liminf in Corollary 5.8. Each admissible
    lower bound is tested only on sphere-valued maps with strictly positive mean energy. -/
theorem cube_dispersion_liminf (k : ℕ) (hk : 2 ≤ k) :
    IsGreatest {b : ℝ | ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
      ∀ x : Cube k → Fin k → ℝ, sphere x → nearCube ε x (balanced k) →
      0 < energy (coeff x ∅) → b-δ ≤ cubeDispersionRatio x} ((k:ℝ)/((k:ℝ)-1)) := by
  let a := (k:ℝ)/((k:ℝ)-1)
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0:ℝ) < k := by linarith
  have hk1 : 0 < (k:ℝ)-1 := by linarith
  have hkS : 0 < Real.sqrt ((k:ℝ)-1) := Real.sqrt_pos.mpr hk1
  let f := fun ε => 1 + 1/(Kk k ε)^2
  have hK0 : Kk k 0 = Real.sqrt ((k:ℝ)-1) := by simp [Kk]
  have hf0 : f 0 = a := by
    dsimp [f, a]
    rw [hK0, Real.sq_sqrt hk1.le]
    field_simp
    ring
  constructor
  · intro δ hδ
    have hKc : ContinuousAt (Kk k) 0 := by
      have hN : ContinuousAt (fun ε : ℝ => Real.sqrt ((k:ℝ)-1)+Ck k*ε) 0 :=
        continuousAt_const.add (continuousAt_const.mul continuousAt_id)
      have hD : ContinuousAt (fun ε : ℝ => 1-Real.sqrt (k:ℝ)*ε) 0 :=
        continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
      exact hN.div hD (by change 1-Real.sqrt (k:ℝ)*0 ≠ 0; simp)
    have hf : ContinuousAt f 0 := by
      refine continuousAt_const.add (continuousAt_const.div (hKc.pow 2) ?_)
      change (Kk k 0)^2 ≠ 0
      rw [hK0]
      exact pow_ne_zero 2 hkS.ne'
    have hh : ∀ᶠ ε : ℝ in 𝓝 0, a-δ < f ε := continuousAt_const.eventually_lt hf (by rw [hf0]; linarith)
    obtain ⟨r, hr, hsmall⟩ := Metric.eventually_nhds_iff.mp hh
    let ε := min r (1/Real.sqrt (k:ℝ))/2
    have he : 0 < ε := by dsimp [ε]; positivity
    have hr' : ε < r := by dsimp [ε]; linarith [min_le_left r (1/Real.sqrt (k:ℝ))]
    have hε : ε < 1/Real.sqrt (k:ℝ) := by
      dsimp [ε]
      linarith [min_le_right r (1/Real.sqrt (k:ℝ)), one_div_pos.mpr (Real.sqrt_pos.mpr hkp)]
    have hfε : a-δ < f ε := hsmall (by simpa [Real.dist_eq, abs_of_pos he] using hr')
    refine ⟨ε, he, fun x hx hnear hb => hfε.le.trans ?_⟩
    have hnum : 0 < Real.sqrt ((k:ℝ)-1) + Ck k * ε := by
      have hc : 0 ≤ Ck k := by unfold Ck; positivity
      exact add_pos_of_pos_of_nonneg hkS (mul_nonneg hc he.le)
    have hd : 0 < 1-Real.sqrt (k:ℝ)*ε := by
      have hh := (lt_div_iff₀ (Real.sqrt_pos.mpr hkp)).mp hε
      linarith
    have hK : 0 < Kk k ε := div_pos hnum hd
    have h := cube_mean_dispersion k hk ε x hx hnear hε
    have hB := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hK.le (Real.sqrt_nonneg _))).mpr h
    rw [Real.sq_sqrt hb.le, mul_pow, Real.sq_sqrt (higher_nonneg x)] at hB
    change 1 + 1/(Kk k ε)^2 ≤ 1 + higher x / energy (coeff x ∅)
    suffices hratio : 1/(Kk k ε)^2 ≤ higher x / energy (coeff x ∅) by linarith
    apply (le_div_iff₀ hb).mpr
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀ (pow_pos hK 2)).mpr (by simpa [mul_comm] using hB)
  · intro b hb
    by_contra! hba
    let δ := (b-a)/2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨ε, he, hbound⟩ := hb δ hδ
    let i : Fin k := ⟨0, by omega⟩
    obtain ⟨x, _, hx, _, hn, _, hw, _⟩ := endpoint_saddle hk i ε he
    have hv := value_dispersion x hx a
    have hB : 0 < energy (coeff x ∅) := by
      by_contra! h
      have hz : energy (coeff x ∅) = 0 := h.antisymm (energy_nonneg _)
      rw [hz, mul_zero] at hv
      linarith [higher_nonneg x]
    have hr : cubeDispersionRatio x < a := by
      unfold cubeDispersionRatio
      have h : higher x / energy (coeff x ∅) < a-1 := by
        apply (div_lt_iff₀ hB).mpr
        linarith
      linarith
    have h := hbound x hx hn hB
    dsimp [δ] at h
    linarith

#print axioms cube_mean_dispersion
#print axioms weighted_cube_stability
#print axioms weighted_cube_local_equality
#print axioms cube_two_supercritical_minimum
#print axioms cube_subcritical_quantitative
#print axioms cube_subcritical_local_equality
#print axioms cube_dispersion_liminf

end Paper11
