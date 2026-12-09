import SDPFormal.Rounding.Autocorr
import SDPFormal.Rounding.Rounding
import SDPFormal.Rounding.TriangleFourier
import SDPFormal.Curvature.Theorem22

/-!
Module `SDPFormal.Rounding.RoundMain`: Main rounding theorem.

See `SDPFormal/Rounding/README.md` for the group layout.
-/

set_option maxHeartbeats 4000000

open Finset MeasureTheory intervalIntegral
open scoped BigOperators

namespace SDPFormal

variable {n m : ℕ}

noncomputable section

/-! ## §5 宽度二取整：Lemma 5.1 与 Corollary 5.2 的最终组装 -/

/-! ### 圆上取整向量与割值 -/

/-- 圆上取整向量 `x_i(φ) = sign cos(θ_i − φ)`。 -/
noncomputable def cutVec (θ : Fin n → ℝ) (φ : ℝ) : Fin n → ℝ := fun i => sgncos (θ i - φ)

/-- 割目标值 `x(φ)ᵀ Q x(φ)`。 -/
noncomputable def cutVal (Q : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) (φ : ℝ) : ℝ :=
  ∑ i, ∑ j, Q i j * (cutVec θ φ i * cutVec θ φ j)

/-! ### `sgncos` 的初等性质 -/

lemma sgncos_even (x : ℝ) : sgncos (-x) = sgncos x := by
  simp only [sgncos, Real.cos_neg]

lemma sgncos_periodic : Function.Periodic sgncos (2 * Real.pi) := by
  intro x; simp only [sgncos, Real.cos_add_two_pi]

lemma sgncos_sub_two_pi (x : ℝ) : sgncos (x - 2 * Real.pi) = sgncos x := by
  simp only [sgncos, Real.cos_sub_two_pi]

lemma abs_sgncos (x : ℝ) : |sgncos x| = 1 := by
  unfold sgncos; split <;> norm_num

lemma measurable_sgncos : Measurable sgncos := by
  have h : sgncos = fun x => if x ∈ {y : ℝ | Real.cos y < 0} then (-1 : ℝ) else 1 := by
    funext x; simp only [sgncos, Set.mem_setOf_eq]
  rw [h]
  exact Measurable.ite (measurableSet_Iio.preimage Real.continuous_cos.measurable)
    measurable_const measurable_const

/-- 单个（未加权）对的区间可积性。 -/
lemma intervalIntegrable_sgncos_pair (a b : ℝ) :
    IntervalIntegrable (fun φ => sgncos (a - φ) * sgncos (b - φ)) volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_iff]
  apply Measure.integrableOn_of_bounded (M := 1)
  · rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top
  · exact ((measurable_sgncos.comp (measurable_const.sub measurable_id)).mul
      (measurable_sgncos.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_sgncos, abs_sgncos]
    norm_num

/-- **单对的积分恒等式**：`(1/2π)∫ sgncos(a−φ)sgncos(b−φ) = 1 − 2|a−b|/π`。 -/
theorem sgncos_pair_integral (a b : ℝ) (h : |a - b| ≤ Real.pi) :
    (1 / (2 * Real.pi)) * ∫ φ in (0:ℝ)..(2 * Real.pi),
        sgncos (a - φ) * sgncos (b - φ) = 1 - 2 * |a - b| / Real.pi := by
  have hper : Function.Periodic (fun φ => sgncos (a - φ) * sgncos (b - φ))
      (2 * Real.pi) := by
    intro x
    simp only []
    have e1 : a - (x + 2 * Real.pi) = (a - x) - 2 * Real.pi := by ring
    have e2 : b - (x + 2 * Real.pi) = (b - x) - 2 * Real.pi := by ring
    rw [e1, e2, sgncos_sub_two_pi, sgncos_sub_two_pi]
  have hcomp := intervalIntegral.integral_comp_add_right
    (f := fun φ => sgncos (a - φ) * sgncos (b - φ)) (a := (0:ℝ)) (b := 2 * Real.pi) (d := a)
  rw [zero_add] at hcomp
  rw [show 2 * Real.pi + a = a + 2 * Real.pi by ring] at hcomp
  have key : ∫ φ in (0:ℝ)..(2 * Real.pi), sgncos (a - φ) * sgncos (b - φ)
      = ∫ φ in (0:ℝ)..(2 * Real.pi), sgncos φ * sgncos (φ + (a - b)) := by
    have hshift : ∫ φ in (0:ℝ)..(2 * Real.pi), sgncos (a - φ) * sgncos (b - φ)
        = ∫ φ in a..a + 2 * Real.pi, sgncos (a - φ) * sgncos (b - φ) := by
      have hh := (hper.intervalIntegral_add_eq a 0).symm
      rw [show (0:ℝ) + 2 * Real.pi = 2 * Real.pi by ring] at hh
      exact hh
    rw [hshift, ← hcomp]
    apply intervalIntegral.integral_congr
    intro x _
    simp only []
    have e1 : a - (x + a) = -x := by ring
    have e2 : b - (x + a) = -(x + (a - b)) := by ring
    rw [e1, e2, sgncos_even, sgncos_even]
  rw [key, autocorr_integral (a - b) h]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-! ### 奇子级（重索引避免 `m = 0`）与可和性 -/

/-- 三角波级数的单项（`k` 为奇时取 `cos(k d)/k²`，否则 `0`）。 -/
noncomputable def fk (d : ℝ) (k : ℕ) : ℝ :=
  if k % 2 = 1 then Real.cos ((k : ℝ) * d) / (k : ℝ) ^ 2 else 0

/-- 有限个可和函数之和可和。 -/
lemma summable_finset_sum {ι β : Type*} {f : ι → β → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Summable (f i)) : Summable (fun b => ∑ i ∈ s, f i b) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (summable_zero : Summable (fun _ : β => (0:ℝ)))
  | insert a s ha ih =>
      have hsplit : (fun b => ∑ i ∈ insert a s, f i b)
          = fun b => f a b + ∑ i ∈ s, f i b := by
        funext b; rw [Finset.sum_insert ha]
      rw [hsplit]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- `k ↦ fk d k` 可和（由 `∑ 1/k²` 的收敛性比较得到）。 -/
lemma summable_fk (d : ℝ) : Summable (fun k : ℕ => fk d k) := by
  apply Summable.of_norm_bounded (g := fun k : ℕ => 1 / (k : ℝ) ^ 2) hasSum_zeta_two.summable
  intro k
  unfold fk
  by_cases h : k % 2 = 1
  · rw [if_pos h]
    have hk : (0:ℝ) < (k:ℝ)^2 := by
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0] at h; simp at h
        · exact h0
      positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hk]
    apply div_le_div_of_nonneg_right _ (le_of_lt hk)
    exact Real.abs_cos_le_one _
  · rw [if_neg h]
    simp only [norm_zero]
    positivity

/-- 二次型层面的奇子级：`gS k = ∑ᵢⱼ Qᵢⱼ fk (θᵢ−θⱼ) k`。 -/
noncomputable def gS (Q : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i, ∑ j, Q i j * fk (θ i - θ j) k

/-- `gS` 作为 `k` 的序列可和。 -/
lemma summable_gS (Q : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    Summable (fun k => gS Q θ k) := by
  unfold gS
  apply summable_finset_sum (s := Finset.univ)
  intro i _
  apply summable_finset_sum (s := Finset.univ)
  intro j _
  exact (summable_fk (θ i - θ j)).mul_left (Q i j)

/-- `gS` 非负（每个奇 `k` 对应一个 PSD 内积，偶 `k` 为零）。 -/
lemma gS_nonneg (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * Q i j * v j)
    (θ : Fin n → ℝ) (k : ℕ) : 0 ≤ gS Q θ k := by
  by_cases h : k % 2 = 1
  · have hstep : gS Q θ k = (1 / (k:ℝ)^2) * harm Q θ k := by
      unfold gS harm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      unfold fk; rw [if_pos h]; ring
    rw [hstep]
    exact mul_nonneg (by positivity) (harm_nonneg Q hQ θ k)
  · have hstep : gS Q θ k = 0 := by
      unfold gS
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      unfold fk; rw [if_neg h]; ring
    rw [hstep]

/-- `gS` 的第一项等于目标函数值。 -/
lemma gS_one (Q : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    gS Q θ 1 = Fval Q (circleRow θ) := by
  rw [← harm_one]
  unfold gS harm
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  unfold fk
  rw [if_pos (by norm_num : (1:ℕ) % 2 = 1)]
  norm_num

/-! ### 积分分解 -/

/-- 把 `cutVal` 的积分拆成逐对的积分之和。 -/
lemma cutVal_integral_eq (Q : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    ∫ φ in (0:ℝ)..(2 * Real.pi), cutVal Q θ φ
      = ∑ i, ∑ j, Q i j * ∫ φ in (0:ℝ)..(2 * Real.pi),
          (sgncos (θ i - φ) * sgncos (θ j - φ)) := by
  have hinner : ∀ i : Fin n, IntervalIntegrable
      (fun φ => ∑ j, Q i j * (sgncos (θ i - φ) * sgncos (θ j - φ)))
      volume 0 (2 * Real.pi) := by
    intro i
    refine IntervalIntegrable.congr
      (g := fun φ => ∑ j, Q i j * (sgncos (θ i - φ) * sgncos (θ j - φ))) ?_
      (IntervalIntegrable.sum (s := Finset.univ)
        (f := fun j φ => Q i j * (sgncos (θ i - φ) * sgncos (θ j - φ)))
        (fun j _ => (intervalIntegrable_sgncos_pair (θ i) (θ j)).const_mul (Q i j)))
    intro x _
    exact Finset.sum_apply x Finset.univ (fun j φ => Q i j * (sgncos (θ i - φ) * sgncos (θ j - φ)))
  simp only [cutVal, cutVec]
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ) (h := fun i _ => hinner i)]
  apply Finset.sum_congr rfl; intro i _
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
      (h := fun j _ => (intervalIntegrable_sgncos_pair (θ i) (θ j)).const_mul (Q i j))]
  apply Finset.sum_congr rfl; intro j _
  rw [intervalIntegral.integral_const_mul]

/-! ### 单对的均值 = Fourier 级数 -/

/-- 每一对的平均值等于其 Fourier 奇子级。 -/
lemma pair_mean_eq (a b : ℝ) (h : |a - b| ≤ Real.pi) :
    (1 / (2 * Real.pi)) * ∫ φ in (0:ℝ)..(2 * Real.pi),
        (sgncos (a - φ) * sgncos (b - φ))
      = (8 / Real.pi ^ 2) * (∑' k, fk (a - b) k) := by
  rw [sgncos_pair_integral a b h]
  rw [← fourier_eq_triangle (a - b) h]
  rfl

/-! ### Lemma 5.1 -/

theorem lemma_5_1 (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * Q i j * v j)
    (θ : Fin n → ℝ) (hθ : ∀ i j, |θ i - θ j| ≤ Real.pi) :
    (8 / Real.pi ^ 2) * Fval Q (circleRow θ)
      ≤ (1 / (2 * Real.pi)) * ∫ φ in (0:ℝ)..(2 * Real.pi), cutVal Q θ φ := by
  classical
  have h8 : (0:ℝ) ≤ 8 / Real.pi ^ 2 := by positivity
  rw [cutVal_integral_eq]
  have hchain : (1 / (2 * Real.pi)) *
        (∑ i, ∑ j, Q i j * ∫ φ in (0:ℝ)..(2 * Real.pi),
          (sgncos (θ i - φ) * sgncos (θ j - φ)))
      = (8 / Real.pi ^ 2) * ∑' k, gS Q θ k := by
    calc (1 / (2 * Real.pi)) *
          (∑ i, ∑ j, Q i j * ∫ φ in (0:ℝ)..(2 * Real.pi),
            (sgncos (θ i - φ) * sgncos (θ j - φ)))
        = ∑ i, ∑ j, Q i j * ((1 / (2 * Real.pi)) * ∫ φ in (0:ℝ)..(2 * Real.pi),
            (sgncos (θ i - φ) * sgncos (θ j - φ))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          ring
      _ = ∑ i, ∑ j, Q i j * ((8 / Real.pi ^ 2) * (∑' k, fk (θ i - θ j) k)) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [pair_mean_eq (θ i) (θ j) (hθ i j)]
      _ = (8 / Real.pi ^ 2) *
            (∑ i, ∑ j, Q i j * (∑' k, fk (θ i - θ j) k)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          ring
      _ = (8 / Real.pi ^ 2) *
            (∑ i, ∑ j, ∑' k, Q i j * fk (θ i - θ j) k) := by
          congr 1
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [tsum_mul_left]
      _ = (8 / Real.pi ^ 2) *
            (∑' k, ∑ i, ∑ j, Q i j * fk (θ i - θ j) k) := by
          congr 1
          have step1 : ∀ i, (∑ j, ∑' k, Q i j * fk (θ i - θ j) k)
              = ∑' k, ∑ j, Q i j * fk (θ i - θ j) k := by
            intro i
            exact (Summable.tsum_finsetSum (f := fun j k => Q i j * fk (θ i - θ j) k)
              (s := Finset.univ) (fun j _ => (summable_fk (θ i - θ j)).mul_left (Q i j))).symm
          calc ∑ i, ∑ j, ∑' k, Q i j * fk (θ i - θ j) k
              = ∑ i, ∑' k, ∑ j, Q i j * fk (θ i - θ j) k :=
                Finset.sum_congr rfl (fun i _ => step1 i)
            _ = ∑' k, ∑ i, ∑ j, Q i j * fk (θ i - θ j) k :=
                (Summable.tsum_finsetSum
                  (f := fun i k => ∑ j, Q i j * fk (θ i - θ j) k)
                  (s := Finset.univ)
                  (fun i _ => summable_finset_sum Finset.univ
                    (fun j _ => (summable_fk (θ i - θ j)).mul_left (Q i j)))).symm
      _ = (8 / Real.pi ^ 2) * ∑' k, gS Q θ k := by
          congr 1
  rw [hchain]
  have hgle : Fval Q (circleRow θ) ≤ ∑' k, gS Q θ k := by
    rw [← gS_one Q θ]
    have hst := Summable.sum_le_tsum (s := ({1} : Finset ℕ))
      (fun k _ => gS_nonneg Q hQ θ k) (summable_gS Q θ)
    simpa using hst
  exact mul_le_mul_of_nonneg_left hgle h8

/-! ### 平均值不超过最大值 -/

/-- 闭圈平均 `(1/2π)∫₀^{2π} f` 不超过 `f` 的某个取值（“第一矩方法”）。 -/
lemma exists_le_of_le_intervalAvg (f : ℝ → ℝ)
    (hf : Integrable f (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) :
    ∃ φ, (1 / (2 * Real.pi)) * ∫ x in (0:ℝ)..(2 * Real.pi), f x ≤ f φ := by
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    Real.isFiniteMeasure_restrict_Ioc _ _
  have hconn : ⨍ a, f a ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi)))
      = (1 / (2 * Real.pi)) * ∫ x in (0:ℝ)..(2 * Real.pi), f x := by
    rw [MeasureTheory.average_eq]
    have hreal : (volume.restrict (Set.Ioc 0 (2 * Real.pi))).real Set.univ = 2 * Real.pi := by
      rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring
    have hint : ∫ a, f a ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi)))
        = ∫ x in (0:ℝ)..(2 * Real.pi), f x := by
      rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2 * Real.pi)]
    rw [hreal, hint, smul_eq_mul, one_div]
  have hμ : volume.restrict (Set.Ioc 0 (2 * Real.pi)) ≠ 0 := by
    intro h
    have h0 : (volume.restrict (Set.Ioc 0 (2 * Real.pi))) Set.univ = 0 := by
      rw [h]; simp
    rw [Measure.restrict_apply_univ, Real.volume_Ioc] at h0
    simp only [sub_zero] at h0
    have hpos : (0:ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
    exact (ENNReal.ofReal_ne_zero_iff.mpr hpos) h0
  obtain ⟨x, hx⟩ := MeasureTheory.exists_average_le hμ hf
  exact ⟨x, hconn ▸ hx⟩

/-- `cutVal` 在区间上可积（有界可测）。 -/
lemma integrable_cutVal (Q : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    Integrable (cutVal Q θ) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    Real.isFiniteMeasure_restrict_Ioc _ _
  have hm : Measurable (cutVal Q θ) := by
    have : (fun φ => ∑ i, ∑ j, Q i j * (sgncos (θ i - φ) * sgncos (θ j - φ)))
        = cutVal Q θ := by
      funext φ; simp only [cutVal, cutVec]
    rw [← this]
    apply Finset.measurable_sum; intro i _
    apply Finset.measurable_sum; intro j _
    exact measurable_const.mul
      ((measurable_sgncos.comp (measurable_const.sub measurable_id)).mul
        (measurable_sgncos.comp (measurable_const.sub measurable_id)))
  refine Integrable.of_bound hm.aestronglyMeasurable (∑ i, ∑ j, |Q i j|) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  simp only [cutVal, cutVec]
  calc |∑ i, ∑ j, Q i j * (sgncos (θ i - x) * sgncos (θ j - x))|
      ≤ ∑ i, |∑ j, Q i j * (sgncos (θ i - x) * sgncos (θ j - x))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |Q i j * (sgncos (θ i - x) * sgncos (θ j - x))| :=
        Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i, ∑ j, |Q i j| := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [abs_mul, abs_mul, abs_sgncos, abs_sgncos]; ring

/-! ### Corollary 5.2 -/

/-- **Corollary 5.2**（宽度二框架保证）：τ-凹点处存在取整使割值不小于 `(4/π²)` 倍下界。 -/
theorem corollary_5_2 (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * Q i j * v j)
    (θ : Fin n → ℝ) (hθ : ∀ i j, |θ i - θ j| ≤ Real.pi)
    (τ : ℝ) (hτ : 0 ≤ τ)
    (hconc : TauConcave Q (circleRow θ) τ)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i, ∑ l, (u i l) ^ 2 = 1) :
    ∃ φ, (4 / Real.pi ^ 2) * (∑ i, ∑ j, Q i j * ∑ l, u i l * u j l)
            - (4 * (n:ℝ) * τ) / Real.pi ^ 2 ≤ cutVal Q θ φ := by
  classical
  -- Lemma 5.1：平均 ≥ (8/π²) F
  have hF := lemma_5_1 Q hQ θ hθ
  -- Theorem 2.2（k = 2）：(1/2) SDP − nτ/2 ≤ F
  have hsharp := sharp_bound Q hQ (circleRow θ) (unitRows_circleRow θ) τ
    (by norm_num : (2:ℕ) ≤ 2) hτ hconc u hu
  have h8 : (0:ℝ) ≤ 8 / Real.pi ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsharp h8
  -- 数值化简：平均 ≥ (4/π²) SDP − 4nτ/π²
  have hc_le_avg : (4 / Real.pi ^ 2) * (∑ i, ∑ j, Q i j * ∑ l, u i l * u j l)
        - (4 * (n:ℝ) * τ) / Real.pi ^ 2
      ≤ (1 / (2 * Real.pi)) * ∫ φ in (0:ℝ)..(2 * Real.pi), cutVal Q θ φ := by
    have key : (4 / Real.pi ^ 2) * (∑ i, ∑ j, Q i j * ∑ l, u i l * u j l)
          - (4 * (n:ℝ) * τ) / Real.pi ^ 2
        = (8 / Real.pi ^ 2) *
            (((2:ℝ) - 1) / 2 * (∑ i, ∑ j, Q i j * ∑ l, u i l * u j l)
              - (n:ℝ) * τ / 2) := by
      have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    rw [key]
    exact le_trans hmul hF
  -- 平均值 ≤ 最大值
  obtain ⟨φ, hφ⟩ := exists_le_of_le_intervalAvg (cutVal Q θ) (integrable_cutVal Q θ)
  exact ⟨φ, le_trans hc_le_avg hφ⟩

end

end SDPFormal
