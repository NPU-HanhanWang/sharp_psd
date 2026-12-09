module

public import Mathlib
import SDPFormal.Rounding.TriangleFourier

/-!
Module `SDPFormal.Rounding.Autocorr`: Autocorrelation estimates.

See `SDPFormal/Rounding/README.md` for the group layout.
-/

set_option maxHeartbeats 2000000

open Finset
open MeasureTheory intervalIntegral
open scoped BigOperators

namespace SDPFormal

@[expose] public section

noncomputable section

/-- 余弦取整符号：`sgncos x = +1`（当 `cos x ≥ 0`），`-1`（当 `cos x < 0`）。
在 `cos x = 0` 处取 `+1`（测度零点，不影响积分）。 -/
noncomputable def sgncos (x : ℝ) : ℝ := if Real.cos x < 0 then -1 else 1

/-- 正余弦示性函数（取值 `0/1`），它是集合 `posSet = {x | 0 < cos x}` 的示性函数。 -/
noncomputable def pfun (x : ℝ) : ℝ := if 0 < Real.cos x then 1 else 0

/-- 集合 `{x | 0 < cos x}`。 -/
def posSet : Set ℝ := {x : ℝ | 0 < Real.cos x}

@[simp] lemma pfun_apply (x : ℝ) : pfun x = if 0 < Real.cos x then 1 else 0 := rfl

lemma pfun_eq_indicator : pfun = posSet.indicator (fun _ => (1 : ℝ)) := by
  funext x
  by_cases h : 0 < Real.cos x
  · simp [pfun, posSet, Set.indicator_apply, h]
  · simp [pfun, posSet, Set.indicator_apply, h]

lemma measurableSet_posSet : MeasurableSet posSet := by
  have h : posSet = Real.cos ⁻¹' (Set.Ioi 0) := by ext x; simp [posSet]
  rw [h]
  exact measurableSet_Ioi.preimage Real.continuous_cos.measurable

/-- 非零处 `sgncos` 与示性函数的关系：`sgncos x = 2·pfun x − 1`（当 `cos x ≠ 0`）。 -/
lemma sgncos_eq_pfun (x : ℝ) (h : Real.cos x ≠ 0) : sgncos x = 2 * pfun x - 1 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have h' : ¬ (0 < Real.cos x) := not_lt.mpr (le_of_lt hlt)
    simp only [sgncos, pfun, if_pos hlt, if_neg h']
    ring
  · have h' : ¬ (Real.cos x < 0) := not_lt.mpr (le_of_lt hgt)
    simp only [sgncos, pfun, if_neg h', if_pos hgt]
    ring

/-! ### 测度计算 -/

/-- 开区间 `(a,b)` 的 Lebesgue 测度（实数化）等于 `b − a`。 -/
lemma volume_real_Ioo {a b : ℝ} (h : a ≤ b) : volume.real (Set.Ioo a b) = b - a := by
  rw [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

/-- 半开区间 `(a,b]` 的测度（实数化）等于 `b − a`。 -/
lemma volume_real_Ioc {a b : ℝ} (h : a ≤ b) : volume.real (Set.Ioc a b) = b - a := by
  rw [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

/-- 在 `(-π, π]` 上，`cos x > 0` 等价于 `x ∈ (-π/2, π/2)`。 -/
lemma cos_pos_iff_mem_Ioo_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (-Real.pi) Real.pi) :
    0 < Real.cos x ↔ x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  constructor
  · intro h
    constructor
    · by_contra hle
      push Not at hle
      have hcos : Real.cos x ≤ 0 := by
        rw [show Real.cos x = Real.cos (-x) from (Real.cos_neg x).symm]
        refine Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hle]) (by linarith [hx.1])
      linarith
    · by_contra hle
      push Not at hle
      have hcos : Real.cos x ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hx.2])
      linarith
  · intro hx'
    exact Real.cos_pos_of_mem_Ioo hx'

/-- `((-π,π]) ∩ {x | cos x > 0} = (-π/2, π/2)`。 -/
lemma Ioc_inter_posSet : Set.Ioc (-Real.pi) Real.pi ∩ posSet
    = Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  ext x
  simp only [Set.mem_inter_iff, posSet, Set.mem_setOf_eq, Set.mem_Ioo, Set.mem_Ioc]
  constructor
  · rintro ⟨hxIoc, hcos⟩
    exact (cos_pos_iff_mem_Ioo_of_mem_Ioc hxIoc).mp hcos
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    exact Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩

/-- 当 `u ∈ (t−π/2, t+π/2)`（`0 ≤ t ≤ π`）时，`cos u > 0` 等价于 `u < π/2`。 -/
lemma cos_pos_iff_lt_half_pi {u t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi)
    (hlo : t - Real.pi / 2 < u) (hhi : u < t + Real.pi / 2) :
    0 < Real.cos u ↔ u < Real.pi / 2 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hu2 : u ≤ Real.pi + Real.pi / 2 := by linarith
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hc hu2
    linarith
  · intro hlt
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩

/-- 任意与正余弦弧相交的平移弧。对 `0 ≤ t ≤ π`，
`(((-π,π]) ∩ {cos>0}) ∩ {x | cos(x+t)>0} = (-π/2, π/2 − t)`。 -/
lemma Ioc_inter_posSet_shift {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi) :
    (Set.Ioc (-Real.pi) Real.pi ∩ posSet) ∩ {x : ℝ | 0 < Real.cos (x + t)}
      = Set.Ioo (-(Real.pi / 2)) (Real.pi / 2 - t) := by
  rw [Ioc_inter_posSet]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hcos⟩
    refine ⟨hlo, ?_⟩
    have := (cos_pos_iff_lt_half_pi ht0 htπ (by linarith) (by linarith)).mp hcos
    linarith
  · rintro ⟨hlo, hlt⟩
    refine ⟨⟨hlo, by linarith⟩, ?_⟩
    exact (cos_pos_iff_lt_half_pi ht0 htπ (by linarith) (by linarith)).mpr (by linarith)

/-- 示性函数表示：`{x | 0 < cos(x+t)}` 的示性函数即 `pfun(·+t)`。 -/
lemma pfun_shift_eq_indicator (t : ℝ) :
    (fun x => pfun (x + t))
      = ({x : ℝ | 0 < Real.cos (x + t)}).indicator (fun _ => (1 : ℝ)) := by
  funext x
  by_cases h : 0 < Real.cos (x + t)
  · simp [pfun, Set.indicator_apply, h]
  · simp [pfun, Set.indicator_apply, h]

/-- `{x | 0 < cos(x+t)}` 可测。 -/
lemma measurableSet_shift_posSet (t : ℝ) :
    MeasurableSet {x : ℝ | 0 < Real.cos (x + t)} := by
  have h : {x : ℝ | 0 < Real.cos (x + t)}
      = (fun x => Real.cos (x + t)) ⁻¹' (Set.Ioi 0) := by ext x; simp
  rw [h]
  exact measurableSet_Ioi.preimage
    (Real.continuous_cos.comp (continuous_id.add continuous_const)).measurable

/-- 两个示性函数的乘积是交集的示性函数。 -/
lemma pfun_mul_pfun_shift_eq_indicator (t : ℝ) :
    (fun x => pfun x * pfun (x + t))
      = (posSet ∩ {x : ℝ | 0 < Real.cos (x + t)}).indicator (fun _ => (1 : ℝ)) := by
  funext x
  by_cases h1 : 0 < Real.cos x <;> by_cases h2 : 0 < Real.cos (x + t)
  · simp [pfun, posSet, Set.indicator_apply, Set.mem_inter_iff, h1, h2]
  · simp [pfun, posSet, Set.indicator_apply, Set.mem_inter_iff, h1, h2]
  · simp [pfun, posSet, Set.indicator_apply, Set.mem_inter_iff, h1, h2]
  · simp [pfun, posSet, Set.indicator_apply, Set.mem_inter_iff, h1, h2]

/-! ### 主积分：`∫₀^{2π} sgncos φ · sgncos(φ+t) = 2π − 4t`（`0 ≤ t ≤ π`） -/

theorem autocorr_nonneg (t : ℝ) (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi) :
    ∫ φ in (0:ℝ)..(2*Real.pi), sgncos φ * sgncos (φ + t) = 2*Real.pi - 4*t := by
  -- 被积函数 2π 周期
  have hper : Function.Periodic (fun φ => sgncos φ * sgncos (φ + t)) (2*Real.pi) := by
    intro x
    have e2 : Real.cos (x + 2*Real.pi + t) = Real.cos (x + t) := by
      rw [show x + 2*Real.pi + t = (x + t) + 2*Real.pi by ring, Real.cos_add_two_pi]
    simp only [sgncos, Real.cos_add_two_pi, e2]
  have hshift : ∫ φ in (0:ℝ)..(2*Real.pi), sgncos φ * sgncos (φ + t)
      = ∫ φ in (-Real.pi)..Real.pi, sgncos φ * sgncos (φ + t) := by
    have h := Function.Periodic.intervalIntegral_add_eq hper 0 (-Real.pi)
    rw [show (0:ℝ) + 2*Real.pi = 2*Real.pi by ring,
        show (-Real.pi) + 2*Real.pi = Real.pi by ring] at h
    exact h
  rw [hshift, integral_of_le (by linarith : (-Real.pi:ℝ) ≤ Real.pi)]
  -- 零测集
  have hZ : volume ({x : ℝ | Real.cos x = 0} ∪ {x : ℝ | Real.cos (x + t) = 0}) = 0 := by
    apply Set.Countable.measure_zero
    apply Set.Countable.union
    · have hr : {x : ℝ | Real.cos x = 0}
          = Set.range (fun k : ℤ => (2*(k:ℝ)+1)*Real.pi/2) := by
        ext x
        rw [Set.mem_setOf_eq, Real.cos_eq_zero_iff, Set.mem_range]
        exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
      rw [hr]; exact Set.countable_range _
    · have hr : {x : ℝ | Real.cos (x + t) = 0}
          = Set.range (fun k : ℤ => (2*(k:ℝ)+1)*Real.pi/2 - t) := by
        ext x
        rw [Set.mem_setOf_eq, Real.cos_eq_zero_iff, Set.mem_range]
        constructor
        · rintro ⟨k, hk⟩; exact ⟨k, by linarith [hk]⟩
        · rintro ⟨k, hk⟩
          refine ⟨k, ?_⟩
          rw [← hk]
          ring
      rw [hr]; exact Set.countable_range _
  -- a.e. 等于示性函数乘积
  have hcongr : ∫ x in Set.Ioc (-Real.pi) Real.pi, (sgncos x * sgncos (x + t))
      = ∫ x in Set.Ioc (-Real.pi) Real.pi, ((2 * pfun x - 1) * (2 * pfun (x + t) - 1)) := by
    apply setIntegral_congr_ae measurableSet_Ioc
    rw [MeasureTheory.ae_iff]
    apply measure_mono_null _ hZ
    intro x hx
    simp only [Set.mem_setOf_eq, not_imp] at hx
    by_contra hxZ
    apply hx.2
    have hc1 : Real.cos x ≠ 0 := fun h => hxZ (Or.inl h)
    have hc2 : Real.cos (x + t) ≠ 0 := fun h => hxZ (Or.inr h)
    rw [sgncos_eq_pfun x hc1, sgncos_eq_pfun (x + t) hc2]
  rw [hcongr]
  -- 展开为四项
  have hexp : ∫ x in Set.Ioc (-Real.pi) Real.pi, ((2 * pfun x - 1) * (2 * pfun (x + t) - 1))
      = ∫ x in Set.Ioc (-Real.pi) Real.pi,
          (4*(pfun x * pfun (x + t)) - 2*pfun x - 2*pfun (x + t) + 1) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x _; ring
  rw [hexp]
  -- 各积分值
  have hIp : ∫ x in Set.Ioc (-Real.pi) Real.pi, pfun x = Real.pi := by
    rw [pfun_eq_indicator, setIntegral_indicator measurableSet_posSet, setIntegral_const,
        smul_eq_mul, mul_one, Ioc_inter_posSet, volume_real_Ioo (by linarith)]
    ring
  have hIpq : ∫ x in Set.Ioc (-Real.pi) Real.pi, pfun x * pfun (x + t) = Real.pi - t := by
    rw [pfun_mul_pfun_shift_eq_indicator t,
        setIntegral_indicator (measurableSet_posSet.inter (measurableSet_shift_posSet t)),
        setIntegral_const, smul_eq_mul, mul_one]
    rw [← Set.inter_assoc, Ioc_inter_posSet_shift ht0 htπ, volume_real_Ioo (by linarith)]
    ring
  have hIq : ∫ x in Set.Ioc (-Real.pi) Real.pi, pfun (x + t) = Real.pi := by
    rw [← integral_of_le (by linarith : (-Real.pi:ℝ) ≤ Real.pi)]
    rw [intervalIntegral.integral_comp_add_right (f := pfun) (d := t)]
    have hperp : Function.Periodic pfun (2*Real.pi) := by
      intro x; simp only [pfun, Real.cos_add_two_pi]
    rw [show Real.pi + t = (-Real.pi + t) + 2*Real.pi by ring]
    rw [Function.Periodic.intervalIntegral_add_eq hperp (-Real.pi + t) (-Real.pi)]
    rw [show -Real.pi + 2*Real.pi = Real.pi by ring,
        integral_of_le (by linarith : (-Real.pi:ℝ) ≤ Real.pi)]
    exact hIp
  have hI1 : ∫ x in Set.Ioc (-Real.pi) Real.pi, (1:ℝ) = 2*Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one,
        volume_real_Ioc (by linarith : (-Real.pi:ℝ) ≤ Real.pi)]
    ring
  -- 线性拆分
  have hlin : ∫ x in Set.Ioc (-Real.pi) Real.pi,
        (4*(pfun x * pfun (x + t)) - 2*pfun x - 2*pfun (x + t) + 1)
      = 4 * (∫ x in Set.Ioc (-Real.pi) Real.pi, pfun x * pfun (x + t))
        - 2*(∫ x in Set.Ioc (-Real.pi) Real.pi, pfun x)
        - 2*(∫ x in Set.Ioc (-Real.pi) Real.pi, pfun (x + t))
        + ∫ x in Set.Ioc (-Real.pi) Real.pi, (1:ℝ) := by
    have hSfin : volume (Set.Ioc (-Real.pi) Real.pi) ≠ ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hInt1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Set.Ioc (-Real.pi) Real.pi) :=
      integrableOn_const hSfin
    have hInt_p : IntegrableOn pfun (Set.Ioc (-Real.pi) Real.pi) := by
      rw [pfun_eq_indicator]; exact hInt1.indicator measurableSet_posSet
    have hInt_q : IntegrableOn (fun x => pfun (x + t)) (Set.Ioc (-Real.pi) Real.pi) := by
      rw [pfun_shift_eq_indicator t]
      exact hInt1.indicator (measurableSet_shift_posSet t)
    have hInt_pq : IntegrableOn (fun x => pfun x * pfun (x + t))
        (Set.Ioc (-Real.pi) Real.pi) := by
      rw [pfun_mul_pfun_shift_eq_indicator t]
      exact hInt1.indicator (measurableSet_posSet.inter (measurableSet_shift_posSet t))
    have h1 : IntegrableOn
        (fun x => 4*(pfun x * pfun (x + t)) - 2*pfun x - 2*pfun (x + t))
        (Set.Ioc (-Real.pi) Real.pi) :=
      ((hInt_pq.const_mul 4).sub (hInt_p.const_mul 2)).sub (hInt_q.const_mul 2)
    have h3 : IntegrableOn (fun x => 4*(pfun x * pfun (x + t)) - 2*pfun x)
        (Set.Ioc (-Real.pi) Real.pi) :=
      (hInt_pq.const_mul 4).sub (hInt_p.const_mul 2)
    rw [integral_add h1 hInt1, integral_sub h3 (hInt_q.const_mul 2),
        integral_sub (hInt_pq.const_mul 4) (hInt_p.const_mul 2),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul]
  rw [hlin, hIpq, hIp, hIq, hI1]
  ring

/-! ### 偶性：`t ↦ ∫` 关于 `t` 为偶函数 -/

theorem autocorr_even (t : ℝ) :
    (∫ φ in (0:ℝ)..(2*Real.pi), sgncos φ * sgncos (φ + t))
      = ∫ φ in (0:ℝ)..(2*Real.pi), sgncos φ * sgncos (φ + -t) := by
  have key := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 2*Real.pi)
    (f := fun φ => sgncos φ * sgncos (φ + t)) (d := 2*Real.pi)
  rw [show (2*Real.pi) - (2*Real.pi) = 0 by ring, sub_zero] at key
  rw [← key]
  apply intervalIntegral.integral_congr
  intro x _
  have h1 : sgncos (2*Real.pi - x) = sgncos x := by
    simp only [sgncos, Real.cos_two_pi_sub]
  have h2 : sgncos (2*Real.pi - x + t) = sgncos (x + -t) := by
    have harg : Real.cos (2*Real.pi - x + t) = Real.cos (x + -t) := by
      rw [show 2*Real.pi - x + t = (t - x) + 2*Real.pi by ring, Real.cos_add_two_pi]
      rw [show t - x = -(x + -t) by ring, Real.cos_neg]
    simp only [sgncos, harg]
  simp only [h1, h2]

/-! ### 主积分（一般 `t`）与最终定理 -/

theorem autocorr_integral (t : ℝ) (ht : |t| ≤ Real.pi) :
    ∫ φ in (0:ℝ)..(2*Real.pi), sgncos φ * sgncos (φ + t) = 2*Real.pi - 4*|t| := by
  rcases le_or_gt 0 t with ht0 | htneg
  · rw [autocorr_nonneg t ht0 (by rwa [abs_of_nonneg ht0] at ht), abs_of_nonneg ht0]
  · have hbnd : -t ≤ Real.pi := by rw [← abs_of_neg htneg]; exact ht
    rw [autocorr_even t, autocorr_nonneg (-t) (by linarith) hbnd, abs_of_neg htneg]

/-- **自相关积分恒等式**：圆周取整符号的自相关积分。 -/
theorem autocorr (t : ℝ) (ht : |t| ≤ Real.pi) :
    (1 / (2 * Real.pi)) * ∫ φ in (0:ℝ)..(2 * Real.pi), sgncos φ * sgncos (φ + t)
      = 1 - 2 * |t| / Real.pi := by
  rw [autocorr_integral t ht]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi2 : Real.pi ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **三角波与 Fourier 级数**：`(8/π²)∑_{m odd} cos(mt)/m² = 1 − 2|t|/π`。 -/
theorem fourier_eq_triangle (t : ℝ) (ht : |t| ≤ Real.pi) :
    (8 / Real.pi ^ 2) * ∑' (m : ℕ),
        (if m % 2 = 1 then Real.cos (m * t) / (m : ℝ) ^ 2 else 0)
      = 1 - 2 * |t| / Real.pi := by
  rw [triangle_wave_fourier t ht]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi2 : Real.pi ^ 2 ≠ 0 := by positivity
  field_simp
  ring

end

end

end SDPFormal
