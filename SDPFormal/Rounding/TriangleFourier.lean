module

public import Mathlib

set_option maxHeartbeats 1000000

open Finset
open Polynomial
open scoped BigOperators

namespace SDPFormal

@[expose] public section

variable {n : ℕ}

/-! ## 余弦核的半正定性

论文中"每个调和项非负"的关键一步。对任意角度 `θ₁…θₙ`、任意谐波次数 `m`，
核矩阵 `K_{ij} = cos(m(θᵢ − θⱼ))` 是半正定的。

核心恒等式：`cos(a − b) = cos a cos b + sin a sin b`，于是二次型
`∑ᵢⱼ vᵢ vⱼ K_{ij} = (∑ᵢ vᵢ cos(mθᵢ))² + (∑ᵢ vᵢ sin(mθᵢ))² ≥ 0`。
-/

/-- 单个调和项的余弦核二次型恒非负（显式形式）。-/
theorem cos_kernel_psd (θ : Fin n → ℝ) (m : ℕ) (v : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * Real.cos (m * (θ i - θ j)) * v j := by
  have hcos : ∀ i j : Fin n,
      Real.cos (m * (θ i - θ j))
        = Real.cos (m * θ i) * Real.cos (m * θ j)
          + Real.sin (m * θ i) * Real.sin (m * θ j) := by
    intro i j
    rw [mul_sub, Real.cos_sub]
  have hA : ∑ i, ∑ j, v i * (Real.cos (m * θ i) * Real.cos (m * θ j)) * v j
      = (∑ i, v i * Real.cos (m * θ i)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have hB : ∑ i, ∑ j, v i * (Real.sin (m * θ i) * Real.sin (m * θ j)) * v j
      = (∑ i, v i * Real.sin (m * θ i)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  calc
    ∑ i, ∑ j, v i * Real.cos (m * (θ i - θ j)) * v j
        = ∑ i, ∑ j, (v i * (Real.cos (m * θ i) * Real.cos (m * θ j)) * v j
                     + v i * (Real.sin (m * θ i) * Real.sin (m * θ j)) * v j) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [hcos]; ring
    _ = (∑ i, ∑ j, v i * (Real.cos (m * θ i) * Real.cos (m * θ j)) * v j)
          + (∑ i, ∑ j, v i * (Real.sin (m * θ i) * Real.sin (m * θ j)) * v j) := by
          simp_rw [Finset.sum_add_distrib]
    _ = (∑ i, v i * Real.cos (m * θ i)) ^ 2
          + (∑ i, v i * Real.sin (m * θ i)) ^ 2 := by rw [hA, hB]
    _ ≥ 0 := by positivity

/-- 带非负权重的**有限和**余弦核二次型仍非负。这正是论文"每个调和项非负 ⟹ 有限和项非负"的形式，
可直接用于把三角波级数的每个（非负系数的）调和项累加。 -/
theorem weighted_cos_kernel_psd (θ : Fin n → ℝ) (c : ℕ → ℝ) (hc : ∀ m, 0 ≤ c m)
    (s : Finset ℕ) (v : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * (∑ m ∈ s, c m * Real.cos (m * (θ i - θ j))) * v j := by
  have key : ∀ i j : Fin n,
      v i * (∑ m ∈ s, c m * Real.cos (m * (θ i - θ j))) * v j
        = ∑ m ∈ s, c m * (v i * Real.cos (m * (θ i - θ j)) * v j) := by
    intro i j
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro m _; ring
  rw [show ∑ i, ∑ j, v i * (∑ m ∈ s, c m * Real.cos (m * (θ i - θ j))) * v j
        = ∑ m ∈ s, c m * (∑ i, ∑ j, v i * Real.cos (m * (θ i - θ j)) * v j) from by
        simp_rw [key]
        rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]]
  exact Finset.sum_nonneg (fun m _ => mul_nonneg (hc m) (cos_kernel_psd θ m v))

/-- 余弦核矩阵 `K_{ij} = cos(m(θᵢ − θⱼ))` 半正定。可直接用于 SDP 论证。-/
theorem cosKernel_posSemidef (θ : Fin n → ℝ) (m : ℕ) :
    Matrix.PosSemidef (fun i j => Real.cos (m * (θ i - θ j))) := by
  set M : Matrix (Fin n) (Fin n) ℝ := fun i j => Real.cos (m * (θ i - θ j)) with hM
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · -- 实对称
    refine Matrix.IsHermitian.ext ?_
    intro i j
    simp only [star_trivial, hM]
    have h : m * (θ j - θ i) = -(m * (θ i - θ j)) := by ring
    rw [h, Real.cos_neg]
  · -- 二次型非负
    intro x
    rw [star_trivial]
    have hq : x ⬝ᵥ M.mulVec x
        = ∑ i, ∑ j, x i * Real.cos (m * (θ i - θ j)) * x j := by
      simp only [hM, Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [hq]
    exact cos_kernel_psd θ m x

/-! ## 奇数调和数平方倒数和：`∑_{m odd} 1/m² = π²/8`

这是三角波 Fourier 级数 `∑_{m odd} cos(mt)/m² = π²/8 − π|t|/4` 在 `t = 0` 处的取值，
也是其常数项。由 Basel 问题 `∑ 1/n² = π²/6` 拆出偶数项（`= π²/24`）得到。
-/

/-- `∑_{k≥0} 1/(2k+1)² = π²/8`（三角波级数的常数项 / `t = 0` 特例）。-/
theorem odd_inv_sq_hasSum :
    HasSum (fun k : ℕ => (1 : ℝ) / (↑(2 * k + 1)) ^ 2) (Real.pi ^ 2 / 8) := by
  set f : ℕ → ℝ := fun n => (1 : ℝ) / (n : ℝ) ^ 2 with hf
  have hTotal : HasSum f (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hEven : HasSum (fun k => f (2 * k)) (Real.pi ^ 2 / 24) := by
    have h : HasSum (fun k : ℕ => (1 / 4 : ℝ) * (1 / (k : ℝ) ^ 2))
        ((1 / 4) * (Real.pi ^ 2 / 6)) :=
      hasSum_zeta_two.mul_left _
    have h2 : (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 := by ring
    rw [h2] at h
    refine h.congr_fun ?_
    intro k
    show f (2 * k) = (1 / 4 : ℝ) * (1 / (k : ℝ) ^ 2)
    simp only [hf]
    push_cast
    ring_nf
  have hOddS : Summable (fun k : ℕ => f (2 * k + 1)) := by
    have hshift : Summable (fun k : ℕ => f (k + 1)) :=
      (summable_nat_add_iff (f := f) 1).mpr hTotal.summable
    refine Summable.of_nonneg_of_le (g := fun k : ℕ => f (2 * k + 1))
      (f := fun k : ℕ => f (k + 1)) ?_ ?_ hshift
    · intro k; simp only [hf]; positivity
    · intro k; simp only [hf]; push_cast
      apply one_div_le_one_div_of_le (a := ((k : ℝ) + 1) ^ 2) (b := (2 * (k : ℝ) + 1) ^ 2)
      · positivity
      · apply pow_le_pow_left₀ (by positivity); linarith
  have hval : ∑' k, f (2 * k + 1) = Real.pi ^ 2 / 8 := by
    have h := tsum_even_add_odd hEven.summable hOddS
    rw [hEven.tsum_eq, hTotal.tsum_eq] at h
    linarith
  have hsum := hOddS.hasSum
  rw [hval] at hsum
  simpa only [hf] using hsum

/-- `∑' k, 1/(2k+1)² = π²/8`（`tsum` 形式）。-/
theorem odd_inv_sq_tsum :
    ∑' k : ℕ, (1 : ℝ) / (↑(2 * k + 1)) ^ 2 = Real.pi ^ 2 / 8 :=
  odd_inv_sq_hasSum.tsum_eq

theorem bernoulli_two_eval (x : ℝ) :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x = x^2 - x + 1/6 := by
  have hpoly : (Polynomial.bernoulli 2 : ℚ[X]) =
      Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (1/6) := by
    simp only [Polynomial.bernoulli]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero]
    simp [_root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two,
      Nat.choose_self, Nat.choose_zero_right,
      Polynomial.monomial_one_right_eq_X_pow]
    ring
  rw [hpoly]
  simp

theorem hasSum_cos_div_sq (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun n : ℕ => Real.cos (2 * Real.pi * n * x) / (n:ℝ)^2)
      (Real.pi^2 * (x^2 - x + 1/6)) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) (by norm_num) hx
  have hfun : (fun n : ℕ => (1:ℝ)/(n:ℝ)^2 * Real.cos (2*Real.pi*n*x))
      = (fun n : ℕ => Real.cos (2*Real.pi*n*x)/(n:ℝ)^2) := by
    funext n; ring
  rw [hfun] at h
  have hb : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2*1))).eval x
      = x^2 - x + 1/6 := by
    simpa using bernoulli_two_eval x
  rw [hb] at h
  have hnum : ((-1:ℝ)^(1+1) * (2*Real.pi)^(2*1)/2/(↑(2*1).factorial)) = Real.pi^2 := by
    norm_num; ring
  rw [hnum] at h
  exact h

theorem triangle_wave_fourier_nonneg (t : ℝ) (h0 : 0 ≤ t) (hπ : t ≤ Real.pi) :
    ∑' (m : ℕ), (if m % 2 = 1 then Real.cos (m * t) / (m : ℝ) ^ 2 else 0)
      = Real.pi ^ 2 / 8 - Real.pi * t / 4 := by
  set x : ℝ := t / (2 * Real.pi) with hxdef
  have hxe : 2 * Real.pi * x = t := by
    rw [hxdef]; field_simp
  have hxhalf : x ≤ 1/2 := by
    rw [hxdef, div_le_iff₀ (by positivity : (0:ℝ) < 2*Real.pi)]
    nlinarith [Real.pi_pos, hπ]
  have hxmem : x ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨?_, by linarith⟩
    rw [hxdef]; positivity
  have hx2mem : 2*x ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by linarith [hxmem.1], by linarith⟩
  -- 不透明函数 f
  set f : ℕ → ℝ := fun n => Real.cos (↑n * t) / (↑n)^2 with hf
  have hS : HasSum f (Real.pi^2 * (x^2 - x + 1/6)) := by
    have hbase := hasSum_cos_div_sq x hxmem
    have hfun : (fun n : ℕ => Real.cos (2*Real.pi*n*x) / (n:ℝ)^2) = f := by
      funext n
      rw [hf]
      have harg : 2*Real.pi*n*x = ↑n * t := by
        rw [show 2*Real.pi*n*x = ↑n*(2*Real.pi*x) by ring, hxe]
      rw [harg]
    rw [hfun] at hbase
    exact hbase
  have hT : HasSum (fun n : ℕ => Real.cos (↑(2*n) * t) / (n:ℝ)^2)
      (Real.pi^2 * ((2*x)^2 - 2*x + 1/6)) := by
    have hbase := hasSum_cos_div_sq (2*x) hx2mem
    refine hbase.congr_fun ?_
    intro n
    have harg : 2*Real.pi*n*(2*x) = ↑(2*n) * t := by
      rw [show 2*Real.pi*n*(2*x) = ↑(2*n)*(2*Real.pi*x) by push_cast; ring, hxe]
    rw [harg]
  have hE : HasSum (fun k : ℕ => f (2*k))
      ((1/4) * (Real.pi^2 * ((2*x)^2 - 2*x + 1/6))) := by
    refine (hT.mul_left (1/4)).congr_fun ?_
    intro k
    rw [hf]
    push_cast
    ring
  have ho : Summable (fun k : ℕ => f (2*k+1)) :=
    hS.summable.comp_injective (i := fun k : ℕ => 2*k+1)
      (by intro a b hab; beta_reduce at hab; omega)
  have hsplit := tsum_even_add_odd (f := f) hE.summable ho
  have hSval : ∑' k : ℕ, f k = Real.pi^2 * (x^2 - x + 1/6) := hS.tsum_eq
  have hEval : (∑' k : ℕ, f (2*k)) = (1/4) * (Real.pi^2 * ((2*x)^2 - 2*x + 1/6)) := hE.tsum_eq
  have hOdd : (∑' k : ℕ, f (2*k+1))
      = Real.pi^2 * (x^2 - x + 1/6) - (1/4) * (Real.pi^2 * ((2*x)^2 - 2*x + 1/6)) := by
    rw [hSval, hEval] at hsplit
    linarith
  -- 目标左端 = 奇数项级数
  set g : ℕ → ℝ := fun n => if n % 2 = 1 then f n else 0 with hg
  have hg_even : Summable (fun k : ℕ => g (2*k)) := by
    have hz : (fun k : ℕ => g (2*k)) = fun _ => 0 := by
      funext k; simp only [hg]; rw [if_neg (by omega)]
    rw [hz]; exact summable_zero
  have hg_odd : Summable (fun k : ℕ => g (2*k+1)) := by
    have heq : (fun k : ℕ => g (2*k+1)) = fun k => f (2*k+1) := by
      funext k; simp only [hg]; rw [if_pos (by omega)]
    rw [heq]; exact ho
  have hgsplit := tsum_even_add_odd (f := g) hg_even hg_odd
  have hge : (∑' k : ℕ, g (2*k)) = 0 := by
    have hz : (fun k : ℕ => g (2*k)) = fun _ => 0 := by
      funext k; simp only [hg]; rw [if_neg (by omega)]
    rw [hz]; exact tsum_zero
  have hgo : (∑' k : ℕ, g (2*k+1)) = ∑' k : ℕ, f (2*k+1) := by
    apply tsum_congr; intro k; simp only [hg]; rw [if_pos (by omega)]
  have htarget : (∑' (m : ℕ), (if m % 2 = 1 then Real.cos (m * t) / (m : ℝ)^2 else 0))
      = Real.pi^2 * (x^2 - x + 1/6) - (1/4) * (Real.pi^2 * ((2*x)^2 - 2*x + 1/6)) := by
    have hEq : (∑' (m : ℕ), (if m % 2 = 1 then Real.cos (m * t) / (m : ℝ)^2 else 0))
        = ∑' m : ℕ, g m := by
      apply tsum_congr; intro m
      simp only [hg, hf]
    rw [hEq, ← hgsplit, hge, zero_add, hgo, hOdd]
  rw [htarget, ← hxe]
  ring

theorem triangle_wave_fourier (t : ℝ) (ht : |t| ≤ Real.pi) :
    ∑' (m : ℕ), (if m % 2 = 1 then Real.cos (m * t) / (m : ℝ) ^ 2 else 0)
      = Real.pi ^ 2 / 8 - Real.pi * |t| / 4 := by
  by_cases h0 : 0 ≤ t
  · rw [abs_of_nonneg h0]
    exact triangle_wave_fourier_nonneg t h0 (by rwa [abs_of_nonneg h0] at ht)
  · have hlt : t < 0 := lt_of_not_ge h0
    have hneg : |t| = -t := abs_of_neg hlt
    have ht' : -t ≤ Real.pi := by rw [← hneg]; exact ht
    have hpos : 0 ≤ -t := by linarith
    rw [hneg]
    have hcos : (∑' m : ℕ, (if m % 2 = 1 then Real.cos (↑m * t) / (↑m)^2 else 0))
        = ∑' m : ℕ, (if m % 2 = 1 then Real.cos (↑m * (-t)) / (↑m)^2 else 0) := by
      apply tsum_congr; intro m
      by_cases hm : m % 2 = 1
      · rw [if_pos hm, if_pos hm]
        rw [show (↑m : ℝ) * (-t) = -(↑m * t) by ring, Real.cos_neg]
      · rw [if_neg hm, if_neg hm]
    rw [hcos]
    exact triangle_wave_fourier_nonneg (-t) hpos ht'

end

end SDPFormal
