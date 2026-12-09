import Audit11.Cube.CubeWalshSpectrum

/-!
Module `Audit11.Cube.CubeSpectralCounts`: Spectral counts on the cube (standalone research module).

See `Audit11/Cube/README.md` for the group layout.
-/

open Finset Polynomial SDPFormal
noncomputable section
namespace Paper11

variable {k : ℕ}

private theorem charpoly_scalar_real (E : Type*) [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (t : ℝ) : (t • (LinearMap.id : Module.End ℝ E)).charpoly = (X - C t) ^ Module.finrank ℝ E := by
  let b := Module.finBasis ℝ E
  rw [← LinearMap.charpoly_toMatrix _ b, map_smul, LinearMap.toMatrix_id,
    Matrix.smul_one_eq_diagonal, Matrix.charpoly_diagonal]
  simp

private def coordinateBasisEquiv {I J E : Type*} [Fintype J] [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis J ℝ E) : (I → E) ≃ₗ[ℝ] (J × I → ℝ) where
  toFun f i := b.equivFun (f i.2) i.1
  invFun f i := b.equivFun.symm (fun j => f (j,i))
  left_inv f := funext fun i => b.equivFun.symm_apply_apply (f i)
  right_inv f := funext fun i => congrFun (b.equivFun.apply_symm_apply (fun j => f (j,i.2))) i.1
  map_add' u v := by funext i; simp
  map_smul' c u := by funext i; simp

private theorem charpoly_pi_blocks {I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E] (T : I → Module.End ℝ E) :
    (LinearMap.pi fun i => (T i).comp (LinearMap.proj i)).charpoly = ∏ i, (T i).charpoly := by
  let b := Module.finBasis ℝ E
  let e : (I → E) ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) × I → ℝ) := coordinateBasisEquiv b
  let B := Module.Basis.ofEquivFun e
  let single (i : Fin (Module.finrank ℝ E) × I) : Fin (Module.finrank ℝ E) × I → ℝ := Pi.single i 1
  have hh : LinearMap.toMatrix B B (LinearMap.pi fun i => (T i).comp (LinearMap.proj i)) =
      Matrix.blockDiagonal (fun i => LinearMap.toMatrix b b (T i)) := by
    ext ⟨j,i⟩ ⟨m,l⟩
    rw [LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply]
    rw [show B (m,l) = e.symm (single (m,l)) from congrFun (Module.Basis.coe_ofEquivFun e) (m,l)]
    change b.equivFun (T i (b.equivFun.symm (fun q => single (m,l) (q,i)))) j = _
    by_cases h : i = l
    · subst l
      rw [Matrix.blockDiagonal_apply_eq, LinearMap.toMatrix_apply]
      have hs : (fun q => single (m,i) (q,i)) = b.equivFun (b m) := by
        funext q
        by_cases he : q = m
        · subst q; simp [single]
        · simp [single, he, Ne.symm he]
      rw [hs, LinearEquiv.symm_apply_apply, Module.Basis.equivFun_apply]
    · rw [Matrix.blockDiagonal_apply_ne _ _ _ h]
      have hs : (fun q => single (m,l) (q,i)) = 0 := by
        funext q
        simp [single, h]
      rw [hs, map_zero, map_zero, map_zero, Pi.zero_apply]
  rw [← LinearMap.charpoly_toMatrix _ B, hh]
  let M := fun i => LinearMap.toMatrix b b (T i)
  have he : (Matrix.blockDiagonal M).charmatrix = Matrix.blockDiagonal (fun i => (M i).charmatrix) := by
    ext ⟨j,i⟩ ⟨m,l⟩ : 1
    by_cases h : i = l
    · subst l
      rw [Matrix.blockDiagonal_apply_eq]
      by_cases he : j = m
      · subst m
        simp [Matrix.charmatrix_apply_eq]
      · rw [Matrix.charmatrix_apply_ne _ _ _ (fun h => he (congrArg Prod.fst h)),
          Matrix.blockDiagonal_apply_eq, Matrix.charmatrix_apply_ne _ _ _ he]
    · have hn : (j,i) ≠ (m,l) := fun eq => h (congrArg Prod.snd eq)
      rw [Matrix.charmatrix_apply_ne _ _ _ hn, Matrix.blockDiagonal_apply_ne _ _ _ h,
        Matrix.blockDiagonal_apply_ne _ _ _ h, map_zero, neg_zero]
  change (Matrix.blockDiagonal M).charpoly = _
  rw [Matrix.charpoly, he, Matrix.det_blockDiagonal]
  exact Finset.prod_congr rfl fun i _ => LinearMap.charpoly_toMatrix (T i) b

private theorem charpoly_rankOne_add (E : Type*) [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (l : E →ₗ[ℝ] ℝ) (u : E) (hn : l u ≠ 0) (d c : ℝ) :
    (d • (LinearMap.id : Module.End ℝ E) + c • l.smulRight u).charpoly =
      (X - C (d+c*l u)) * (X - C d) ^ (Module.finrank ℝ E-1) := by
  let u₀ := (l u)⁻¹ • u
  have hu : l u₀ = 1 := by simp [u₀, smul_eq_mul, hn]
  have hsplit (v : E) : l (v-(l v) • u₀) = 0 := by simp [hu]
  let e : E ≃ₗ[ℝ] (ℝ × LinearMap.ker l) :=
    { toFun := fun v => (l v, ⟨v-(l v) • u₀, LinearMap.mem_ker.mpr (hsplit v)⟩)
      invFun := fun v => v.1 • u₀ + v.2.val
      left_inv := fun v => by simp
      right_inv := fun v => by
        have hv : l v.2.val = 0 := LinearMap.mem_ker.mp v.2.property
        apply Prod.ext
        · simp [hu,hv]
        · apply Subtype.ext
          simp [hu,hv]
      map_add' := fun v w => by
        apply Prod.ext
        · exact l.map_add _ _
        · apply Subtype.ext
          change v+w-(l (v+w)) • u₀ = (v-(l v) • u₀)+(w-(l w) • u₀)
          rw [map_add, add_smul]
          abel
      map_smul' := fun r v => by
        apply Prod.ext
        · exact l.map_smul _ _
        · apply Subtype.ext
          change r • v-(l (r • v)) • u₀ = r • (v-(l v) • u₀)
          simp only [map_smul, smul_sub, smul_smul, smul_eq_mul] }
  let T : Module.End ℝ E := d • LinearMap.id + c • l.smulRight u
  have hdim : Module.finrank ℝ (LinearMap.ker l) = Module.finrank ℝ E-1 := by
    have hs : Function.Surjective l := fun r => ⟨r • u₀, by simp [hu]⟩
    have hh := LinearMap.finrank_range_add_finrank_ker l
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self] at hh
    omega
  have hconj : e.conj T = ((d+c*l u) • (LinearMap.id : Module.End ℝ ℝ)).prodMap
      (d • (LinearMap.id : Module.End ℝ (LinearMap.ker l))) := by
    apply LinearMap.ext
    rintro ⟨r,w⟩
    rw [LinearEquiv.conj_apply_apply]
    have hw : l w.val = 0 := LinearMap.mem_ker.mp w.property
    have hu' : u = (l u) • u₀ := by simp [u₀, smul_smul, hn]
    have hf : T (r • u₀+w.val) = ((d+c*l u)*r) • u₀ + d • w.val := by
      conv_lhs => simp only [T, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_add, map_smul, hu, smul_eq_mul, mul_one, hw, add_zero]
      conv_lhs => rw [hu']
      module
    change e (T (r • u₀+w.val)) = _
    rw [hf]
    apply Prod.ext
    · change l (((d+c*l u)*r) • u₀ + d • w.val) = (d+c*l u)*r
      simp [hu,hw]
    · apply Subtype.ext
      change ((d+c*l u)*r) • u₀ + d • w.val -
        l (((d+c*l u)*r) • u₀ + d • w.val) • u₀ = d • w.val
      simp [hu,hw, add_sub_cancel_left]
  have hh := congrArg (fun f : Module.End ℝ (ℝ × (LinearMap.ker l)) => f.charpoly) hconj
  rw [LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap, charpoly_scalar_real, charpoly_scalar_real,
    Module.finrank_self, pow_one, hdim] at hh
  exact hh

theorem weighted_normal_space_finrank (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    Module.finrank ℝ (weightedNormalSpace p) = k-1 := by
  have hq : weightedNormalPairing p (fun i => Real.sqrt (p i)) = 1 := by
    show weightedNormal p _ = 1
    simpa [weightedNormal, Real.mul_self_sqrt (hp _)] using hsum
  have hs : Function.Surjective (weightedNormalPairing p) := fun r => ⟨r • (fun i => Real.sqrt (p i)), by simp [hq]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (weightedNormalPairing p)
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at h
  change 1 + Module.finrank ℝ (weightedNormalSpace p) = k at h
  omega

theorem weighted_cube_charpoly_product (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (a : ℝ) :
    (weightedCubeHessianOperator p hp hsum a).charpoly = ∏ A, (walshBlockMap p hp hsum a A).charpoly := by
  rw [weightedCubeHessianOperator, LinearEquiv.charpoly_conj]
  exact charpoly_pi_blocks _

private theorem symmDiff_singleton_eq (A : Finset (Fin k)) (i : Fin k) :
    symmDiff A {i} = if i ∈ A then A.erase i else insert i A := by
  by_cases h : i ∈ A
  · simp only [h, ite_true]
    ext j
    by_cases he : j = i <;> simp_all [Finset.mem_symmDiff]
  · simp only [h, ite_false]
    ext j
    by_cases he : j = i <;> simp_all [Finset.mem_symmDiff]

private theorem weights_lt_one (hk : 2 ≤ k) (p : Fin k → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) (i : Fin k) : p i < 1 := by
  let z : Fin k := ⟨0,by omega⟩
  let o : Fin k := ⟨1,by omega⟩
  have hzo : z ≠ o := by
    intro h
    have := congrArg Fin.val h
    simp [z,o] at this
  obtain ⟨j,hj⟩ : ∃ j : Fin k, j ≠ i := by
    by_cases h : z = i
    · exact ⟨o, fun ho => hzo (h.trans ho.symm)⟩
    · exact ⟨z,h⟩
  have hh := Finset.single_le_sum (s := univ.erase i) (fun j _ => (hp j).le) (mem_erase.mpr ⟨hj,mem_univ _⟩)
  have he := Finset.sum_erase_add (univ : Finset (Fin k)) p (mem_univ i)
  rw [hsum] at he
  linarith [hp j]

private theorem normal_project_fixes (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (v : weightedNormalSpace p) : weightedNormalProjection p hp hsum v.val = v := by
  have hv : weightedNormal p v.val = 0 := LinearMap.mem_ker.mp v.property
  apply Subtype.ext
  funext i
  change v.val i - Real.sqrt (p i)*weightedNormal p v.val = v.val i
  rw [hv, mul_zero, sub_zero]

private theorem compressed_diagonal_constant (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (r : ℝ) : compressedDiagonalBlock p hp hsum (fun _ => r) = r • LinearMap.id := by
  apply LinearMap.ext
  intro v
  change weightedNormalProjection p hp hsum (r • v.val) = r • v
  rw [map_smul, normal_project_fixes]

private def normalSpaceCoordinate (p : Fin k → ℝ) (i : Fin k) : weightedNormalSpace p →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (weightedNormalSpace p).subtype

private theorem projected_axis_coordinate (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (i : Fin k) : normalSpaceCoordinate p i (weightedNormalProjection p hp hsum (axis i)) = 1-p i := by
  change axis i i - Real.sqrt (p i) * weightedNormal p (axis i) = _
  have hn : weightedNormal p (axis i) = Real.sqrt (p i) := by simp [weightedNormal, axis, mul_ite]
  simp [hn, axis, Real.mul_self_sqrt (hp i)]

private theorem compressed_diagonal_rankOne (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (i : Fin k) (r c : ℝ) : compressedDiagonalBlock p hp hsum (fun j => r + if j = i then c else 0) =
      r • LinearMap.id + c • (normalSpaceCoordinate p i).smulRight (weightedNormalProjection p hp hsum (axis i)) := by
  apply LinearMap.ext
  intro v
  have h (j : Fin k) : (r + (if j = i then c else 0))*v.val j = (r • v.val + (c*v.val i) • axis i) j := by
    by_cases hj : j = i
    · subst j; simp [axis]; ring
    · simp [axis, hj]
  change weightedNormalProjection p hp hsum (fun j => (r + if j = i then c else 0)*v.val j) = _
  rw [show (fun j => (r + if j = i then c else 0)*v.val j) = _ from funext h, map_add, map_smul,
    map_smul, normal_project_fixes]
  simp [normalSpaceCoordinate, smul_smul]

private theorem charpoly_scaled_compressed_rankOne (k : ℕ) (hk : 2 ≤ k) (p : Fin k → ℝ)
    (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) (i : Fin k) (r c : ℝ) :
    ((2:ℝ) • compressedDiagonalBlock p (fun i => (hp i).le) hsum (fun j => r + if j = i then c else 0)).charpoly =
      (X - C (2*(r+c*(1-p i)))) * (X - C (2*r))^(k-2) := by
  rw [compressed_diagonal_rankOne, smul_add, smul_smul, smul_smul]
  let l := normalSpaceCoordinate p i
  let u := weightedNormalProjection p (fun i => (hp i).le) hsum (axis i)
  have hcoord : l u = 1-p i := projected_axis_coordinate p _ hsum i
  have hn : l u ≠ 0 := by rw [hcoord]; exact (sub_pos.mpr (weights_lt_one hk p hp hsum i)).ne'
  rw [charpoly_rankOne_add _ l u hn, hcoord, weighted_normal_space_finrank p (fun j => (hp j).le) hsum]
  rw [show (2:ℝ)*r + 2*c*(1-p i) = 2*(r+c*(1-p i)) by ring, Nat.sub_sub]

theorem walsh_constant_block_charpoly (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (a : ℝ) (A : Finset (Fin k)) (r : ℝ) (h : walshSlack a A = fun _ => r) :
    (walshBlockMap p hp hsum a A).charpoly = (X - C (2*r))^(k-1) := by
  rw [walshBlockMap, h, compressed_diagonal_constant, smul_smul, charpoly_scalar_real, weighted_normal_space_finrank p hp hsum]

theorem walsh_singleton_block_charpoly (hk : 2 ≤ k) (p : Fin k → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) (a : ℝ) (i : Fin k) :
    (walshBlockMap p (fun i => (hp i).le) hsum a {i}).charpoly =
      (X - C (2*(a*(1-p i)-1))) * (X - C (-2))^(k-2) := by
  rw [walshBlockMap, show walshSlack a {i} = fun j => -1 + if j = i then a else 0 from ?_]
  · have h := charpoly_scaled_compressed_rankOne k hk p hp hsum i (-1) a
    rw [show (2:ℝ)*(-1+a*(1-p i)) = 2*(a*(1-p i)-1) by ring, show (2:ℝ)*(-1) = -2 by norm_num] at h
    exact h
  · funext j
    unfold walshSlack
    rw [symmDiff_singleton_eq]
    by_cases hj : j = i
    · subst j; simp [sub_eq_add_neg, add_comm]
    · simp [hj, Finset.card_insert_of_notMem, Finset.mem_singleton]

private theorem empty_block_slack (k : ℕ) (a : ℝ) : walshSlack (k := k) a ∅ = fun _ => 0 := by
  funext i
  have h : symmDiff (∅ : Finset (Fin k)) {i} = {i} := bot_symmDiff _
  simp [walshSlack, h]

private theorem high_block_slack (A : Finset (Fin k)) (h : 3 ≤ A.card) (a : ℝ) :
    walshSlack a A = fun _ => -1 := by
  funext i
  have hcard : 2 ≤ (symmDiff A {i}).card := by
    rw [symmDiff_singleton_eq]
    split
    · rename_i hi
      rw [Finset.card_erase_of_mem hi]; omega
    · rename_i hi
      rw [Finset.card_insert_of_notMem hi]; omega
  have hne : symmDiff A {i} ≠ ∅ := by intro h; rw [h,card_empty] at hcard; omega
  have h1 : (symmDiff A {i}).card ≠ 1 := by omega
  simp [walshSlack, hne, h1]

private theorem full_two_block_slack (a : ℝ) :
    walshSlack (k := 2) a univ = fun _ => 0 := by
  funext i
  have hh := symmDiff_singleton_eq (univ : Finset (Fin 2)) i
  simp only [Finset.mem_univ, ite_true] at hh
  have hc : ((univ : Finset (Fin 2)).erase i).card = 1 := by simp [Finset.card_erase_of_mem (mem_univ i)]
  have hn : (univ : Finset (Fin 2)).erase i ≠ ∅ := by intro h; rw [h] at hc; simp at hc
  simp [walshSlack, hh, hc, hn]

private theorem three_pair_block_slack (a : ℝ) (i : Fin 3) :
    walshSlack a (univ.erase i) = fun j => if j = i then -1 else 0 := by
  funext j
  let A := (univ : Finset (Fin 3)).erase i
  have hA : A.card = 2 := by simp [A, Finset.card_erase_of_mem (mem_univ i)]
  by_cases h : j = i
  · subst j
    have hi : i ∉ A := Finset.notMem_erase _ _
    have hB : (symmDiff A {i}).card = 3 := by
      rw [symmDiff_singleton_eq, ite_eq_right hi, Finset.card_insert_of_notMem hi, hA]
    have hn : symmDiff A {i} ≠ ∅ := by intro he; rw [he] at hB; simp at hB
    change (if symmDiff A {i} = ∅ then a-1 else if (symmDiff A {i}).card = 1 then 0 else -1) = _
    rw [ite_eq_right hn, hB]
    norm_num
  · have hj : j ∈ A := mem_erase.mpr ⟨h,mem_univ _⟩
    have hB : (symmDiff A {j}).card = 1 := by
      rw [symmDiff_singleton_eq, ite_eq_left hj, Finset.card_erase_of_mem hj, hA]
    have hn : symmDiff A {j} ≠ ∅ := by intro he; rw [he] at hB; simp at hB
    change (if symmDiff A {j} = ∅ then a-1 else if (symmDiff A {j}).card = 1 then 0 else -1) = _
    rw [ite_eq_right hn, hB, ite_eq_right h]
    norm_num

theorem walsh_three_pair_block_charpoly (p : Fin 3 → ℝ) (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1)
    (a : ℝ) (i : Fin 3) : (walshBlockMap p (fun i => (hp i).le) hsum a (univ.erase i)).charpoly =
      (X - C (-2*(1-p i))) * X := by
  rw [walshBlockMap, three_pair_block_slack]
  have h := charpoly_scaled_compressed_rankOne 3 (by omega) p hp hsum i 0 (-1)
  rw [show (2:ℝ)*(0 + (-1)*(1-p i)) = -2*(1-p i) by ring] at h
  simpa only [zero_add, mul_zero, C_0, sub_zero, Nat.reduceSub, pow_one] using h

/-- Full characteristic polynomial of the weighted two-dimensional cube, on its tangent space. -/
theorem cube_two_weighted_charpoly (p : Fin 2 → ℝ) (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) (a : ℝ) :
    (weightedCubeHessianOperator p (fun i => (hp i).le) hsum a).charpoly =
      X^2 * (X - C (2*(a*p 1-1))) * (X - C (2*(a*p 0-1))) := by
  rw [weighted_cube_charpoly_product]
  have hs : (univ : Finset (Finset (Fin 2))) = {∅, {(0:Fin 2)}, {(1:Fin 2)}, univ} := by decide
  rw [hs, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton, walsh_constant_block_charpoly _ _ _ _ _ 0 (empty_block_slack 2 a),
    walsh_constant_block_charpoly _ _ _ _ _ 0 (full_two_block_slack a),
    walsh_singleton_block_charpoly (by omega) p hp hsum a 0, walsh_singleton_block_charpoly (by omega) p hp hsum a 1]
  rw [Fin.sum_univ_two] at hsum
  have h₀ : 1-p 0 = p 1 := by linarith
  have h₁ : 1-p 1 = p 0 := by linarith
  rw [h₀,h₁]
  simp
  ring

/-- Full tangent characteristic polynomial for positive weights in dimension three.
Coincident eigenvalues contribute all their block multiplicities. -/
theorem cube_three_weighted_charpoly (p : Fin 3 → ℝ) (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) (a : ℝ) :
    (weightedCubeHessianOperator p (fun i => (hp i).le) hsum a).charpoly =
      X^5 * (X - C (-2))^5 * (∏ i, (X - C (2*(a*(1-p i)-1)))) * (∏ i, (X - C (-2*(1-p i)))) := by
  rw [weighted_cube_charpoly_product]
  have hs : (univ : Finset (Finset (Fin 3))) = {∅, {(0:Fin 3)}, {(1:Fin 3)}, {(2:Fin 3)},
    univ.erase 0, univ.erase 1, univ.erase 2, univ} := by decide
  rw [hs, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, walsh_constant_block_charpoly _ _ _ _ _ 0 (empty_block_slack 3 a),
    walsh_constant_block_charpoly _ _ _ _ _ (-1) (high_block_slack univ (by simp) a),
    walsh_singleton_block_charpoly (by omega) p hp hsum a 0, walsh_singleton_block_charpoly (by omega) p hp hsum a 1,
    walsh_singleton_block_charpoly (by omega) p hp hsum a 2,
    walsh_three_pair_block_charpoly p hp hsum a 0, walsh_three_pair_block_charpoly p hp hsum a 1,
    walsh_three_pair_block_charpoly p hp hsum a 2]
  simp [Fin.prod_univ_three, show (2*(-1):ℝ) = -2 by norm_num]
  ring

private theorem charpoly_two_directions (E : Type*) [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (T : Module.End ℝ E) (l : E →ₗ[ℝ] ℝ × ℝ) (u v : E) (hu : l u = (1,0)) (hv : l v = (0,1))
    (a b c : ℝ) (ha : T u = a • u) (hb : T v = b • v) (hc : ∀ x : LinearMap.ker l, T x.val = c • x.val) :
    T.charpoly = (X-C a)*(X-C b)*(X-C c)^(Module.finrank ℝ E-2) := by
  let lift : (ℝ × ℝ) →ₗ[ℝ] E := (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight v
  have hLift (w : ℝ × ℝ) : l (lift w) = w := by
    rcases w with ⟨r,s⟩
    ext <;> simp [lift,hu,hv]
  have hKer (w : E) : l (w-lift (l w)) = 0 := by simp [hLift]
  let e : E ≃ₗ[ℝ] ((ℝ × ℝ) × LinearMap.ker l) :=
    { toFun := fun w => (l w, ⟨w - lift (l w), LinearMap.mem_ker.mpr (hKer w)⟩)
      invFun := fun w => lift w.1+w.2.val
      left_inv := fun w => by simp
      right_inv := fun w => by
        have hw : l w.2.val = 0 := LinearMap.mem_ker.mp w.2.property
        apply Prod.ext
        · simp [hLift,hw]
        · apply Subtype.ext
          simp [hLift,hw]
      map_add' := fun w x => by
        apply Prod.ext
        · exact l.map_add _ _
        · apply Subtype.ext
          change w+x-lift (l (w+x)) = (w-lift (l w))+(x-lift (l x))
          rw [map_add, map_add]
          abel
      map_smul' := fun r w => by
        apply Prod.ext
        · exact l.map_smul _ _
        · apply Subtype.ext
          change r • w-lift (l (r • w)) = r • (w-lift (l w))
          simp only [map_smul, smul_sub] }
  let op : Module.End ℝ (ℝ × ℝ) := (a • (LinearMap.id : Module.End ℝ ℝ)).prodMap (b • LinearMap.id)
  have hconj : e.conj T = op.prodMap (c • LinearMap.id) := by
    apply LinearMap.ext
    rintro ⟨⟨r,s⟩,w⟩
    rw [LinearEquiv.conj_apply_apply]
    change e (T (lift (r,s)+w.val)) = _
    have ho : T (lift (r,s)+w.val) = lift (a*r,b*s)+c • w.val := by
      change T (r • u+s • v+w.val) = (a*r) • u+(b*s) • v+c • w.val
      simp only [map_add,map_smul,ha,hb,hc,smul_smul,mul_comm r a,mul_comm s b]
    rw [ho]
    have hw : l w.val = 0 := LinearMap.mem_ker.mp w.property
    apply Prod.ext
    · change l (lift (a*r,b*s)+c • w.val) = (a*r,b*s)
      simp [hLift,hw]
    · apply Subtype.ext
      change lift (a*r,b*s)+c • w.val - lift (l (lift (a*r,b*s)+c • w.val)) = c • w.val
      simp [hLift,hw]
  have hdim : Module.finrank ℝ (LinearMap.ker l) = Module.finrank ℝ E-2 := by
    have he := LinearMap.finrank_range_add_finrank_ker l
    rw [LinearMap.range_eq_top.mpr (fun x => ⟨lift x,hLift x⟩), finrank_top, Module.finrank_prod,
      Module.finrank_self] at he
    omega
  have hh := congrArg (fun f : Module.End ℝ ((ℝ × ℝ) × LinearMap.ker l) => f.charpoly) hconj
  dsimp only [op] at hh
  rw [LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap, LinearMap.charpoly_prodMap,
    charpoly_scalar_real, charpoly_scalar_real, charpoly_scalar_real, Module.finrank_self, pow_one, pow_one, hdim] at hh
  exact hh

private theorem two_character_slack (a : ℝ) (A : Finset (Fin k)) (hA : A.card = 2) :
    walshSlack a A = fun i => if i ∈ A then 0 else -1 := by
  funext i
  by_cases hi : i ∈ A
  · have hB : (symmDiff A {i}).card = 1 := by
      rw [symmDiff_singleton_eq, ite_eq_left hi, Finset.card_erase_of_mem hi, hA]
    have hn : symmDiff A {i} ≠ ∅ := by intro h; rw [h] at hB; simp at hB
    unfold walshSlack
    rw [ite_eq_right hn, hB, ite_eq_left hi]
    norm_num
  · have hB : (symmDiff A {i}).card = 3 := by
      rw [symmDiff_singleton_eq, ite_eq_right hi, Finset.card_insert_of_notMem hi, hA]
    have hn : symmDiff A {i} ≠ ∅ := by intro h; rw [h] at hB; simp at hB
    unfold walshSlack
    rw [ite_eq_right hn, hB, ite_eq_right hi]
    norm_num

private def balancedWeights (k : ℕ) : Fin k → ℝ := fun _ => 1/(k:ℝ)

private theorem balanced_weights_pos (hk : 0 < k) (j : Fin k) : 0 < balancedWeights k j := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  exact one_div_pos.mpr hk'

private theorem balanced_weights_sum (hk : 0 < k) : ∑ j, balancedWeights k j = 1 := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp [balancedWeights, hk']

private theorem balanced_normal_eq (v : Fin k → ℝ) :
    weightedNormal (balancedWeights k) v = Real.sqrt (1/(k:ℝ)) * ∑ j, v j := by
  rw [Finset.mul_sum]
  rfl

private theorem balanced_block_apply (hk : 0 < k) (a : ℝ) (A : Finset (Fin k))
    (v : weightedNormalSpace (balancedWeights k)) (i : Fin k) :
    (walshBlockMap (balancedWeights k) (fun j => (balanced_weights_pos hk j).le) (balanced_weights_sum hk) a A v).val i =
      2 * (walshSlack a A i*v.val i - (∑ j, walshSlack a A j*v.val j)/(k:ℝ)) := by
  change 2*(walshSlack a A i*v.val i - Real.sqrt (1/(k:ℝ))*
      weightedNormal (balancedWeights k) (fun j => walshSlack a A j*v.val j)) = _
  rw [balanced_normal_eq, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
  ring

theorem cube_balanced_pair_block_charpoly (hk : 3 ≤ k) (a : ℝ) (i j : Fin k) (hij : i ≠ j) :
    (walshBlockMap (balancedWeights k) (fun l => (balanced_weights_pos (by omega) l).le)
      (balanced_weights_sum (by omega)) a {i,j}).charpoly =
        X*(X-C (-4/(k:ℝ)))*(X-C (-2))^(k-3) := by
  let A : Finset (Fin k) := {i,j}
  let p := balancedWeights k
  let E := weightedNormalSpace p
  let T := walshBlockMap p (fun l => (balanced_weights_pos (by omega) l).le) (balanced_weights_sum (by omega)) a A
  let l : E →ₗ[ℝ] ℝ × ℝ := (normalSpaceCoordinate p i - normalSpaceCoordinate p j).prod
    (normalSpaceCoordinate p i + normalSpaceCoordinate p j)
  have hkR : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (k:ℝ)-2 ≠ 0 := by linarith
  have hk0 : (k:ℝ) ≠ 0 := by linarith
  have hc : (Real.sqrt (1/(k:ℝ))) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hA : A.card = 2 := by simp [A,hij]
  let B : Finset (Fin k) := univ \ A
  have hB : (B.card:ℝ) = (k:ℝ)-2 := by
    have h := Finset.card_sdiff_of_subset (Finset.subset_univ A)
    change (B.card : ℝ) = _
    rw [h, Finset.card_univ, Fintype.card_fin, hA, Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
  have hsplit (f : Fin k → ℝ) : ∑ t, f t = (∑ t ∈ A, f t)+(∑ t ∈ B, f t) := by
    exact (Finset.sum_sdiff (Finset.subset_univ A)).symm.trans (add_comm _ _)
  let u₁ : Fin k → ℝ := fun t => (axis i t-axis j t)/2
  let u₂ : Fin k → ℝ := fun t => if t ∈ A then 1/2 else -1/((k:ℝ)-2)
  have hu₁ : ∑ t, u₁ t = 0 := by simp [u₁,axis,← Finset.sum_div,Finset.sum_sub_distrib]
  have huv_in : ∑ t ∈ A, u₂ t = 1 := by
    calc
      _ = ∑ _t ∈ A, (1/2:ℝ) := Finset.sum_congr rfl fun t ht => by simp [u₂,ht]
      _ = _ := by norm_num [hA]
  have huv_out : ∑ t ∈ B, u₂ t = -1 := by
    calc
      _ = ∑ _t ∈ B, (-1/((k:ℝ)-2)) := Finset.sum_congr rfl fun t ht => by simp [u₂,(mem_sdiff.mp ht).2]
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,hB]; field_simp
  have hu₂ : ∑ t, u₂ t = 0 := by rw [hsplit,huv_in,huv_out]; norm_num
  let e₁ : E := ⟨u₁, LinearMap.mem_ker.mpr (by change weightedNormal p u₁ = 0; rw [balanced_normal_eq,hu₁,mul_zero])⟩
  let e₂ : E := ⟨u₂, LinearMap.mem_ker.mpr (by change weightedNormal p u₂ = 0; rw [balanced_normal_eq,hu₂,mul_zero])⟩
  have hle₁ : l e₁ = (1,0) := by
    change (u₁ i-u₁ j,u₁ i+u₁ j) = _
    norm_num [u₁,axis,hij,Ne.symm hij]
  have hi : i ∈ A := by simp [A]
  have hj : j ∈ A := by simp [A]
  have hle₂ : l e₂ = (0,1) := by
    change (u₂ i-u₂ j,u₂ i+u₂ j) = _
    norm_num [u₂,hi,hj]
  let d : Fin k → ℝ := fun t => if t ∈ A then 0 else -1
  have hf (w : E) (t : Fin k) : (T w).val t = 2*(d t*w.val t - (∑ t, d t*w.val t)/(k:ℝ)) := by
    have h := balanced_block_apply (by omega) a A w t
    rw [two_character_slack a A hA] at h
    exact h
  have he₁ : T e₁ = (0:ℝ) • e₁ := by
    apply Subtype.ext
    funext t
    have hz (t : Fin k) : d t*u₁ t = 0 := by
      by_cases ht : t ∈ A
      · simp [d,ht]
      · have hti : t ≠ i := fun he => ht (he.symm ▸ hi)
        have htj : t ≠ j := fun he => ht (he.symm ▸ hj)
        simp [u₁,axis,hti,htj]
    simp [hf, e₁, hz]
  have h₂sum : ∑ t, d t*u₂ t = 1 := by
    rw [hsplit]
    rw [Finset.sum_eq_zero (fun t ht => by simp [d,ht])]
    rw [show (∑ t ∈ B, d t*u₂ t) = -(∑ t ∈ B, u₂ t) by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t ht => by simp [d,(mem_sdiff.mp ht).2], huv_out]
    norm_num
  have he₂ : T e₂ = (-4/(k:ℝ)) • e₂ := by
    apply Subtype.ext
    funext t
    rw [hf]
    change 2*(d t*u₂ t-(∑ t, d t*u₂ t)/(k:ℝ)) = (-4/(k:ℝ))*u₂ t
    rw [h₂sum]
    by_cases ht : t ∈ A <;> simp [d, u₂, ht] <;> field_simp <;> ring
  have he₀ (w : LinearMap.ker l) : T w.val = (-2:ℝ) • w.val := by
    have hws := LinearMap.mem_ker.mp w.val.property
    change weightedNormal p w.val.val = 0 at hws
    rw [balanced_normal_eq] at hws
    have hs := (mul_eq_zero.mp hws).resolve_left hc
    have hw := LinearMap.mem_ker.mp w.property
    change (w.val.val i-w.val.val j,w.val.val i+w.val.val j) = (0,0) at hw
    have hi' : w.val.val i = 0 := by linarith [congrArg Prod.fst hw,congrArg Prod.snd hw]
    have hj' : w.val.val j = 0 := by linarith [congrArg Prod.fst hw,congrArg Prod.snd hw]
    have hd (t : Fin k) : d t*w.val.val t = -w.val.val t := by
      by_cases ht : t ∈ A
      · have hval : w.val.val t = 0 := by
          have he : t = i ∨ t = j := by simpa [A] using ht
          rcases he with rfl|rfl <;> assumption
        simp [hval]
      · simp [d,ht]
    apply Subtype.ext
    funext t
    simp [hf,hd,Finset.sum_neg_distrib,hs]
  have h := charpoly_two_directions E T l e₁ e₂ hle₁ hle₂ 0 (-4/(k:ℝ)) (-2) he₁ he₂ he₀
  rw [weighted_normal_space_finrank p (fun j => (balanced_weights_pos (by omega) j).le)
    (balanced_weights_sum (by omega)), Nat.sub_sub] at h
  simpa only [C_0,sub_zero] using h

private theorem walsh_size_count (k r : ℕ) :
    ((univ : Finset (Finset (Fin k))).filter (fun A => A.card = r)).card = k.choose r := by
  rw [Finset.univ_filter_card_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem walsh_high_count (k : ℕ) :
    ((univ : Finset (Finset (Fin k))).filter (fun A => 3 ≤ A.card)).card + (1+k+k.choose 2) = 2^k := by
  let S := (univ : Finset (Finset (Fin k)))
  let d₀ := S.filter (fun A => A.card = 0)
  let d₁ := S.filter (fun A => A.card = 1)
  let d₂ := S.filter (fun A => A.card = 2)
  let d₃ := S.filter (fun A => 3 ≤ A.card)
  have h (A : Finset (Fin k)) :
      (if A.card = 0 then (1:ℕ) else 0)+(if A.card = 1 then 1 else 0)+
      (if A.card = 2 then 1 else 0)+(if 3 ≤ A.card then 1 else 0) = 1 := by
    have hc : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ 3 ≤ A.card := by omega
    rcases hc with h₀|h₁|h₂|h₃
    · simp [h₀]
    · simp [h₁]
    · simp [h₂]
    · have h₀ : A.card ≠ 0 := by omega
      have h₁ : A.card ≠ 1 := by omega
      have h₂ : A.card ≠ 2 := by omega
      simp [h₀,h₁,h₂,h₃]
  have hpart : (∑ A ∈ S, ((if A.card = 0 then (1:ℕ) else 0)+(if A.card = 1 then 1 else 0)+
      (if A.card = 2 then 1 else 0)+(if 3 ≤ A.card then 1 else 0))) = S.card := by
    calc
      _ = ∑ _A ∈ S, (1 : ℕ) := Finset.sum_congr rfl (fun A _ => h A)
      _ = S.card := by simp
  simp only [sum_add_distrib, ← Finset.sum_filter, sum_const, smul_eq_mul,mul_one] at hpart
  change d₀.card + d₁.card + d₂.card + d₃.card = S.card at hpart
  have hd₀ : d₀.card = 1 := (walsh_size_count k 0).trans (Nat.choose_zero_right k)
  have hd₁ : d₁.card = k := (walsh_size_count k 1).trans (Nat.choose_one_right k)
  have hd₂ : d₂.card = k.choose 2 := walsh_size_count k 2
  have hd : S.card = 2^k := by simp [S,Fintype.card_finset]
  rw [hd₀, hd₁, hd₂, hd] at hpart
  change d₃.card + (1+k+k.choose 2) = 2^k
  exact (add_comm _ _).trans hpart

private theorem walsh_balanced_complement_count (hk : 3 ≤ k) :
    let h := ((univ : Finset (Finset (Fin k))).filter (fun A => 3 ≤ A.card)).card
    (k-2)*k+(k-3)*k.choose 2+(k-1)*h = 2^k*(k-1)-(k*k+k-1) := by
  intro h
  have hcount := walsh_high_count k
  change h+(1+k+k.choose 2) = 2^k at hcount
  have hh : 2^k = 1+k+k.choose 2+h := hcount.symm.trans (add_comm _ _)
  have htwo : 2*k.choose 2 = k*(k-1) := by
    have he : k*(k-1)%2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.two_dvd_mul_sub_one k)
    have hp := Nat.mod_add_div (k*(k-1)) 2
    rw [he,zero_add,← Nat.choose_two_right] at hp
    exact hp
  have hcoord : k*(k-1)+k = k*k := by
    calc
      _ = k*((k-1)+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ = _ := by rw [show (k-1)+1 = k by omega]
  have hs₁ : k-1 = (k-2)+1 := by omega
  have hs₂ : k-1 = (k-3)+2 := by omega
  have he₁ : k*(k-1) = (k-2)*k+k := by
    calc
      _ = k*((k-2)+1) := congrArg (fun n => k*n) hs₁
      _ = _ := by rw [Nat.mul_add, Nat.mul_one,mul_comm k (k-2)]
  have he₂ : k.choose 2*(k-1) = (k-3)*k.choose 2+2*k.choose 2 := by
    calc
      _ = k.choose 2*((k-3)+2) := congrArg (fun n => k.choose 2*n) hs₂
      _ = _ := by rw [Nat.mul_add,mul_comm (k.choose 2) (k-3),mul_comm (k.choose 2) 2]
  rw [hh, Nat.add_mul, Nat.add_mul, Nat.add_mul, one_mul, he₁, he₂, htwo, mul_comm h (k-1)]
  omega

set_option maxHeartbeats 2500000 in
/-- All four balanced-cube eigenvalues, with exact summed multiplicities for coincident roots. -/
theorem cube_balanced_hessian_charpoly (hk : 3 ≤ k) (a : ℝ) :
    (weightedCubeHessianOperator (balancedWeights k) (fun j => (balanced_weights_pos (by omega) j).le)
      (balanced_weights_sum (by omega)) a).charpoly =
      (X - C (2*(a*((k:ℝ)-1)/k-1)))^k * X^(k.choose 2+k-1) * (X-C (-4/(k:ℝ)))^(k.choose 2) *
        (X-C (-2))^(2^k*(k-1)-(k*k+k-1)) := by
  let p := balancedWeights k
  let d := X-C (-2:ℝ)
  let F := X-C (2*(a*((k:ℝ)-1)/k-1))
  let G := X-C (-4/(k:ℝ))
  let M := walshBlockMap p (fun j => (balanced_weights_pos (by omega) j).le) (balanced_weights_sum (by omega)) a
  have hp : ∀ j, 0 < p j := fun j => balanced_weights_pos (by omega) j
  have hsum : ∑ j, p j = 1 := balanced_weights_sum (by omega)
  have hK : (k:ℝ) ≠ 0 := by exact_mod_cast (show 0 < k by omega).ne'
  have hconst : (M ∅).charpoly = X^(k-1) := by
    simpa using walsh_constant_block_charpoly p (fun j => (hp j).le) hsum a ∅ 0 (empty_block_slack k a)
  have hone (A : Finset (Fin k)) (hA : A.card = 1) : (M A).charpoly = F*d^(k-2) := by
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hA
    have h := walsh_singleton_block_charpoly (by omega) p hp hsum a i
    have he : a*(1-p i) = a*((k:ℝ)-1)/k := by dsimp [p,balancedWeights]; field_simp
    rw [he] at h
    exact h
  have htwo (A : Finset (Fin k)) (hA : A.card = 2) : (M A).charpoly = X*G*d^(k-3) := by
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hA
    exact cube_balanced_pair_block_charpoly hk a i j hij
  have hhigh (A : Finset (Fin k)) (hA : 3 ≤ A.card) : (M A).charpoly = d^(k-1) := by
    have h := walsh_constant_block_charpoly p (fun j => (hp j).le) hsum a A (-1) (high_block_slack A hA a)
    norm_num at h
    simpa only [d, map_neg, map_ofNat, sub_neg_eq_add] using h
  have hpoint (A : Finset (Fin k)) : (M A).charpoly =
      (if A=∅ then X^(k-1) else 1)*(if A.card=1 then F*d^(k-2) else 1)*
      (if A.card=2 then X*G*d^(k-3) else 1)*(if 3 ≤ A.card then d^(k-1) else 1) := by
    by_cases h₀ : A = ∅
    · subst A; simp [hconst]
    by_cases h₁ : A.card = 1
    · rw [hone A h₁]
      simp [h₀,h₁]
    by_cases h₂ : A.card = 2
    · rw [htwo A h₂]
      simp [h₀,h₂]
    have h₃ : 3 ≤ A.card := by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h₀); omega
    simp [h₀,h₁,h₂,h₃,hhigh A h₃]
  rw [weighted_cube_charpoly_product]
  change (∏ A : Finset (Fin k), (M A).charpoly) = F^k * X^(k.choose 2+k-1)*G^(k.choose 2)*d^_
  have he₀ : (∏ A : Finset (Fin k), if A = ∅ then (X:ℝ[X])^(k-1) else 1) = X^(k-1) := by simp
  have hprod (P : Finset (Fin k) → Prop) [DecidablePred P] (y : ℝ[X]) :
      (∏ A : Finset (Fin k), if P A then y else 1) = y^((univ.filter P).card) := by
    rw [← Finset.prod_filter, Finset.prod_const]
  simp only [hpoint,Finset.prod_mul_distrib,he₀,hprod,walsh_size_count,Nat.choose_one_right,mul_pow,← pow_mul]
  have he : k.choose 2+k-1 = k-1+k.choose 2 := by omega
  rw [← walsh_balanced_complement_count hk, he, pow_add, pow_add, pow_add]
  have rearrange (x₁ x₂ f g d₁ d₂ d₃ : ℝ[X]) :
      x₁ * (f * d₁) * (x₂ * g * d₂) * d₃ = f * (x₁ * x₂) * g * (d₁ * d₂ * d₃) := by
    ac_rfl
  exact rearrange _ _ _ _ _ _ _

theorem weighted_cube_tangent_singleton (p : Fin k → ℝ) (v : CubeField k)
    (ht : cubeTangentAt (weighted p) v) (i : Fin k) :
    Real.sqrt (p i) * coeff v ∅ i + (∑ j ∈ (univ : Finset (Fin k)).erase i,
      Real.sqrt (p j)*coeff v {i,j} j) = 0 := by
  have h := (signed_walsh_tangent_iff p v).mp ht {i}
  change (∑ j, Real.sqrt (p j)*coeff v (symmDiff {i} {j}) j) = 0 at h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), symmDiff_self] at h
  have hs : (∑ j ∈ (univ : Finset (Fin k)).erase i, Real.sqrt (p j)*coeff v (symmDiff {i} {j}) j) =
      ∑ j ∈ (univ : Finset (Fin k)).erase i, Real.sqrt (p j)*coeff v {i,j} j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hne := (mem_erase.mp hj).1
    rw [symmDiff_singleton_eq, ite_eq_right (by simpa using hne)]
    rw [show insert j ({i} : Finset (Fin k)) = {i,j} by ext q; simp [or_comm]]
  rw [hs, add_comm] at h
  exact h

theorem weighted_cube_tangent_dispersion (hk : 2 ≤ k) (p : Fin k → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) (v : CubeField k) (ht : cubeTangentAt (weighted p) v) :
    (∑ i, (p i/(1-p i))*(coeff v ∅ i)^2) ≤ higher v := by
  have hpos (i : Fin k) : 0 < 1-p i := sub_pos.mpr (weights_lt_one hk p hp hsum i)
  have hrow (i : Fin k) : p i/(1-p i)*(coeff v ∅ i)^2 ≤
      ∑ j ∈ (univ : Finset (Fin k)).erase i, (coeff v {i,j} j)^2 := by
    have h := weighted_cube_tangent_singleton p v ht i
    have hs := Finset.sum_erase_add (univ : Finset (Fin k)) p (Finset.mem_univ i)
    rw [hsum] at hs
    have hsum' : ∑ j ∈ (univ : Finset (Fin k)).erase i, p j = 1-p i := by linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ.erase i) (fun j => Real.sqrt (p j)) (fun j => coeff v {i,j} j)
    have hf : (∑ j ∈ (univ : Finset (Fin k)).erase i, Real.sqrt (p j)*coeff v {i,j} j) =
        -(Real.sqrt (p i) * coeff v ∅ i) := by linarith
    rw [hf, neg_sq, mul_pow, Real.sq_sqrt (hp i).le] at hcs
    simp only [Real.sq_sqrt (hp _).le, hsum'] at hcs
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (hpos i)).mpr (by simpa only [mul_comm (1-p i)] using hcs)
  exact (Finset.sum_le_sum (fun i _ => hrow i)).trans (cube_degree_two_slot_bound v)

theorem weighted_cube_transverse_quadratic (hk : 2 ≤ k) (p : Fin k → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) (a : ℝ) (hcrit : ∀ i, a*(1-p i) < 1)
    (v : CubeField k) (ht : cubeTangentAt (weighted p) v) :
    let q := (∑ s, ipVec (v s) (cubeFullHessianAt (weighted p) a v s))/(2*(2:ℝ)^k)
    q ≤ 0 ∧ (q = 0 ↔ coeff v ∅ = 0 ∧ higher v = 0) := by
  intro q
  have hrow (i : Fin k) : a-1 < p i/(1-p i) := by
    apply (lt_div_iff₀ (sub_pos.mpr (weights_lt_one hk p hp hsum i))).mpr
    nlinarith [hcrit i]
  have h := weighted_cube_tangent_dispersion hk p hp hsum v ht
  have hq : q = (a-1)*energy (coeff v ∅)-higher v := cube_hessian_energy _ a v ht
  have hsumle : (a-1)*energy (coeff v ∅) ≤ (∑ i, (p i/(1-p i))*(coeff v ∅ i)^2) := by
    simp only [energy, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i).le (sq_nonneg _)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro hz
    have hmean : coeff v ∅ = 0 := by
      by_contra hne
      obtain ⟨i,hi⟩ : ∃ i, coeff v ∅ i ≠ 0 := by
        by_contra! hh
        exact hne (funext hh)
      have ht : (a-1)*energy (coeff v ∅) < (∑ i, (p i/(1-p i))*(coeff v ∅ i)^2) := by
        simp only [energy, Finset.mul_sum]
        exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (hrow j).le (sq_nonneg _))
          ⟨i,mem_univ _,mul_lt_mul_of_pos_right (hrow i) (sq_pos_of_ne_zero hi)⟩
      linarith
    refine ⟨hmean,?_⟩
    simp [hz,hmean,energy] at hq
    exact hq
  · rintro ⟨hmean,hhi⟩
    simp [hq,hmean,hhi,energy]

#print axioms cube_two_weighted_charpoly
#print axioms cube_three_weighted_charpoly
#print axioms cube_balanced_hessian_charpoly
#print axioms weighted_cube_transverse_quadratic

end Paper11
