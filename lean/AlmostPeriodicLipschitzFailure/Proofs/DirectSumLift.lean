module
-- Copyright (C) the author 2026--now. See LICENSE.

public import AlmostPeriodicLipschitzFailure.Defs.Basic
public import AlmostPeriodicLipschitzFailure.Proofs.IBPAndPoincare

@[expose] public section

open scoped ContDiff RealInnerProductSpace
open Filter MeasureTheory Set Topology

namespace AlmostPeriodicLipschitzFailure

/-!
# General `d ≥ 2` Direct-Sum Blow-Up Lifting (Section 5, Step 2)
-/

/-! ### Coordinate projections, embeddings, and finite-sum helpers -/

private lemma sum_ite_lt_two {M : Type*} [AddCommMonoid M] {d : ℕ} (hd : 2 ≤ d) (f : Fin d → M) :
    (∑ i : Fin d, if i.val < 2 then f i else 0) =
      f ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ +
      f ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩ := by
  let i₀ : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩
  let i₁ : Fin d := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have hval := congrArg Fin.val h
    simp [i₀, i₁] at hval
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun i : Fin d => i.val < 2) = {i₀, i₁} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hi
      have h01 : i.val = 0 ∨ i.val = 1 := by omega
      rcases h01 with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    · rintro (rfl | rfl) <;> simp [i₀, i₁]
  rw [hfilt, Finset.sum_pair hne]

private lemma sum_dite_lt_two {M : Type*} [AddCommMonoid M] {d : ℕ} (hd : 2 ≤ d) (g : Fin 2 → M) :
    (∑ i : Fin d, if hi : i.val < 2 then g ⟨i.val, hi⟩ else 0) = ∑ j : Fin 2, g j := by
  have hcongr :
      (∑ i : Fin d, if hi : i.val < 2 then g ⟨i.val, hi⟩ else 0) =
      (∑ i : Fin d, if i.val < 2 then (if hi : i.val < 2 then g ⟨i.val, hi⟩ else 0) else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < 2 <;> simp [hi]
  rw [hcongr, sum_ite_lt_two hd, Fin.sum_univ_two]
  simp

private lemma euc_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Euc d) (k : Fin d) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma projTwo_apply {d : ℕ} (hd : 2 ≤ d) (y : Euc d) (i : Fin 2) :
    projTwo hd y i = y ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩ := by
  fin_cases i <;> simp [projTwo]

private noncomputable def projTwoLM {d : ℕ} (hd : 2 ≤ d) : Euc d →ₗ[ℝ] Euc 2 where
  toFun := projTwo hd
  map_add' x y := by
    ext i
    simp [projTwo_apply]
  map_smul' c x := by
    ext i
    simp [projTwo_apply]

private noncomputable def projTwoCLM {d : ℕ} (hd : 2 ≤ d) : Euc d →L[ℝ] Euc 2 :=
  (projTwoLM hd).toContinuousLinearMap

private lemma projTwoCLM_apply {d : ℕ} (hd : 2 ≤ d) (y : Euc d) :
    projTwoCLM hd y = projTwo hd y := rfl

private lemma projTwo_add {d : ℕ} (hd : 2 ≤ d) (x y : Euc d) :
    projTwo hd (x + y) = projTwo hd x + projTwo hd y :=
  (projTwoLM hd).map_add x y

private lemma projTwo_smul {d : ℕ} (hd : 2 ≤ d) (c : ℝ) (x : Euc d) :
    projTwo hd (c • x) = c • projTwo hd x :=
  (projTwoLM hd).map_smul c x

private noncomputable def embedTwo {d : ℕ} (hd : 2 ≤ d) (x : Euc 2) : Euc d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i : Fin d =>
    if hi : i.val < 2 then x ⟨i.val, hi⟩ else 0

private lemma embedTwo_apply {d : ℕ} (hd : 2 ≤ d) (x : Euc 2) (i : Fin d) :
    embedTwo hd x i = if hi : i.val < 2 then x ⟨i.val, hi⟩ else 0 := rfl

private lemma projTwo_embedTwo {d : ℕ} (hd : 2 ≤ d) (x : Euc 2) :
    projTwo hd (embedTwo hd x) = x := by
  ext i
  rw [projTwo_apply, embedTwo_apply]
  simp [i.isLt]

private lemma euc_single_apply {d : ℕ} (i j : Fin d) (a : ℝ) :
    EuclideanSpace.single i a j = if j = i then a else 0 := by
  simp [EuclideanSpace.single, Pi.single_apply]

private lemma projTwo_single {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    projTwo hd (EuclideanSpace.single i (1 : ℝ)) =
      if hi : i.val < 2 then EuclideanSpace.single ⟨i.val, hi⟩ (1 : ℝ) else 0 := by
  by_cases hi : i.val < 2
  · rw [dif_pos hi]
    ext j
    rw [projTwo_apply, euc_single_apply, euc_single_apply]
    have hiff : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hd⟩ : Fin d) = i ↔ j = ⟨i.val, hi⟩ := by
      simp [Fin.ext_iff]
    simp only [hiff]
  · rw [dif_neg hi]
    ext j
    rw [projTwo_apply, euc_single_apply]
    have hne : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hd⟩ : Fin d) ≠ i := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only at hval
      exact hi (hval ▸ j.isLt)
    simp [hne]

private lemma norm_sq_eq_projTwo_add_rest {d : ℕ} (hd : 2 ≤ d) (y : Euc d) :
    ‖y‖ ^ 2 = ‖projTwo hd y‖ ^ 2 + ∑ i : Fin d, if i.val < 2 then 0 else (y i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h1 : (∑ i : Fin d, ‖y i‖ ^ 2) =
      (∑ i : Fin d, if i.val < 2 then (y i) ^ 2 else 0) +
      (∑ i : Fin d, if i.val < 2 then 0 else (y i) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    split_ifs <;> ring
  rw [h1, sum_ite_lt_two hd, Fin.sum_univ_two]
  simp [projTwo_apply, Real.norm_eq_abs, sq_abs]

private lemma norm_projTwo_le {d : ℕ} (hd : 2 ≤ d) (y : Euc d) :
    ‖projTwo hd y‖ ≤ ‖y‖ := by
  have hsq : ‖projTwo hd y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [norm_sq_eq_projTwo_add_rest hd y]
    have hnonneg : 0 ≤ ∑ i : Fin d, if i.val < 2 then 0 else (y i) ^ 2 :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    linarith
  nlinarith [norm_nonneg (projTwo hd y), norm_nonneg y]

private lemma opNorm_projTwoCLM_le {d : ℕ} (hd : 2 ≤ d) :
    ‖projTwoCLM hd‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  simpa [projTwoCLM_apply] using norm_projTwo_le hd y

private lemma norm_embedTwo {d : ℕ} (hd : 2 ≤ d) (x : Euc 2) :
    ‖embedTwo hd x‖ = ‖x‖ := by
  have hsq : ‖embedTwo hd x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_projTwo_add_rest hd (embedTwo hd x), projTwo_embedTwo]
    have hzero : (∑ i : Fin d, if i.val < 2 then 0 else (embedTwo hd x i) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i.val < 2
      · simp [hi]
      · simp [embedTwo_apply, hi]
    linarith
  nlinarith [norm_nonneg (embedTwo hd x), norm_nonneg x]

private lemma toEuclideanLin_apply_coord {d : ℕ} (M : Mat d) (ξ : Euc d) (i : Fin d) :
    Matrix.toEuclideanLin M ξ i = ∑ j : Fin d, M i j * ξ j := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have h := congrFun (LinearMap.toMatrix_mulVec_repr b b ((LinearMap.toMatrix b b).symm M) ξ) i
  rw [(LinearMap.toMatrix b b).apply_symm_apply] at h
  change (∑ j : Fin d, M i j * b.repr ξ j) = b.repr (Matrix.toEuclideanLin M ξ) i at h
  simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] at h
  exact h.symm

private lemma directSumId_apply_lt {d : ℕ} (hd : 2 ≤ d) (A₂ : Euc 2 → Mat 2) (y : Euc d)
    {i j : Fin d} (hi : i.val < 2) (hj : j.val < 2) :
    directSumId hd A₂ y i j = A₂ (projTwo hd y) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
  simp only [directSumId, Matrix.of_apply, dif_pos hi, dif_pos hj]

private lemma directSumId_apply_lt_ge {d : ℕ} (hd : 2 ≤ d) (A₂ : Euc 2 → Mat 2) (y : Euc d)
    {i j : Fin d} (hi : i.val < 2) (hj : ¬ j.val < 2) :
    directSumId hd A₂ y i j = 0 := by
  simp only [directSumId, Matrix.of_apply, dif_pos hi, dif_neg hj]

private lemma directSumId_apply_ge {d : ℕ} (hd : 2 ≤ d) (A₂ : Euc 2 → Mat 2) (y : Euc d)
    {i j : Fin d} (hi : ¬ i.val < 2) :
    directSumId hd A₂ y i j = if i = j then 1 else 0 := by
  simp only [directSumId, Matrix.of_apply, dif_neg hi]

/-! ### Part 1 & 2: Smoothness, symmetry, and uniform ellipticity of `directSumId` -/

private lemma directSumId_isSmoothMat {d : ℕ} (hd : 2 ≤ d) {A₂ : Euc 2 → Mat 2}
    (hA₂ : IsSmoothMat A₂) : IsSmoothMat (directSumId hd A₂) := by
  intro i j
  by_cases hi : i.val < 2
  · by_cases hj : j.val < 2
    · have hfun : (fun y : Euc d => directSumId hd A₂ y i j) =
          (fun w : Euc 2 => A₂ w ⟨i.val, hi⟩ ⟨j.val, hj⟩) ∘ projTwoCLM hd := by
        funext y
        rw [directSumId_apply_lt hd A₂ y hi hj]
        rfl
      rw [hfun]
      exact (hA₂ ⟨i.val, hi⟩ ⟨j.val, hj⟩).comp (projTwoCLM hd).contDiff
    · have hfun : (fun y : Euc d => directSumId hd A₂ y i j) = fun _ => 0 := by
        funext y
        exact directSumId_apply_lt_ge hd A₂ y hi hj
      rw [hfun]
      exact contDiff_const
  · have hfun : (fun y : Euc d => directSumId hd A₂ y i j) = fun _ => if i = j then 1 else 0 := by
      funext y
      exact directSumId_apply_ge hd A₂ y hi
    rw [hfun]
    exact contDiff_const

private lemma directSumId_isSymm {d : ℕ} (hd : 2 ≤ d) {A₂ : Euc 2 → Mat 2}
    (hSymm : ∀ w : Euc 2, (A₂ w).IsSymm) :
    ∀ y : Euc d, (directSumId hd A₂ y).IsSymm := by
  intro y
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
  · rw [directSumId_apply_lt hd A₂ y hj hi, directSumId_apply_lt hd A₂ y hi hj]
    exact (hSymm (projTwo hd y)).apply ⟨i.val, hi⟩ ⟨j.val, hj⟩
  · rw [directSumId_apply_ge hd A₂ y hj, directSumId_apply_lt_ge hd A₂ y hi hj]
    have hne : j ≠ i := fun h => hj (h ▸ hi)
    simp [hne]
  · rw [directSumId_apply_lt_ge hd A₂ y hj hi, directSumId_apply_ge hd A₂ y hi]
    have hne : i ≠ j := fun h => hi (h ▸ hj)
    simp [hne]
  · rw [directSumId_apply_ge hd A₂ y hj, directSumId_apply_ge hd A₂ y hi]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h
      simp [h, h']

private lemma quadForm_directSumId {d : ℕ} (hd : 2 ≤ d) (A₂ : Euc 2 → Mat 2)
    (y ξ : Euc d) :
    quadForm (directSumId hd A₂ y) ξ =
      quadForm (A₂ (projTwo hd y)) (projTwo hd ξ) +
      ∑ i : Fin d, if i.val < 2 then 0 else (ξ i) ^ 2 := by
  unfold quadForm
  have hsplit :
      (∑ i : Fin d, ∑ j : Fin d, directSumId hd A₂ y i j * ξ i * ξ j) =
      (∑ i : Fin d, if hi : i.val < 2 then
        ∑ j : Fin d, directSumId hd A₂ y i j * ξ i * ξ j else 0) +
      (∑ i : Fin d, if i.val < 2 then 0 else
        ∑ j : Fin d, directSumId hd A₂ y i j * ξ i * ξ j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < 2 <;> simp [hi]
  rw [hsplit]
  congr 1
  · let outerF : Fin 2 → ℝ := fun i' =>
      ∑ j' : Fin 2, A₂ (projTwo hd y) i' j' * projTwo hd ξ i' * projTwo hd ξ j'
    have h1 :
        (∑ i : Fin d, if hi : i.val < 2 then
          ∑ j : Fin d, directSumId hd A₂ y i j * ξ i * ξ j else 0) =
        ∑ i : Fin d, if hi : i.val < 2 then outerF ⟨i.val, hi⟩ else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val < 2
      · simp only [dif_pos hi]
        let innerF : Fin 2 → ℝ := fun j' =>
          A₂ (projTwo hd y) ⟨i.val, hi⟩ j' * projTwo hd ξ ⟨i.val, hi⟩ * projTwo hd ξ j'
        have hinner :
            (∑ j : Fin d, directSumId hd A₂ y i j * ξ i * ξ j) =
            ∑ j : Fin d, if hj : j.val < 2 then innerF ⟨j.val, hj⟩ else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.val < 2
          · rw [directSumId_apply_lt hd A₂ y hi hj, dif_pos hj]
            simp only [innerF, projTwo_apply]
          · rw [directSumId_apply_lt_ge hd A₂ y hi hj, zero_mul, zero_mul, dif_neg hj]
        rw [hinner, sum_dite_lt_two hd innerF]
      · simp only [dif_neg hi]
    rw [h1, sum_dite_lt_two hd outerF]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < 2
    · simp only [if_pos hi]
    · simp only [if_neg hi]
      rw [Finset.sum_eq_single i]
      · rw [directSumId_apply_ge hd A₂ y hi]
        simp [sq]
      · intro j _ hji
        rw [directSumId_apply_ge hd A₂ y hi]
        simp [hji.symm]
      · intro hi_mem
        exact absurd (Finset.mem_univ i) hi_mem

private lemma directSumId_isSymmElliptic {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ0 : 0 < δ)
    {A₂ : Euc 2 → Mat 2} (hA₂_ell : IsSymmElliptic A₂ (1 - δ) (1 + δ)) :
    IsSymmElliptic (directSumId hd A₂) (1 - δ) (1 + δ) := by
  refine ⟨directSumId_isSymm hd hA₂_ell.1, fun y ξ => ?_⟩
  rw [quadForm_directSumId hd A₂ y ξ, norm_sq_eq_projTwo_add_rest hd ξ]
  have h2 := hA₂_ell.2 (projTwo hd y) (projTwo hd ξ)
  have hS : 0 ≤ ∑ i : Fin d, if i.val < 2 then 0 else (ξ i) ^ 2 :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  constructor <;> nlinarith

/-! ### Part 3: Preservation of `C^∞` limit-periodicity -/

private lemma norm_iteratedFDeriv_zero_fun {d : ℕ} (m : ℕ) (y : Euc d) :
    ‖iteratedFDeriv ℝ m (fun _ : Euc d => (0 : ℝ)) y‖ = 0 := by
  cases m with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    simp
  | succ k =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0 : ℝ)]
    simp

private lemma norm_iteratedFDeriv_comp_projTwo {d : ℕ} (hd : 2 ≤ d)
    {g : Euc 2 → ℝ} (hg : ContDiff ℝ ∞ g) (m : ℕ) (y : Euc d) :
    ‖iteratedFDeriv ℝ m (g ∘ projTwoCLM hd) y‖ ≤ ‖iteratedFDeriv ℝ m g (projTwo hd y)‖ := by
  have hm : (m : WithTop ℕ∞) ≤ ∞ := by simp
  rw [(projTwoCLM hd).iteratedFDeriv_comp_right hg y hm]
  have hpow : ‖projTwoCLM hd‖ ^ m ≤ 1 := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact mul_le_one₀ (ih (by simp)) (norm_nonneg _) (opNorm_projTwoCLM_le hd)
  calc ‖(iteratedFDeriv ℝ m g (projTwoCLM hd y)).compContinuousLinearMap (fun _ => projTwoCLM hd)‖
      ≤ ‖iteratedFDeriv ℝ m g (projTwo hd y)‖ * ∏ _i : Fin m, ‖projTwoCLM hd‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ m g (projTwo hd y)‖ * ‖projTwoCLM hd‖ ^ m := by
        simp [Finset.prod_const]
    _ ≤ ‖iteratedFDeriv ℝ m g (projTwo hd y)‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ m g (projTwo hd y)‖ := mul_one _

private lemma directSumId_isCmLimitPeriodic {d : ℕ} (hd : 2 ≤ d) {A₂ : Euc 2 → Mat 2}
    (hLP : IsCmLimitPeriodic A₂) :
    IsCmLimitPeriodic (directSumId hd A₂) := by
  rcases hLP with ⟨hA₂_smooth, A₂_J, B₂_J, hJ_props, hJ_approx⟩
  refine ⟨directSumId_isSmoothMat hd hA₂_smooth,
    fun J => directSumId hd (A₂_J J),
    fun J i => if hi : i.val < 2 then embedTwo hd (B₂_J J ⟨i.val, hi⟩)
      else EuclideanSpace.single i (1 : ℝ), ?_, ?_⟩
  · intro J
    rcases hJ_props J with ⟨hJsmooth, hJsymm, hB₂_lin, hJper⟩
    refine ⟨directSumId_isSmoothMat hd hJsmooth, directSumId_isSymm hd hJsymm, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have hrest : ∀ k : Fin d, ¬ k.val < 2 → g k = 0 := by
        intro k hk
        have hcoord : (∑ i : Fin d, g i •
            (if hi : i.val < 2 then embedTwo hd (B₂_J J ⟨i.val, hi⟩)
              else EuclideanSpace.single i (1 : ℝ))) k = 0 := by
          rw [hg]; rfl
        rw [euc_sum_apply] at hcoord
        have hsingle : (∑ i : Fin d, (g i •
            (if hi : i.val < 2 then embedTwo hd (B₂_J J ⟨i.val, hi⟩)
              else EuclideanSpace.single i (1 : ℝ))) k) = g k := by
          rw [Finset.sum_eq_single k]
          · rw [PiLp.smul_apply, dif_neg hk, euc_single_apply]
            simp
          · intro i _ hik
            rw [PiLp.smul_apply]
            by_cases hi : i.val < 2
            · rw [dif_pos hi, embedTwo_apply, dif_neg hk, smul_zero]
            · rw [dif_neg hi, euc_single_apply, if_neg hik.symm, smul_zero]
          · intro hk_mem
            exact absurd (Finset.mem_univ k) hk_mem
        linarith
      let f : Fin 2 → Euc 2 := fun j => g ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd⟩ • B₂_J J j
      have hproj : ∑ j : Fin 2, f j = 0 := by
        have h0 := congrArg (projTwoLM hd) hg
        rw [map_zero, map_sum] at h0
        have hsimp : (∑ i : Fin d, projTwoLM hd (g i •
            (if hi : i.val < 2 then embedTwo hd (B₂_J J ⟨i.val, hi⟩)
              else EuclideanSpace.single i (1 : ℝ)))) =
            ∑ i : Fin d, if hi : i.val < 2 then f ⟨i.val, hi⟩ else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul]
          change g i • projTwo hd _ = _
          by_cases hi : i.val < 2
          · rw [dif_pos hi, dif_pos hi, projTwo_embedTwo]
          · rw [dif_neg hi, dif_neg hi, projTwo_single, dif_neg hi, smul_zero]
        rw [hsimp, sum_dite_lt_two hd f] at h0
        exact h0
      have h2 := Fintype.linearIndependent_iff.mp hB₂_lin
        (fun j : Fin 2 => g ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd⟩) hproj
      intro i
      by_cases hi : i.val < 2
      · exact h2 ⟨i.val, hi⟩
      · exact hrest i hi
    · intro y k
      let fk : Fin 2 → Euc 2 := fun j =>
        (k ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd⟩ : ℝ) • B₂_J J j
      have hproj : projTwo hd (y + ∑ i : Fin d, (k i : ℝ) •
          (if hi : i.val < 2 then embedTwo hd (B₂_J J ⟨i.val, hi⟩)
            else EuclideanSpace.single i (1 : ℝ))) =
          projTwo hd y + ∑ j : Fin 2, fk j := by
        rw [projTwo_add]
        congr 1
        change projTwoLM hd _ = _
        rw [map_sum]
        have hterm : (∑ i : Fin d, projTwoLM hd ((k i : ℝ) •
            (if hi : i.val < 2 then embedTwo hd (B₂_J J ⟨i.val, hi⟩)
              else EuclideanSpace.single i (1 : ℝ)))) =
            ∑ i : Fin d, if hi : i.val < 2 then fk ⟨i.val, hi⟩ else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul]
          change (k i : ℝ) • projTwo hd _ = _
          by_cases hi : i.val < 2
          · rw [dif_pos hi, dif_pos hi, projTwo_embedTwo]
          · rw [dif_neg hi, dif_neg hi, projTwo_single, dif_neg hi, smul_zero]
        rw [hterm, sum_dite_lt_two hd fk]
      ext i j
      dsimp only
      by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
      · rw [directSumId_apply_lt hd _ _ hi hj, directSumId_apply_lt hd _ _ hi hj, hproj]
        exact congrArg (fun M => M ⟨i.val, hi⟩ ⟨j.val, hj⟩)
          (hJper (projTwo hd y) (fun j' => k ⟨j'.val, Nat.lt_of_lt_of_le j'.isLt hd⟩))
      · rw [directSumId_apply_lt_ge hd _ _ hi hj, directSumId_apply_lt_ge hd _ _ hi hj]
      · rw [directSumId_apply_ge hd _ _ hi, directSumId_apply_ge hd _ _ hi]
      · rw [directSumId_apply_ge hd _ _ hi, directSumId_apply_ge hd _ _ hi]
  · intro m ε hε
    obtain ⟨J₀, hJ₀⟩ := hJ_approx m ε hε
    refine ⟨J₀, fun J hJ y i j => ?_⟩
    by_cases hi : i.val < 2
    · by_cases hj : j.val < 2
      · let g : Euc 2 → ℝ := fun w =>
          A₂ w ⟨i.val, hi⟩ ⟨j.val, hj⟩ - A₂_J J w ⟨i.val, hi⟩ ⟨j.val, hj⟩
        have hg_smooth : ContDiff ℝ ∞ g :=
          (hA₂_smooth ⟨i.val, hi⟩ ⟨j.val, hj⟩).sub ((hJ_props J).1 ⟨i.val, hi⟩ ⟨j.val, hj⟩)
        have hfun : (fun z : Euc d => directSumId hd A₂ z i j - directSumId hd (A₂_J J) z i j) =
            g ∘ projTwoCLM hd := by
          funext z
          rw [directSumId_apply_lt hd _ _ hi hj, directSumId_apply_lt hd _ _ hi hj]
          rfl
        rw [hfun]
        exact (norm_iteratedFDeriv_comp_projTwo hd hg_smooth m y).trans
          (hJ₀ J hJ (projTwo hd y) ⟨i.val, hi⟩ ⟨j.val, hj⟩)
      · have hfun : (fun z : Euc d => directSumId hd A₂ z i j - directSumId hd (A₂_J J) z i j) =
            fun _ => 0 := by
          funext z
          rw [directSumId_apply_lt_ge hd _ _ hi hj, directSumId_apply_lt_ge hd _ _ hi hj, sub_self]
        rw [hfun, norm_iteratedFDeriv_zero_fun]
        exact le_of_lt hε
    · have hfun : (fun z : Euc d => directSumId hd A₂ z i j - directSumId hd (A₂_J J) z i j) =
          fun _ => 0 := by
        funext z
        rw [directSumId_apply_ge hd _ _ hi, directSumId_apply_ge hd _ _ hi, sub_self]
      rw [hfun, norm_iteratedFDeriv_zero_fun]
      exact le_of_lt hε

/-! ### Part 4: Bohr almost-periodicity modulus bound -/

private lemma norm_sq_add_add_norm_sq_sub {d : ℕ} (ξ η : Euc d) :
    ‖ξ + η‖ ^ 2 + ‖ξ - η‖ ^ 2 = 2 * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) := by
  simp only [EuclideanSpace.norm_sq_eq, PiLp.add_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma four_mul_inner_toEuclideanLin_symm {d : ℕ} {M : Mat d} (hM : M.IsSymm)
    (ξ η : Euc d) :
    4 * inner ℝ (Matrix.toEuclideanLin M ξ) η = quadForm M (ξ + η) - quadForm M (ξ - η) := by
  rw [PiLp.inner_apply]
  unfold quadForm
  have h1 : ∀ i j : Fin d,
      M i j * (ξ i + η i) * (ξ j + η j) - M i j * (ξ i - η i) * (ξ j - η j) =
      2 * (M i j * ξ i * η j) + 2 * (M i j * η i * ξ j) := fun i j => by ring
  have h2 :
      (∑ i : Fin d, ∑ j : Fin d, M i j * (ξ + η) i * (ξ + η) j) -
      (∑ i : Fin d, ∑ j : Fin d, M i j * (ξ - η) i * (ξ - η) j) =
      2 * (∑ i : Fin d, ∑ j : Fin d, M i j * ξ i * η j) +
      2 * (∑ i : Fin d, ∑ j : Fin d, M i j * η i * ξ j) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, PiLp.add_apply, PiLp.sub_apply, h1,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h2]
  have hswap :
      (∑ i : Fin d, ∑ j : Fin d, M i j * η i * ξ j) =
      (∑ i : Fin d, ∑ j : Fin d, M i j * ξ i * η j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hM.apply i j]
    ring
  have hinner :
      (∑ i : Fin d, inner ℝ (Matrix.toEuclideanLin M ξ i) (η i)) =
      ∑ i : Fin d, ∑ j : Fin d, M i j * ξ i * η j := by
    have hstep : (∑ i : Fin d, inner ℝ (Matrix.toEuclideanLin M ξ i) (η i)) =
        ∑ i : Fin d, ∑ j : Fin d, M i j * ξ j * η i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_coord, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hM.apply i j]
  rw [hswap, hinner]
  ring

private lemma matOpNorm_le_of_isSymm_quadForm {d : ℕ} {M : Mat d} {C : ℝ}
    (hM : M.IsSymm) (hC : 0 ≤ C)
    (hquad : ∀ v : Euc d, 0 ≤ quadForm M v ∧ quadForm M v ≤ C * ‖v‖ ^ 2) :
    matOpNorm M ≤ C := by
  unfold matOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun ξ => ?_
  set T : Euc d →L[ℝ] Euc d := (Matrix.toEuclideanLin M).toContinuousLinearMap
  by_cases hT : T ξ = 0
  · rw [hT, norm_zero]
    exact mul_nonneg hC (norm_nonneg ξ)
  · have hξ : ξ ≠ 0 := by
      intro h0
      exact hT (by simp [h0])
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hT_pos : 0 < ‖T ξ‖ := norm_pos_iff.mpr hT
    let η : Euc d := (‖ξ‖ / ‖T ξ‖) • T ξ
    have hη_norm : ‖η‖ = ‖ξ‖ := by
      simp only [η, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hξ_pos.le hT_pos.le)]
      exact div_mul_cancel₀ ‖ξ‖ hT_pos.ne'
    have hinner : inner ℝ (T ξ) η = ‖ξ‖ * ‖T ξ‖ := by
      simp only [η, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hT_pos.ne']
    have hpol : 4 * (‖ξ‖ * ‖T ξ‖) = quadForm M (ξ + η) - quadForm M (ξ - η) := by
      rw [← hinner]
      exact four_mul_inner_toEuclideanLin_symm hM ξ η
    have hup1 := (hquad (ξ + η)).2
    have hlo2 := (hquad (ξ - η)).1
    have hpar := norm_sq_add_add_norm_sq_sub ξ η
    rw [hη_norm] at hpar
    have hle : 4 * (‖ξ‖ * ‖T ξ‖) ≤ 4 * (C * ‖ξ‖ ^ 2) := by
      have h1 : quadForm M (ξ + η) - quadForm M (ξ - η) ≤ C * ‖ξ + η‖ ^ 2 + C * ‖ξ - η‖ ^ 2 := by
        have h2 : 0 ≤ C * ‖ξ - η‖ ^ 2 := by positivity
        linarith
      nlinarith [hpol, hpar]
    nlinarith

private lemma matOpNorm_sub_le {d : ℕ} (M N : Mat d) :
    matOpNorm (M - N) ≤ matOpNorm M + matOpNorm N := by
  unfold matOpNorm
  have hlin : (Matrix.toEuclideanLin (M - N)).toContinuousLinearMap =
      (Matrix.toEuclideanLin M).toContinuousLinearMap -
      (Matrix.toEuclideanLin N).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun ξ => ?_
    ext i
    simp [toEuclideanLin_apply_coord, sub_mul, Finset.sum_sub_distrib]
  rw [hlin]
  exact norm_sub_le _ _

private lemma matOpNorm_directSumId_sub {d : ℕ} (hd : 2 ≤ d) (A₂ : Euc 2 → Mat 2)
    (x₁ x₂ : Euc d) :
    matOpNorm (directSumId hd A₂ x₁ - directSumId hd A₂ x₂) =
      matOpNorm (A₂ (projTwo hd x₁) - A₂ (projTwo hd x₂)) := by
  unfold matOpNorm
  set D : Mat d := directSumId hd A₂ x₁ - directSumId hd A₂ x₂
  set D₂ : Mat 2 := A₂ (projTwo hd x₁) - A₂ (projTwo hd x₂)
  set T : Euc d →L[ℝ] Euc d := (Matrix.toEuclideanLin D).toContinuousLinearMap
  set T₂ : Euc 2 →L[ℝ] Euc 2 := (Matrix.toEuclideanLin D₂).toContinuousLinearMap
  have hT_eq : ∀ ξ : Euc d, T ξ = embedTwo hd (T₂ (projTwo hd ξ)) := by
    intro ξ
    ext i
    change Matrix.toEuclideanLin D ξ i = _
    rw [toEuclideanLin_apply_coord, embedTwo_apply]
    by_cases hi : i.val < 2
    · rw [dif_pos hi]
      change _ = Matrix.toEuclideanLin D₂ (projTwo hd ξ) ⟨i.val, hi⟩
      rw [toEuclideanLin_apply_coord]
      let g : Fin 2 → ℝ := fun j' => D₂ ⟨i.val, hi⟩ j' * projTwo hd ξ j'
      have hterm : (∑ j : Fin d, D i j * ξ j) =
          ∑ j : Fin d, if hj : j.val < 2 then g ⟨j.val, hj⟩ else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val < 2
        · simp only [D, D₂, g, Matrix.sub_apply, directSumId_apply_lt hd _ _ hi hj, projTwo_apply,
            dif_pos hj]
        · simp only [D, Matrix.sub_apply, directSumId_apply_lt_ge hd _ _ hi hj, sub_self, zero_mul,
            dif_neg hj]
      rw [hterm, sum_dite_lt_two hd g]
    · rw [dif_neg hi]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [D, Matrix.sub_apply, directSumId_apply_ge hd _ _ hi, sub_self, zero_mul]
  have hT_norm : ∀ ξ : Euc d, ‖T ξ‖ = ‖T₂ (projTwo hd ξ)‖ := fun ξ => by
    rw [hT_eq ξ, norm_embedTwo]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T₂) fun ξ => ?_
    rw [hT_norm ξ]
    calc ‖T₂ (projTwo hd ξ)‖ ≤ ‖T₂‖ * ‖projTwo hd ξ‖ := T₂.le_opNorm _
      _ ≤ ‖T₂‖ * ‖ξ‖ := mul_le_mul_of_nonneg_left (norm_projTwo_le hd ξ) (norm_nonneg T₂)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun η => ?_
    have h1 : ‖T₂ η‖ = ‖T (embedTwo hd η)‖ := by
      rw [hT_norm (embedTwo hd η), projTwo_embedTwo]
    rw [h1, ← norm_embedTwo hd η]
    exact T.le_opNorm _

private lemma matLinfNorm_directSumId_shift {d : ℕ} (hd : 2 ≤ d) (A₂ : Euc 2 → Mat 2)
    (y z : Euc d) :
    matLinfNorm (fun x : Euc d => directSumId hd A₂ (x + y) - directSumId hd A₂ (x + z)) =
      matLinfNorm (fun x₂ : Euc 2 => A₂ (x₂ + projTwo hd y) - A₂ (x₂ + projTwo hd z)) := by
  unfold matLinfNorm
  congr 1
  ext t
  simp only [Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨projTwo hd x, ?_⟩
    rw [matOpNorm_directSumId_sub hd A₂ (x + y) (x + z), projTwo_add, projTwo_add]
  · rintro ⟨x₂, rfl⟩
    refine ⟨embedTwo hd x₂, ?_⟩
    rw [matOpNorm_directSumId_sub hd A₂ (embedTwo hd x₂ + y) (embedTwo hd x₂ + z),
      projTwo_add, projTwo_add, projTwo_embedTwo]

private lemma directSumId_bohrModulus_le {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 4) {A₂ : Euc 2 → Mat 2}
    (hA₂_ell : IsSymmElliptic A₂ (1 - δ) (1 + δ)) (R₀ : ℝ) (hR₀ : 1 ≤ R₀) :
    bohrModulus (directSumId hd A₂) R₀ ≤ bohrModulus A₂ R₀ := by
  have hOp_bound : ∀ w : Euc 2, matOpNorm (A₂ w) ≤ 1 + δ := fun w =>
    matOpNorm_le_of_isSymm_quadForm (hA₂_ell.1 w) (by linarith) fun v =>
      ⟨le_trans (mul_nonneg (by linarith) (sq_nonneg _)) (hA₂_ell.2 w v).1, (hA₂_ell.2 w v).2⟩
  have hLinf_bounds : ∀ y₂ z₂ : Euc 2,
      0 ≤ matLinfNorm (fun x₂ : Euc 2 => A₂ (x₂ + y₂) - A₂ (x₂ + z₂)) ∧
      matLinfNorm (fun x₂ : Euc 2 => A₂ (x₂ + y₂) - A₂ (x₂ + z₂)) ≤ 2 * (1 + δ) := by
    intro y₂ z₂
    unfold matLinfNorm
    have hbdd : BddAbove (Set.range fun x₂ : Euc 2 => matOpNorm (A₂ (x₂ + y₂) - A₂ (x₂ + z₂))) := by
      refine ⟨2 * (1 + δ), ?_⟩
      rintro _ ⟨x₂, rfl⟩
      calc matOpNorm (A₂ (x₂ + y₂) - A₂ (x₂ + z₂))
          ≤ matOpNorm (A₂ (x₂ + y₂)) + matOpNorm (A₂ (x₂ + z₂)) := matOpNorm_sub_le _ _
        _ ≤ (1 + δ) + (1 + δ) := add_le_add (hOp_bound _) (hOp_bound _)
        _ = 2 * (1 + δ) := by ring
    constructor
    · refine le_trans ?_ (le_csSup hbdd ⟨(0 : Euc 2), rfl⟩)
      unfold matOpNorm
      exact norm_nonneg _
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨x₂, rfl⟩
      calc matOpNorm (A₂ (x₂ + y₂) - A₂ (x₂ + z₂))
          ≤ matOpNorm (A₂ (x₂ + y₂)) + matOpNorm (A₂ (x₂ + z₂)) := matOpNorm_sub_le _ _
        _ ≤ (1 + δ) + (1 + δ) := add_le_add (hOp_bound _) (hOp_bound _)
        _ = 2 * (1 + δ) := by ring
  let S₂ : Euc 2 → Set ℝ := fun y₂ =>
    {t : ℝ | ∃ z₂ : Euc 2, ‖z₂‖ ≤ R₀ ∧ t = matLinfNorm (fun x₂ : Euc 2 => A₂ (x₂ + y₂) - A₂ (x₂ + z₂))}
  let S : Euc d → Set ℝ := fun y =>
    {t : ℝ | ∃ z : Euc d, ‖z‖ ≤ R₀ ∧
      t = matLinfNorm (fun x : Euc d => directSumId hd A₂ (x + y) - directSumId hd A₂ (x + z))}
  have hS₂_nonempty : ∀ y₂ : Euc 2, (S₂ y₂).Nonempty := fun y₂ =>
    ⟨matLinfNorm (fun x₂ : Euc 2 => A₂ (x₂ + y₂) - A₂ (x₂ + 0)), 0, by simp; linarith, rfl⟩
  have hS_bddBelow : ∀ y : Euc d, BddBelow (S y) := by
    intro y
    refine ⟨0, ?_⟩
    rintro t ⟨z, _, rfl⟩
    rw [matLinfNorm_directSumId_shift]
    exact (hLinf_bounds (projTwo hd y) (projTwo hd z)).1
  have hrange_bddAbove : BddAbove (Set.range fun y₂ : Euc 2 => sInf (S₂ y₂)) := by
    refine ⟨2 * (1 + δ), ?_⟩
    rintro _ ⟨y₂, rfl⟩
    have h0_mem : matLinfNorm (fun x₂ : Euc 2 => A₂ (x₂ + y₂) - A₂ (x₂ + 0)) ∈ S₂ y₂ :=
      ⟨0, by simp; linarith, rfl⟩
    have hS₂_bddBelow : BddBelow (S₂ y₂) := by
      refine ⟨0, ?_⟩
      rintro t ⟨z₂, _, rfl⟩
      exact (hLinf_bounds y₂ z₂).1
    exact (csInf_le hS₂_bddBelow h0_mem).trans (hLinf_bounds y₂ 0).2
  unfold bohrModulus
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  have hinf_le : sInf (S y) ≤ sInf (S₂ (projTwo hd y)) := by
    refine le_csInf (hS₂_nonempty (projTwo hd y)) ?_
    rintro t ⟨z₂, hz₂, rfl⟩
    refine csInf_le (hS_bddBelow y) ?_
    refine ⟨embedTwo hd z₂, by rw [norm_embedTwo]; exact hz₂, ?_⟩
    rw [matLinfNorm_directSumId_shift, projTwo_embedTwo]
  exact hinf_le.trans (le_csSup hrange_bddAbove ⟨projTwo hd y, rfl⟩)

/-! ### Part 5a: Calculus lemmas for `u = w ∘ projTwo` and `meanSubtractedRescaled` -/

private lemma differentiableAt_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun z => ∑ i ∈ s, f i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using differentiableAt_const (0 : ℝ)
  | @insert a s ha ih =>
    have hfun : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z := by
      funext z; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private noncomputable def ofFunCLE (d : ℕ) : (Fin d → ℝ) →L[ℝ] Euc d :=
  LinearMap.toContinuousLinearMap
    { toFun := (EuclideanSpace.equiv (Fin d) ℝ).symm
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl }

private lemma continuousOn_gradVec_of_contDiffOn {d : ℕ} {U K : Set (Euc d)}
    (hU : IsOpen U) (hKU : K ⊆ U) {u : Euc d → ℝ} (hu : ContDiffOn ℝ ∞ u U) :
    ContinuousOn (gradVec u) K := by
  intro y hy
  have hca : ContDiffAt ℝ ∞ u y := hu.contDiffAt (hU.mem_nhds (hKU hy))
  have hfderiv : ContinuousAt (fderiv ℝ u) y :=
    (hca.fderiv_right (m := 1) (by
      change ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)).continuousAt
  have hcoord : ContinuousAt (fun z : Euc d => fun i : Fin d =>
      fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ))) y :=
    continuousAt_pi.mpr fun i =>
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.continuousAt).comp hfderiv
  exact ((ofFunCLE d).continuous.continuousAt.comp hcoord).continuousWithinAt

private lemma differentiableAt_fluxVec_coord {d : ℕ} {A : Euc d → Mat d} (hA : IsSmoothMat A)
    {U : Set (Euc d)} (hU : IsOpen U) {u : Euc d → ℝ} (hu : ContDiffOn ℝ ∞ u U)
    {y : Euc d} (hy : y ∈ U) (i : Fin d) :
    DifferentiableAt ℝ (fun z : Euc d => fluxVec A u z i) y := by
  have hfun : (fun z : Euc d => fluxVec A u z i) =
      fun z => ∑ j : Fin d, A z i j * fderiv ℝ u z (EuclideanSpace.single j (1 : ℝ)) := by
    funext z
    rw [fluxVec, toEuclideanLin_apply_coord]
    simp [gradVec]
  rw [hfun]
  refine differentiableAt_finset_sum Finset.univ _ y fun j _ => ?_
  have h1 : DifferentiableAt ℝ (fun z => A z i j) y :=
    (hA i j).contDiffAt.differentiableAt (by simp)
  have hca : ContDiffAt ℝ ∞ u y := hu.contDiffAt (hU.mem_nhds hy)
  have h2 : DifferentiableAt ℝ (fun z => fderiv ℝ u z (EuclideanSpace.single j (1 : ℝ))) y :=
    (((hca.fderiv_right (m := 1) (by
      change ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)).clm_apply contDiffAt_const).differentiableAt (by simp))
  exact h1.mul h2

private lemma gradVec_comp_projTwo {d : ℕ} (hd : 2 ≤ d) {U : Set (Euc 2)} (hU : IsOpen U)
    {w : Euc 2 → ℝ} (hw : ContDiffOn ℝ ∞ w U) {y : Euc d} (hy : projTwo hd y ∈ U) :
    gradVec (fun z : Euc d => w (projTwo hd z)) y = embedTwo hd (gradVec w (projTwo hd y)) := by
  have hw_diff : DifferentiableAt ℝ w (projTwo hd y) :=
    (hw.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hfderiv : fderiv ℝ (fun z : Euc d => w (projTwo hd z)) y =
      (fderiv ℝ w (projTwo hd y)).comp (projTwoCLM hd) :=
    (hw_diff.hasFDerivAt.comp y (projTwoCLM hd).hasFDerivAt).fderiv
  ext i
  rw [gradVec, embedTwo_apply]
  change fderiv ℝ (fun z : Euc d => w (projTwo hd z)) y (EuclideanSpace.single i (1 : ℝ)) = _
  rw [hfderiv, ContinuousLinearMap.comp_apply, projTwoCLM_apply, projTwo_single]
  by_cases hi : i.val < 2
  · rw [dif_pos hi, dif_pos hi]
    rfl
  · rw [dif_neg hi, dif_neg hi, map_zero]

private lemma fluxVec_comp_projTwo {d : ℕ} (hd : 2 ≤ d) {A₂ : Euc 2 → Mat 2}
    {U : Set (Euc 2)} (hU : IsOpen U) {w : Euc 2 → ℝ} (hw : ContDiffOn ℝ ∞ w U)
    {y : Euc d} (hy : projTwo hd y ∈ U) :
    fluxVec (directSumId hd A₂) (fun z : Euc d => w (projTwo hd z)) y =
      embedTwo hd (fluxVec A₂ w (projTwo hd y)) := by
  ext i
  rw [fluxVec, gradVec_comp_projTwo hd hU hw hy, toEuclideanLin_apply_coord, embedTwo_apply]
  by_cases hi : i.val < 2
  · rw [dif_pos hi]
    change _ = Matrix.toEuclideanLin (A₂ (projTwo hd y)) (gradVec w (projTwo hd y)) ⟨i.val, hi⟩
    rw [toEuclideanLin_apply_coord]
    let g : Fin 2 → ℝ := fun j' =>
      A₂ (projTwo hd y) ⟨i.val, hi⟩ j' * gradVec w (projTwo hd y) j'
    have hterm : (∑ j : Fin d, directSumId hd A₂ y i j *
        embedTwo hd (gradVec w (projTwo hd y)) j) =
        ∑ j : Fin d, if hj : j.val < 2 then g ⟨j.val, hj⟩ else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val < 2
      · rw [directSumId_apply_lt hd A₂ y hi hj, embedTwo_apply, dif_pos hj, dif_pos hj]
      · rw [directSumId_apply_lt_ge hd A₂ y hi hj, zero_mul, dif_neg hj]
    rw [hterm, sum_dite_lt_two hd g]
  · rw [dif_neg hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j.val < 2
    · have hij : i ≠ j := by
        intro h; subst h; exact hi hj
      rw [directSumId_apply_ge hd A₂ y hi, if_neg hij, zero_mul]
    · rw [embedTwo_apply, dif_neg hj, mul_zero]

private lemma divVec_comp_projTwo {d : ℕ} (hd : 2 ≤ d) {A₂ : Euc 2 → Mat 2}
    (hA₂ : IsSmoothMat A₂) {U : Set (Euc 2)} (hU : IsOpen U) {w : Euc 2 → ℝ}
    (hw : ContDiffOn ℝ ∞ w U) {y : Euc d} (hy : projTwo hd y ∈ U) :
    divVec (fluxVec (directSumId hd A₂) (fun z : Euc d => w (projTwo hd z))) y =
      divVec (fluxVec A₂ w) (projTwo hd y) := by
  let V : Set (Euc d) := projTwoCLM hd ⁻¹' U
  have hV_open : IsOpen V := hU.preimage (projTwoCLM hd).continuous
  have hyV : y ∈ V := hy
  unfold divVec
  let g : Fin 2 → ℝ := fun j =>
    fderiv ℝ (fun z₂ : Euc 2 => fluxVec A₂ w z₂ j) (projTwo hd y)
      (EuclideanSpace.single j (1 : ℝ))
  have hterm : ∀ i : Fin d,
      fderiv ℝ (fun z : Euc d =>
        fluxVec (directSumId hd A₂) (fun z' => w (projTwo hd z')) z i) y
        (EuclideanSpace.single i (1 : ℝ)) =
      if hi : i.val < 2 then g ⟨i.val, hi⟩ else 0 := by
    intro i
    by_cases hi : i.val < 2
    · rw [dif_pos hi]
      have heq : (fun z : Euc d =>
          fluxVec (directSumId hd A₂) (fun z' => w (projTwo hd z')) z i) =ᶠ[𝓝 y]
          fun z : Euc d => fluxVec A₂ w (projTwoCLM hd z) ⟨i.val, hi⟩ := by
        refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hyV, fun z hz => ?_⟩
        dsimp only
        rw [fluxVec_comp_projTwo hd hU hw hz, embedTwo_apply, dif_pos hi, projTwoCLM_apply]
      rw [heq.fderiv_eq]
      have hdiff := differentiableAt_fluxVec_coord hA₂ hU hw hy ⟨i.val, hi⟩
      have hfderiv : fderiv ℝ (fun z : Euc d => fluxVec A₂ w (projTwoCLM hd z) ⟨i.val, hi⟩) y =
          (fderiv ℝ (fun z₂ : Euc 2 => fluxVec A₂ w z₂ ⟨i.val, hi⟩) (projTwo hd y)).comp
            (projTwoCLM hd) :=
        (hdiff.hasFDerivAt.comp y (projTwoCLM hd).hasFDerivAt).fderiv
      rw [hfderiv, ContinuousLinearMap.comp_apply, projTwoCLM_apply, projTwo_single, dif_pos hi]
    · rw [dif_neg hi]
      have heq : (fun z : Euc d =>
          fluxVec (directSumId hd A₂) (fun z' => w (projTwo hd z')) z i) =ᶠ[𝓝 y]
          fun _ : Euc d => (0 : ℝ) := by
        refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hyV, fun z hz => ?_⟩
        dsimp only
        rw [fluxVec_comp_projTwo hd hU hw hz, embedTwo_apply, dif_neg hi]
      rw [heq.fderiv_eq]
      simp
  simp_rw [hterm]
  exact sum_dite_lt_two hd g

private lemma gradVec_meanSubtractedRescaled {d : ℕ} {R₀ R_big : ℝ} (hR₀ : 0 < R₀)
    {u : Euc d → ℝ} (hu : ContDiffOn ℝ ∞ u (Metric.ball (0 : Euc d) R_big))
    {x : Euc d} (hx : R₀ • x ∈ Metric.ball (0 : Euc d) R_big) :
    gradVec (meanSubtractedRescaled R₀ u) x = gradVec u (R₀ • x) := by
  have hu_diff : DifferentiableAt ℝ u (R₀ • x) :=
    (hu.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hsmul : HasFDerivAt (fun z : Euc d => R₀ • z) (R₀ • ContinuousLinearMap.id ℝ (Euc d)) x :=
    (hasFDerivAt_id x).const_smul R₀
  have hcomp : HasFDerivAt (fun z : Euc d => u (R₀ • z))
      ((fderiv ℝ u (R₀ • x)).comp (R₀ • ContinuousLinearMap.id ℝ (Euc d))) x :=
    hu_diff.hasFDerivAt.comp x hsmul
  set c : ℝ := (volume (Metric.ball (0 : Euc d) R₀)).toReal⁻¹ *
    (∫ y in Metric.ball (0 : Euc d) R₀, u y)
  have hv_deriv : HasFDerivAt (meanSubtractedRescaled R₀ u)
      (R₀⁻¹ • ((fderiv ℝ u (R₀ • x)).comp (R₀ • ContinuousLinearMap.id ℝ (Euc d)))) x := by
    change HasFDerivAt (fun y : Euc d => R₀⁻¹ * (u (R₀ • y) - c)) _ x
    exact (hcomp.sub_const c).const_mul R₀⁻¹
  ext i
  rw [gradVec, gradVec]
  change fderiv ℝ (meanSubtractedRescaled R₀ u) x (EuclideanSpace.single i (1 : ℝ)) =
    fderiv ℝ u (R₀ • x) (EuclideanSpace.single i (1 : ℝ))
  rw [hv_deriv.fderiv]
  simp [map_smul, smul_eq_mul]
  exact inv_mul_cancel_left₀ (ne_of_gt hR₀) _

private lemma divVec_meanSubtractedRescaled {d : ℕ} {R₀ R_big : ℝ} (hR₀ : 0 < R₀)
    (hR_lt : R₀ < R_big) {A : Euc d → Mat d} (hA : IsSmoothMat A)
    {u : Euc d → ℝ} (hu : ContDiffOn ℝ ∞ u (Metric.ball (0 : Euc d) R_big))
    {x : Euc d} (hx : x ∈ Metric.ball (0 : Euc d) 1) :
    divVec (fluxVec (fun z => A (R₀ • z)) (meanSubtractedRescaled R₀ u)) x =
      R₀ * divVec (fluxVec A u) (R₀ • x) := by
  have hx_big : ∀ z ∈ Metric.ball (0 : Euc d) 1, R₀ • z ∈ Metric.ball (0 : Euc d) R_big := by
    intro z hz
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR₀] at hz ⊢
    nlinarith
  unfold divVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : (fun z : Euc d =>
      fluxVec (fun w => A (R₀ • w)) (meanSubtractedRescaled R₀ u) z i) =ᶠ[𝓝 x]
      fun z : Euc d => fluxVec A u (R₀ • z) i := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball (0 : Euc d) 1, Metric.isOpen_ball.mem_nhds hx, fun z hz => ?_⟩
    simp only [fluxVec, gradVec_meanSubtractedRescaled hR₀ hu (hx_big z hz)]
  rw [heq.fderiv_eq]
  have hdiff := differentiableAt_fluxVec_coord hA Metric.isOpen_ball hu (hx_big x hx) i
  have hsmul : HasFDerivAt (fun z : Euc d => R₀ • z) (R₀ • ContinuousLinearMap.id ℝ (Euc d)) x :=
    (hasFDerivAt_id x).const_smul R₀
  have hfderiv : fderiv ℝ (fun z : Euc d => fluxVec A u (R₀ • z) i) x =
      (fderiv ℝ (fun y : Euc d => fluxVec A u y i) (R₀ • x)).comp
        (R₀ • ContinuousLinearMap.id ℝ (Euc d)) :=
    (hdiff.hasFDerivAt.comp x hsmul).fderiv
  rw [hfderiv]
  simp [ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]

/-! ### Part 5b: Measure-theory, Fubini-Haar splitting, and scaling lemmas -/

private abbrev RestIdx (d : ℕ) := {i : Fin d // ¬ i.val < 2}

private lemma card_restIdx {d : ℕ} (hd : 2 ≤ d) : Fintype.card (RestIdx d) = d - 2 := by
  let i₀ : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩
  let i₁ : Fin d := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have hval := congrArg Fin.val h
    simp [i₀, i₁] at hval
  have hlt : Finset.univ.filter (fun i : Fin d => i.val < 2) = {i₀, i₁} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hi
      have h01 : i.val = 0 ∨ i.val = 1 := by omega
      rcases h01 with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    · rintro (rfl | rfl) <;> simp [i₀, i₁]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin d))) (p := fun i : Fin d => i.val < 2)
  rw [hlt, Finset.card_pair hne, Finset.card_univ, Fintype.card_fin] at hsum
  rw [Fintype.card_subtype]
  omega

private noncomputable def splitLE {d : ℕ} (hd : 2 ≤ d) :
    Euc d ≃ₗ[ℝ] (Euc 2 × (RestIdx d → ℝ)) where
  toFun y := (projTwo hd y, fun i => y i.1)
  invFun p := (EuclideanSpace.equiv (Fin d) ℝ).symm fun i : Fin d =>
    if hi : i.val < 2 then p.1 ⟨i.val, hi⟩ else p.2 ⟨i, hi⟩
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · ext i; simp [projTwo_apply]
    · ext i; simp
  map_smul' c x := by
    refine Prod.ext ?_ ?_
    · ext i; simp [projTwo_apply]
    · ext i; simp
  left_inv y := by
    ext i
    change (if hi : i.val < 2 then projTwo hd y ⟨i.val, hi⟩ else y i) = y i
    by_cases hi : i.val < 2
    · rw [dif_pos hi, projTwo_apply]
    · rw [dif_neg hi]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · ext i
      rw [projTwo_apply]
      change (if h : i.val < 2 then p.1 ⟨i.val, h⟩ else p.2 ⟨⟨i.val, _⟩, h⟩) = p.1 i
      rw [dif_pos i.isLt]
    · ext i
      change (if h : i.1.val < 2 then p.1 ⟨i.1.val, h⟩ else p.2 ⟨i.1, h⟩) = p.2 i
      rw [dif_neg i.2]

private noncomputable def splitCLE {d : ℕ} (hd : 2 ≤ d) :
    Euc d ≃L[ℝ] (Euc 2 × (RestIdx d → ℝ)) where
  toLinearEquiv := splitLE hd
  continuous_toFun := (splitLE hd).toLinearMap.toContinuousLinearMap.continuous
  continuous_invFun := (splitLE hd).symm.toLinearMap.toContinuousLinearMap.continuous

private noncomputable def splitMeasEquiv {d : ℕ} (hd : 2 ≤ d) :
    Euc d ≃ᵐ (Euc 2 × (RestIdx d → ℝ)) :=
  (splitCLE hd).toHomeomorph.toMeasurableEquiv

private lemma exists_pos_map_splitMeasEquiv {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      Measure.map (splitMeasEquiv hd) (volume : Measure (Euc d)) =
        ENNReal.ofReal c • (volume : Measure (Euc 2 × (RestIdx d → ℝ))) := by
  let e := splitCLE hd
  let μ : Measure (Euc 2 × (RestIdx d → ℝ)) := Measure.map e volume
  have hfin : IsFiniteMeasureOnCompacts μ := ⟨fun K hK => by
    rw [Measure.map_apply e.continuous.measurable hK.measurableSet]
    have hpre : e ⁻¹' K = e.symm '' K := by
      ext x
      constructor
      · intro hx; exact ⟨e x, hx, e.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [hpre]
    exact (hK.image e.symm.continuous).measure_lt_top⟩
  have hopen : Measure.IsOpenPosMeasure μ := ⟨fun U hU hne => by
    rw [Measure.map_apply e.continuous.measurable hU.measurableSet]
    rcases hne with ⟨y, hy⟩
    exact (hU.preimage e.continuous).measure_ne_zero volume ⟨e.symm y, by simpa using hy⟩⟩
  have hinv : Measure.IsAddLeftInvariant μ := ⟨fun a => by
    rw [Measure.map_map (measurable_const_add a) e.continuous.measurable]
    have hcomp : ((a + ·) ∘ ⇑e) = (⇑e ∘ (e.symm a + ·)) := by
      funext x; simp [map_add]
    rw [hcomp, ← Measure.map_map e.continuous.measurable (measurable_const_add (e.symm a)),
      map_add_left_eq_self volume (e.symm a)]⟩
  have : Measure.IsAddHaarMeasure μ := {}
  have : Measure.IsAddHaarMeasure (volume : Measure (Euc 2 × (RestIdx d → ℝ))) := by
    change Measure.IsAddHaarMeasure ((volume : Measure (Euc 2)).prod (volume : Measure (RestIdx d → ℝ)))
    infer_instance
  have hsmul : μ = Measure.addHaarScalarFactor μ volume • volume :=
    Measure.isAddLeftInvariant_eq_smul μ volume
  have hpos : 0 < Measure.addHaarScalarFactor μ volume :=
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
  refine ⟨(Measure.addHaarScalarFactor μ volume : ℝ), NNReal.coe_pos.mpr hpos, ?_⟩
  change μ = _
  conv_lhs => rw [hsmul]
  ext s _
  rw [smul_apply, smul_apply, ENNReal.ofReal_coe_nnreal]
  rfl

private def restCube (d : ℕ) (a : ℝ) : Set (RestIdx d → ℝ) :=
  Set.univ.pi (fun _ : RestIdx d => Set.Ioo (-a) a)

private lemma measurableSet_restCube (d : ℕ) (a : ℝ) : MeasurableSet (restCube d a) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

private lemma volume_restCube {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) :
    volume (restCube d a) = ENNReal.ofReal (2 * a) ^ (d - 2) := by
  unfold restCube
  change Measure.pi (fun _ : RestIdx d => (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    card_restIdx hd]

private lemma volume_restCube_toReal {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) :
    (volume (restCube d a)).toReal = (2 * a) ^ (d - 2) := by
  rw [volume_restCube hd ha, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]

private lemma volume_restCube_lt_top {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) :
    volume (restCube d a) < ⊤ := by
  rw [volume_restCube hd ha]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

private lemma volume_ball_toReal {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball (0 : Euc d) r)).toReal =
      r ^ d * (volume (Metric.ball (0 : Euc d) 1)).toReal := by
  haveI : Nontrivial (Euc d) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), fun h => by
      have h0 := congrArg (fun x : Euc d => x ⟨0, hd⟩) h
      simp [euc_single_apply] at h0⟩⟩
  rw [Measure.addHaar_ball (μ := (volume : Measure (Euc d))) (0 : Euc d) hr.le]
  simp only [finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (pow_nonneg hr.le d)]

private lemma volume_ball_toReal_pos {d : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < (volume (Metric.ball (0 : Euc d) r)).toReal :=
  ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr hr))
    measure_ball_lt_top.ne

private lemma setIntegral_mono_subset_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hsub : s ⊆ t) (hf_nonneg : ∀ x, 0 ≤ f x) (hft : IntegrableOn f t μ) :
    ∫ x in s, f x ∂μ ≤ ∫ x in t, f x ∂μ := by
  rw [← integral_indicator hs, ← integral_indicator ht]
  refine integral_mono
    ((integrable_indicator_iff hs).mpr (hft.mono_set hsub))
    ((integrable_indicator_iff ht).mpr hft) fun x => ?_
  by_cases hx : x ∈ s
  · simp [hx, hsub hx]
  · by_cases hxt : x ∈ t
    · simp [hx, hxt, hf_nonneg x]
    · simp [hx, hxt]

private lemma setIntegral_preimage_split_prod {d : ℕ} (hd : 2 ≤ d)
    {c : ℝ} (hc : 0 < c)
    (hmap : Measure.map (splitMeasEquiv hd) (volume : Measure (Euc d)) =
      ENNReal.ofReal c • (volume : Measure (Euc 2 × (RestIdx d → ℝ))))
    {A : Set (Euc 2)} (hA : MeasurableSet A) {B : Set (RestIdx d → ℝ)} (hB : MeasurableSet B)
    (f : Euc 2 → ℝ) :
    (∫ y in splitMeasEquiv hd ⁻¹' (A ×ˢ B), f (projTwo hd y)) =
      c * (volume B).toReal * (∫ x in A, f x) := by
  have hpre_meas : MeasurableSet (splitMeasEquiv hd ⁻¹' (A ×ˢ B)) :=
    (hA.prod hB).preimage (splitMeasEquiv hd).measurable
  rw [← integral_indicator hpre_meas]
  have hind : (splitMeasEquiv hd ⁻¹' (A ×ˢ B)).indicator (fun y => f (projTwo hd y)) =
      fun y => (A ×ˢ B).indicator (fun p : Euc 2 × (RestIdx d → ℝ) => f p.1) (splitMeasEquiv hd y) := by
    funext y
    by_cases hy : splitMeasEquiv hd y ∈ A ×ˢ B
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hy), Set.indicator_of_mem hy]; rfl
    · rw [Set.indicator_of_notMem (show y ∉ splitMeasEquiv hd ⁻¹' (A ×ˢ B) from hy),
        Set.indicator_of_notMem hy]
  rw [hind, ← integral_map_equiv (splitMeasEquiv hd), hmap, integral_smul_measure,
    ENNReal.toReal_ofReal hc.le, smul_eq_mul, integral_indicator (hA.prod hB)]
  have hprod : (∫ p in A ×ˢ B, f p.1) = (∫ x in A, f x) * (volume B).toReal := by
    have h1 : (∫ p in A ×ˢ B, f p.1) = ∫ p in A ×ˢ B, f p.1 * (1 : ℝ) ∂(volume.prod volume) := by
      change (∫ p in A ×ˢ B, f p.1 ∂(volume.prod volume)) = _
      congr 1; funext p; ring
    rw [h1, setIntegral_prod_mul (f := f) (g := fun _ => (1 : ℝ)), setIntegral_const,
      Measure.real_def, smul_eq_mul, mul_one]
  rw [hprod]
  ring

private lemma integrableOn_preimage_split_prod {d : ℕ} (hd : 2 ≤ d)
    {c : ℝ}
    (hmap : Measure.map (splitMeasEquiv hd) (volume : Measure (Euc d)) =
      ENNReal.ofReal c • (volume : Measure (Euc 2 × (RestIdx d → ℝ))))
    {A : Set (Euc 2)} (hA : MeasurableSet A) {B : Set (RestIdx d → ℝ)} (hB : MeasurableSet B)
    (hB_fin : volume B < ⊤) {f : Euc 2 → ℝ} (hf : IntegrableOn f A volume) :
    IntegrableOn (fun y : Euc d => f (projTwo hd y)) (splitMeasEquiv hd ⁻¹' (A ×ˢ B)) volume := by
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin⟩
  have hprod : IntegrableOn (fun p : Euc 2 × (RestIdx d → ℝ) => f p.1) (A ×ˢ B) volume := by
    unfold IntegrableOn
    change Integrable (fun p : Euc 2 × (RestIdx d → ℝ) => f p.1)
      ((volume.prod volume).restrict (A ×ˢ B))
    rw [← Measure.prod_restrict]
    change Integrable (f ∘ Prod.fst) ((volume.restrict A).prod (volume.restrict B))
    rw [integrable_prod_iff
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)]
    refine ⟨Eventually.of_forall fun x => by
      dsimp only [Function.comp_apply]
      exact integrable_const (f x), ?_⟩
    simp only [Function.comp_apply, integral_const, Measure.real_def, smul_eq_mul]
    exact hf.norm.const_mul _
  have hind_prod : Integrable ((A ×ˢ B).indicator (fun p : Euc 2 × (RestIdx d → ℝ) => f p.1)) volume :=
    (integrable_indicator_iff (hA.prod hB)).mpr hprod
  have hsmul : Integrable ((A ×ˢ B).indicator (fun p : Euc 2 × (RestIdx d → ℝ) => f p.1))
      (Measure.map (splitMeasEquiv hd) volume) := by
    rw [hmap]
    exact hind_prod.smul_measure ENNReal.ofReal_ne_top
  have hcomp := (integrable_map_measure hsmul.aestronglyMeasurable
    (splitMeasEquiv hd).measurable.aemeasurable).mp hsmul
  have hpre_meas : MeasurableSet (splitMeasEquiv hd ⁻¹' (A ×ˢ B)) :=
    (hA.prod hB).preimage (splitMeasEquiv hd).measurable
  refine (integrable_indicator_iff hpre_meas).mp ?_
  have heq : (splitMeasEquiv hd ⁻¹' (A ×ˢ B)).indicator (fun y : Euc d => f (projTwo hd y)) =
      ((A ×ˢ B).indicator (fun p : Euc 2 × (RestIdx d → ℝ) => f p.1)) ∘ splitMeasEquiv hd := by
    funext y
    simp only [Function.comp_apply, Set.indicator_apply, Set.mem_preimage]
    rfl
  rw [heq]
  exact hcomp

private noncomputable def smulMeasEquiv {d : ℕ} (R₀ : ℝ) (hR₀ : R₀ ≠ 0) : Euc d ≃ᵐ Euc d where
  toFun x := R₀ • x
  invFun y := R₀⁻¹ • y
  left_inv x := by simp [smul_smul, inv_mul_cancel₀ hR₀]
  right_inv y := by simp [smul_smul, mul_inv_cancel₀ hR₀]
  measurable_toFun := measurable_const_smul R₀
  measurable_invFun := measurable_const_smul R₀⁻¹

open scoped Pointwise in
private lemma setIntegral_comp_smul_ball {d : ℕ} {R₀ ρ : ℝ} (hR₀ : 0 < R₀) (f : Euc d → ℝ) :
    (∫ x in Metric.ball (0 : Euc d) ρ, f (R₀ • x)) =
      (R₀ ^ d)⁻¹ * (∫ y in Metric.ball (0 : Euc d) (R₀ * ρ), f y) := by
  let e := smulMeasEquiv (d := d) R₀ (ne_of_gt hR₀)
  have hmap : Measure.map e (volume : Measure (Euc d)) =
      ENNReal.ofReal ((R₀ ^ d)⁻¹) • (volume : Measure (Euc d)) := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.smul_apply, smul_eq_mul]
    have hpre : e ⁻¹' s = R₀⁻¹ • s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_smul_set]
      constructor
      · intro hx
        exact ⟨R₀ • x, hx, by simp [smul_smul, inv_mul_cancel₀ (ne_of_gt hR₀)]⟩
      · rintro ⟨y, hy, rfl⟩
        change R₀ • (R₀⁻¹ • y) ∈ s
        simpa [smul_smul, mul_inv_cancel₀ (ne_of_gt hR₀)] using hy
    rw [hpre, Measure.addHaar_smul (μ := (volume : Measure (Euc d))) R₀⁻¹ s,
      finrank_euclideanSpace_fin]
    congr 1
    rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hR₀.le) d), inv_pow]
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have hind : (Metric.ball (0 : Euc d) ρ).indicator (fun x => f (R₀ • x)) =
      fun x => (Metric.ball (0 : Euc d) (R₀ * ρ)).indicator f (e x) := by
    funext x
    change (Metric.ball (0 : Euc d) ρ).indicator (fun x => f (R₀ • x)) x =
      (Metric.ball (0 : Euc d) (R₀ * ρ)).indicator f (R₀ • x)
    have hiff : ‖x‖ < ρ ↔ R₀ * ‖x‖ < R₀ * ρ :=
      ⟨fun h => mul_lt_mul_of_pos_left h hR₀, fun h => lt_of_mul_lt_mul_left h hR₀.le⟩
    by_cases hx : ‖x‖ < ρ
    · rw [Set.indicator_of_mem (by simpa [Metric.mem_ball, dist_zero_right] using hx),
        Set.indicator_of_mem (by simpa [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_eq_abs, abs_of_pos hR₀] using hiff.mp hx)]
    · rw [Set.indicator_of_notMem (by simpa [Metric.mem_ball, dist_zero_right] using hx),
        Set.indicator_of_notMem (by simpa [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_eq_abs, abs_of_pos hR₀] using mt hiff.mpr hx)]
  rw [hind, ← integral_map_equiv e, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

private lemma ballL2GradAvg_meanSubtractedRescaled {d : ℕ} (hd : 0 < d) {R₀ R_big ρ : ℝ}
    (hR₀ : 0 < R₀) (hR_lt : R₀ < R_big) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {u : Euc d → ℝ} (hu : ContDiffOn ℝ ∞ u (Metric.ball (0 : Euc d) R_big)) :
    ballL2GradAvg ρ (meanSubtractedRescaled R₀ u) = ballL2GradAvg (R₀ * ρ) u := by
  unfold ballL2GradAvg
  congr 1
  have hcongr : (∫ x in Metric.ball (0 : Euc d) ρ, ‖gradVec (meanSubtractedRescaled R₀ u) x‖ ^ 2) =
      ∫ x in Metric.ball (0 : Euc d) ρ, ‖gradVec u (R₀ • x)‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    have hx_big : R₀ • x ∈ Metric.ball (0 : Euc d) R_big := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hR₀] at hx ⊢
      nlinarith
    rw [gradVec_meanSubtractedRescaled hR₀ hu hx_big]
  rw [hcongr, setIntegral_comp_smul_ball hR₀ (fun y => ‖gradVec u y‖ ^ 2),
    volume_ball_toReal hd hρ0, volume_ball_toReal hd (mul_pos hR₀ hρ0)]
  have hV_ne : (volume (Metric.ball (0 : Euc d) 1)).toReal ≠ 0 :=
    (volume_ball_toReal_pos (d := d) one_pos).ne'
  have hR_ne : R₀ ^ d ≠ 0 := (pow_pos hR₀ d).ne'
  have hρ_ne : ρ ^ d ≠ 0 := (pow_pos hρ0 d).ne'
  rw [mul_pow]
  field_simp [hV_ne, hR_ne, hρ_ne]

private lemma mean_meanSubtractedRescaled {d : ℕ} (hd : 0 < d) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {u : Euc d → ℝ} (hu_cont : ContinuousOn u (Metric.closedBall (0 : Euc d) R₀)) :
    (∫ x in Metric.ball (0 : Euc d) 1, meanSubtractedRescaled R₀ u x) = 0 := by
  unfold meanSubtractedRescaled
  set c : ℝ := (volume (Metric.ball (0 : Euc d) R₀)).toReal⁻¹ *
    (∫ y in Metric.ball (0 : Euc d) R₀, u y)
  rw [integral_const_mul]
  have hu_comp_cont : ContinuousOn (fun x : Euc d => u (R₀ • x)) (Metric.closedBall (0 : Euc d) 1) := by
    refine hu_cont.comp (continuous_const_smul R₀).continuousOn fun x hx => ?_
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR₀] at hx ⊢
    nlinarith
  have hu_comp_int : IntegrableOn (fun x : Euc d => u (R₀ • x)) (Metric.ball (0 : Euc d) 1) volume :=
    (hu_comp_cont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Euc d) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hc_int : IntegrableOn (fun _ : Euc d => c) (Metric.ball (0 : Euc d) 1) volume :=
    integrable_const c
  rw [integral_sub hu_comp_int hc_int, setIntegral_comp_smul_ball hR₀ u, mul_one,
    setIntegral_const, Measure.real_def, smul_eq_mul]
  have hV_ne : (volume (Metric.ball (0 : Euc d) 1)).toReal ≠ 0 :=
    (volume_ball_toReal_pos (d := d) one_pos).ne'
  have hR_ne : R₀ ^ d ≠ 0 := (pow_pos hR₀ d).ne'
  simp only [c, volume_ball_toReal hd hR₀]
  field_simp [hV_ne, hR_ne]
  ring

private lemma eq_zero_on_ball_of_setIntegral_sq_eq_zero {d : ℕ} {R : ℝ}
    {v : Euc d → ℝ} (hv_cont : ContinuousOn v (Metric.ball (0 : Euc d) R))
    (hv_int : IntegrableOn (fun x => (v x) ^ 2) (Metric.ball (0 : Euc d) R) volume)
    (hzero : (∫ x in Metric.ball (0 : Euc d) R, (v x) ^ 2) = 0) :
    ∀ x ∈ Metric.ball (0 : Euc d) R, v x = 0 := by
  intro x hx
  by_contra hvx
  have hpos : 0 < (v x) ^ 2 := sq_pos_of_ne_zero hvx
  have hcont_sq : ContinuousAt (fun z => (v z) ^ 2) x :=
    (hv_cont.continuousAt (Metric.isOpen_ball.mem_nhds hx)).pow 2
  have hmem : {z : Euc d | (v x) ^ 2 / 2 < (v z) ^ 2} ∈ 𝓝 x :=
    hcont_sq.preimage_mem_nhds (isOpen_Ioi.mem_nhds (half_lt_self hpos))
  have hball_mem : Metric.ball (0 : Euc d) R ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hmem hball_mem)
  have hsub_ball : Metric.ball x ε ⊆ Metric.ball (0 : Euc d) R := fun z hz => (hε_sub hz).2
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball x ε)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hle1 : ∫ z in Metric.ball x ε, ((v x) ^ 2 / 2) ≤ ∫ z in Metric.ball x ε, (v z) ^ 2 :=
    setIntegral_mono_on (integrable_const _) (hv_int.mono_set hsub_ball) measurableSet_ball
      fun z hz => le_of_lt (hε_sub hz).1
  have hle2 : ∫ z in Metric.ball x ε, (v z) ^ 2 ≤ ∫ z in Metric.ball (0 : Euc d) R, (v z) ^ 2 :=
    setIntegral_mono_subset_nonneg measurableSet_ball measurableSet_ball hsub_ball
      (fun z => sq_nonneg _) hv_int
  rw [setIntegral_const, Measure.real_def, smul_eq_mul] at hle1
  have hvol_pos : 0 < (volume (Metric.ball x ε)).toReal :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr hε_pos))
      measure_ball_lt_top.ne
  have hprod_pos : 0 < (volume (Metric.ball x ε)).toReal * ((v x) ^ 2 / 2) :=
    mul_pos hvol_pos (half_pos hpos)
  linarith

private lemma ballL2GradAvg_le_ballLinfGrad {d : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    {v : Euc d → ℝ}
    (hv_int : IntegrableOn (fun x => ‖gradVec v x‖ ^ 2) (Metric.ball (0 : Euc d) ρ) volume)
    (hbdd : BddAbove (Set.range fun x : Metric.ball (0 : Euc d) (1 / 2) => ‖gradVec v x.1‖)) :
    ballL2GradAvg ρ v ≤ ballLinfGrad (1 / 2) v := by
  set M : ℝ := ballLinfGrad (1 / 2) v
  have h0_mem : (0 : Euc d) ∈ Metric.ball (0 : Euc d) (1 / 2) :=
    Metric.mem_ball_self (by norm_num)
  have hM_nonneg : 0 ≤ M :=
    le_trans (norm_nonneg _) (le_csSup hbdd ⟨⟨0, h0_mem⟩, rfl⟩)
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Euc d) ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hint_le : (∫ x in Metric.ball (0 : Euc d) ρ, ‖gradVec v x‖ ^ 2) ≤
      (volume (Metric.ball (0 : Euc d) ρ)).toReal * M ^ 2 := by
    have h1 : (∫ x in Metric.ball (0 : Euc d) ρ, ‖gradVec v x‖ ^ 2) ≤
        ∫ x in Metric.ball (0 : Euc d) ρ, M ^ 2 := by
      refine setIntegral_mono_on hv_int (integrable_const _) measurableSet_ball fun x hx => ?_
      have hx_half : x ∈ Metric.ball (0 : Euc d) (1 / 2) := by
        simp only [Metric.mem_ball, dist_zero_right] at hx ⊢
        linarith
      have hle : ‖gradVec v x‖ ≤ M := le_csSup hbdd ⟨⟨x, hx_half⟩, rfl⟩
      nlinarith [norm_nonneg (gradVec v x)]
    simpa [setIntegral_const, Measure.real_def, smul_eq_mul] using h1
  unfold ballL2GradAvg
  have hvol_pos : 0 < (volume (Metric.ball (0 : Euc d) ρ)).toReal := volume_ball_toReal_pos hρ0
  have havg_le : (volume (Metric.ball (0 : Euc d) ρ)).toReal⁻¹ *
      (∫ x in Metric.ball (0 : Euc d) ρ, ‖gradVec v x‖ ^ 2) ≤ M ^ 2 := by
    calc (volume (Metric.ball (0 : Euc d) ρ)).toReal⁻¹ *
          (∫ x in Metric.ball (0 : Euc d) ρ, ‖gradVec v x‖ ^ 2)
        ≤ (volume (Metric.ball (0 : Euc d) ρ)).toReal⁻¹ *
            ((volume (Metric.ball (0 : Euc d) ρ)).toReal * M ^ 2) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hvol_pos.le)
      _ = M ^ 2 := inv_mul_cancel_left₀ hvol_pos.ne' (M ^ 2)
  calc Real.sqrt ((volume (Metric.ball (0 : Euc d) ρ)).toReal⁻¹ *
          (∫ x in Metric.ball (0 : Euc d) ρ, ‖gradVec v x‖ ^ 2))
      ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt havg_le
    _ = M := Real.sqrt_sq hM_nonneg

private lemma contDiffOn_meanSubtractedRescaled {d : ℕ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {u : Euc d → ℝ} {s t : Set (Euc d)}
    (hu : ContDiffOn ℝ ∞ u t) (hmaps : ∀ x ∈ s, R₀ • x ∈ t) :
    ContDiffOn ℝ ∞ (meanSubtractedRescaled R₀ u) s := by
  unfold meanSubtractedRescaled
  have hsmul : ContDiffOn ℝ ∞ (fun x : Euc d => R₀ • x) s :=
    (contDiff_id.const_smul R₀).contDiffOn
  exact contDiffOn_const.mul ((hu.comp hsmul hmaps).sub contDiffOn_const)

/-! ### Main theorem -/

set_option maxHeartbeats 400000 in
/-- General `d ≥ 2` direct-sum lifting: preserves smoothness, symmetry/ellipticity,
`C^∞` limit-periodicity, Bohr modulus upper bound, classical & weak solutions, and both
large-scale `L²` (1.5) and interior Lipschitz (1.6) blow-up estimates. -/
theorem directSum_blowup_lift
    {d : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {A₂ : Euc 2 → Mat 2}
    (hA₂_smooth : IsSmoothMat A₂)
    (hA₂_ell : IsSymmElliptic A₂ (1 - δ) (1 + δ))
    {r R : ℕ → ℝ} {u₂ : ℕ → Euc 2 → ℝ}
    (hrR : ∀ n : ℕ, 1 ≤ r n ∧ r n < R n)
    (hR_top : Tendsto R atTop atTop)
    (hrR_zero : Tendsto (fun n => r n / R n) atTop (𝓝 0))
    (hu₂_sol : ∀ n : ℕ, IsClassicalEllipticSol A₂ (Metric.ball (0 : Euc 2) (R n)) (u₂ n))
    (hu₂_pos : ∀ n : ℕ, 0 < ballL2GradAvg (R n) (u₂ n))
    (hu₂_blowup : Tendsto (fun n => ballL2GradAvg (r n) (u₂ n) / ballL2GradAvg (R n) (u₂ n))
      atTop atTop) :
    let A : Euc d → Mat d := directSumId hd A₂
    IsSmoothMat A ∧
    IsSymmElliptic A (1 - δ) (1 + δ) ∧
    (IsCmLimitPeriodic A₂ → IsCmLimitPeriodic A) ∧
    (∀ R₀ : ℝ, 1 ≤ R₀ → bohrModulus A R₀ ≤ bohrModulus A₂ R₀) ∧
    ∃ (r' R' : ℕ → ℝ) (u : ℕ → Euc d → ℝ),
      (∀ n : ℕ, 1 ≤ r' n ∧ r' n < R' n) ∧
      Tendsto R' atTop atTop ∧
      Tendsto (fun n => r' n / R' n) atTop (𝓝 0) ∧
      (∀ n : ℕ, IsClassicalEllipticSol A (Metric.ball (0 : Euc d) (R' n)) (u n)) ∧
      (∀ n : ℕ, IsWeakEllipticSol A (Metric.ball (0 : Euc d) (R' n)) (u n)) ∧
      (∀ n : ℕ, 0 < ballL2GradAvg (R' n) (u n)) ∧
      Tendsto (fun n => ballL2GradAvg (r' n) (u n) / ballL2GradAvg (R' n) (u n)) atTop atTop ∧
      (∀ n : ℕ,
        let v := meanSubtractedRescaled (R' n) (u n)
        IsClassicalEllipticSol (fun x => A (R' n • x)) (Metric.ball (0 : Euc d) 1) v ∧
        0 < ballL2Norm 1 v ∧
        BddAbove (Set.range fun x : Metric.ball (0 : Euc d) (1 / 2) => ‖gradVec v x.1‖)) ∧
      Tendsto (fun n =>
        let v := meanSubtractedRescaled (R' n) (u n)
        ballLinfGrad (1 / 2) v / ballL2Norm 1 v) atTop atTop := by
  dsimp only
  have hA_smooth : IsSmoothMat (directSumId hd A₂) := directSumId_isSmoothMat hd hA₂_smooth
  refine ⟨hA_smooth,
    directSumId_isSymmElliptic hd hδ0 hA₂_ell,
    directSumId_isCmLimitPeriodic hd,
    fun R₀ hR₀ => directSumId_bohrModulus_le hd hδ0 hδ1 hA₂_ell R₀ hR₀, ?_⟩
  -- Choose tail index `N₀` so `r n / R n < 3 / 16` and `ballL2GradAvg (r n) / ballL2GradAvg (R n) ≥ 1`
  have hev_ratio : ∀ᶠ n in atTop, r n / R n < 3 / 16 :=
    hrR_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 16))
  have hev_blowup : ∀ᶠ n in atTop, 1 ≤ ballL2GradAvg (r n) (u₂ n) / ballL2GradAvg (R n) (u₂ n) :=
    hu₂_blowup.eventually (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_ratio.and hev_blowup)
  let r' : ℕ → ℝ := fun n => Real.sqrt 2 * r (n + N₀)
  let R' : ℕ → ℝ := fun n => (3 / 4) * R (n + N₀)
  let u : ℕ → Euc d → ℝ := fun n y => u₂ (n + N₀) (projTwo hd y)
  have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    have : Real.sqrt 1 ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    simpa using this
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    have h1 : Real.sqrt 2 < Real.sqrt (2 ^ 2) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h1
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hd_pos_nat : 0 < d := lt_of_lt_of_le (by norm_num : 0 < 2) hd
  have hr'_half : ∀ n : ℕ, r' n < R' n / 2 := by
    intro n
    have hn := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
    have hRpos : 0 < R (n + N₀) := lt_trans (by linarith [(hrR (n + N₀)).1]) (hrR (n + N₀)).2
    have hr_lt : r (n + N₀) < (3 / 16) * R (n + N₀) := (div_lt_iff₀ hRpos).mp hn
    have hr_pos : 0 < r (n + N₀) := lt_of_lt_of_le zero_lt_one (hrR (n + N₀)).1
    simp only [r', R']
    nlinarith
  have hr'_R' : ∀ n : ℕ, 1 ≤ r' n ∧ r' n < R' n := by
    intro n
    have h1 : 1 ≤ r' n := by
      simp only [r']
      nlinarith [(hrR (n + N₀)).1]
    have hRpos : 0 < R (n + N₀) := lt_trans (by linarith [(hrR (n + N₀)).1]) (hrR (n + N₀)).2
    have hR'_pos : 0 < R' n := by simp only [R']; linarith
    exact ⟨h1, lt_trans (hr'_half n) (by linarith)⟩
  have hR'_pos : ∀ n : ℕ, 0 < R' n := fun n =>
    lt_of_lt_of_le zero_lt_one (le_trans (hr'_R' n).1 (le_of_lt (hr'_R' n).2))
  have hr'_pos : ∀ n : ℕ, 0 < r' n := fun n => lt_of_lt_of_le zero_lt_one (hr'_R' n).1
  have hR'_lt_R : ∀ n : ℕ, R' n < R (n + N₀) := by
    intro n
    have hRpos : 0 < R (n + N₀) := lt_trans (by linarith [(hrR (n + N₀)).1]) (hrR (n + N₀)).2
    simp only [R']
    linarith
  have hu₂_r_pos : ∀ n : ℕ, 0 < ballL2GradAvg (r (n + N₀)) (u₂ (n + N₀)) := by
    intro n
    have hge1 := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2
    have hpos := hu₂_pos (n + N₀)
    have : ballL2GradAvg (R (n + N₀)) (u₂ (n + N₀)) ≤ ballL2GradAvg (r (n + N₀)) (u₂ (n + N₀)) :=
      (le_div_iff₀ hpos).mp hge1 |> fun h => by simpa using h
    linarith
  -- Smoothness of `u n` on `ball 0 (R (n + N₀))` (strictly containing `closedBall 0 (R' n)`)
  have hu_smooth_big : ∀ n : ℕ, ContDiffOn ℝ ∞ (u n) (Metric.ball (0 : Euc d) (R (n + N₀))) := by
    intro n
    refine (hu₂_sol (n + N₀)).1.comp (projTwoCLM hd).contDiff.contDiffOn fun y hy => ?_
    simp only [Metric.mem_ball, dist_zero_right, projTwoCLM_apply] at hy ⊢
    exact lt_of_le_of_lt (norm_projTwo_le hd y) hy
  have hu_smooth_closed : ∀ n : ℕ, ContDiffOn ℝ ∞ (u n) (Metric.closedBall (0 : Euc d) (R' n)) :=
    fun n => (hu_smooth_big n).mono fun y hy => by
      simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hy ⊢
      exact lt_of_le_of_lt hy (hR'_lt_R n)
  have hu_classical : ∀ n : ℕ,
      IsClassicalEllipticSol (directSumId hd A₂) (Metric.ball (0 : Euc d) (R' n)) (u n) := by
    intro n
    refine ⟨(hu_smooth_closed n).mono Metric.ball_subset_closedBall, fun y hy => ?_⟩
    have hy2 : projTwo hd y ∈ Metric.ball (0 : Euc 2) (R (n + N₀)) := by
      simp only [Metric.mem_ball, dist_zero_right] at hy ⊢
      exact lt_trans (lt_of_le_of_lt (norm_projTwo_le hd y) hy) (hR'_lt_R n)
    rw [divVec_comp_projTwo hd hA₂_smooth Metric.isOpen_ball (hu₂_sol (n + N₀)).1 hy2]
    exact (hu₂_sol (n + N₀)).2 _ hy2
  have hu_grad_cont_closed : ∀ n : ℕ,
      ContinuousOn (gradVec (u n)) (Metric.closedBall (0 : Euc d) (R' n)) := fun n =>
    continuousOn_gradVec_of_contDiffOn Metric.isOpen_ball
      (fun y hy => by
        simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hy ⊢
        exact lt_of_le_of_lt hy (hR'_lt_R n))
      (hu_smooth_big n)
  have hu_l2 : ∀ n : ℕ,
      IntegrableOn (fun y : Euc d => (u n y) ^ 2 + ‖gradVec (u n) y‖ ^ 2)
        (Metric.ball (0 : Euc d) (R' n)) volume := by
    intro n
    have hcont : ContinuousOn (fun y : Euc d => (u n y) ^ 2 + ‖gradVec (u n) y‖ ^ 2)
        (Metric.closedBall (0 : Euc d) (R' n)) :=
      ((hu_smooth_closed n).continuousOn.pow 2).add ((hu_grad_cont_closed n).norm.pow 2)
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 (R' n))).mono_set
      Metric.ball_subset_closedBall
  have hu_grad_sq_int : ∀ n : ℕ,
      IntegrableOn (fun y : Euc d => ‖gradVec (u n) y‖ ^ 2)
        (Metric.ball (0 : Euc d) (R' n)) volume := by
    intro n
    exact (((hu_grad_cont_closed n).norm.pow 2).integrableOn_compact
      (isCompact_closedBall 0 (R' n))).mono_set Metric.ball_subset_closedBall
  have hu_weak : ∀ n : ℕ,
      IsWeakEllipticSol (directSumId hd A₂) (Metric.ball (0 : Euc d) (R' n)) (u n) :=
    fun n => classical_to_weak_elliptic_sol (hR'_pos n) hA_smooth (hu_classical n) (hu_l2 n)
  -- Haar-splitting comparison of `d`-dimensional and `2`-dimensional `L²` gradient averages
  obtain ⟨c_haar, hc_pos, hmap_split⟩ := exists_pos_map_splitMeasEquiv hd
  set V_d : ℝ := (volume (Metric.ball (0 : Euc d) 1)).toReal
  set V_2 : ℝ := (volume (Metric.ball (0 : Euc 2) 1)).toReal
  have hVd_pos : 0 < V_d := volume_ball_toReal_pos (d := d) one_pos
  have hV2_pos : 0 < V_2 := volume_ball_toReal_pos (d := 2) one_pos
  -- Upper bound on `ballL2GradAvg (R' n) (u n)`
  set C_up : ℝ := Real.sqrt (c_haar * (2 : ℝ) ^ (d - 2) * (16 / 9) * (V_2 / V_d))
  have hCup_pos : 0 < C_up := Real.sqrt_pos.mpr (by positivity)
  have h_up : ∀ n : ℕ,
      ballL2GradAvg (R' n) (u n) ≤ C_up * ballL2GradAvg (R (n + N₀)) (u₂ (n + N₀)) := by
    intro n
    have hRpos : 0 < R (n + N₀) := lt_trans (by linarith [(hrR (n + N₀)).1]) (hrR (n + N₀)).2
    have hu₂_int : IntegrableOn (fun x => ‖gradVec (u₂ (n + N₀)) x‖ ^ 2)
        (Metric.ball (0 : Euc 2) (R (n + N₀))) volume := by
      by_contra hnot
      have h0 : (∫ x in Metric.ball (0 : Euc 2) (R (n + N₀)), ‖gradVec (u₂ (n + N₀)) x‖ ^ 2) = 0 :=
        integral_undef hnot
      have havg0 : ballL2GradAvg (R (n + N₀)) (u₂ (n + N₀)) = 0 := by
        simp [ballL2GradAvg, h0]
      exact (hu₂_pos (n + N₀)).ne' havg0
    have hsub : Metric.ball (0 : Euc d) (R' n) ⊆
        splitMeasEquiv hd ⁻¹' (Metric.ball (0 : Euc 2) (R (n + N₀)) ×ˢ restCube d (R' n)) := by
      intro y hy
      simp only [Metric.mem_ball, dist_zero_right] at hy
      refine ⟨?_, ?_⟩
      · change projTwo hd y ∈ Metric.ball (0 : Euc 2) (R (n + N₀))
        simp only [Metric.mem_ball, dist_zero_right]
        exact lt_trans (lt_of_le_of_lt (norm_projTwo_le hd y) hy) (hR'_lt_R n)
      · intro i _
        change y i.1 ∈ Set.Ioo (-(R' n)) (R' n)
        have hcoord : |y i.1| ≤ ‖y‖ := by
          have hsq : (y i.1) ^ 2 ≤ ‖y‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            have hmem := Finset.single_le_sum (f := fun j : Fin d => ‖y j‖ ^ 2)
              (fun j _ => sq_nonneg _) (Finset.mem_univ i.1)
            simpa [Real.norm_eq_abs, sq_abs] using hmem
          nlinarith [abs_nonneg (y i.1), norm_nonneg y, sq_abs (y i.1)]
        have habs : |y i.1| < R' n := lt_of_le_of_lt hcoord hy
        exact abs_lt.mp habs
    have hgrad_eq : (∫ y in Metric.ball (0 : Euc d) (R' n), ‖gradVec (u n) y‖ ^ 2) =
        ∫ y in Metric.ball (0 : Euc d) (R' n), ‖gradVec (u₂ (n + N₀)) (projTwo hd y)‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
      have hy2 : projTwo hd y ∈ Metric.ball (0 : Euc 2) (R (n + N₀)) := by
        simp only [Metric.mem_ball, dist_zero_right] at hy ⊢
        exact lt_trans (lt_of_le_of_lt (norm_projTwo_le hd y) hy) (hR'_lt_R n)
      show ‖gradVec (fun z => u₂ (n + N₀) (projTwo hd z)) y‖ ^ 2 =
        ‖gradVec (u₂ (n + N₀)) (projTwo hd y)‖ ^ 2
      rw [gradVec_comp_projTwo hd Metric.isOpen_ball (hu₂_sol (n + N₀)).1 hy2, norm_embedTwo]
    have hpre_int := integrableOn_preimage_split_prod hd hmap_split measurableSet_ball
      (measurableSet_restCube d (R' n)) (volume_restCube_lt_top hd (hR'_pos n)) hu₂_int
    have hpre_meas : MeasurableSet (splitMeasEquiv hd ⁻¹'
        (Metric.ball (0 : Euc 2) (R (n + N₀)) ×ˢ restCube d (R' n))) :=
      (measurableSet_ball.prod (measurableSet_restCube d (R' n))).preimage
        (splitMeasEquiv hd).measurable
    have hint_le : (∫ y in Metric.ball (0 : Euc d) (R' n), ‖gradVec (u n) y‖ ^ 2) ≤
        c_haar * (2 * R' n) ^ (d - 2) *
          (∫ x in Metric.ball (0 : Euc 2) (R (n + N₀)), ‖gradVec (u₂ (n + N₀)) x‖ ^ 2) := by
      rw [hgrad_eq]
      calc (∫ y in Metric.ball (0 : Euc d) (R' n), ‖gradVec (u₂ (n + N₀)) (projTwo hd y)‖ ^ 2)
          ≤ ∫ y in splitMeasEquiv hd ⁻¹'
              (Metric.ball (0 : Euc 2) (R (n + N₀)) ×ˢ restCube d (R' n)),
              ‖gradVec (u₂ (n + N₀)) (projTwo hd y)‖ ^ 2 :=
            setIntegral_mono_subset_nonneg measurableSet_ball hpre_meas hsub
              (fun _ => sq_nonneg _) hpre_int
        _ = c_haar * (volume (restCube d (R' n))).toReal *
              (∫ x in Metric.ball (0 : Euc 2) (R (n + N₀)), ‖gradVec (u₂ (n + N₀)) x‖ ^ 2) :=
            setIntegral_preimage_split_prod hd hc_pos hmap_split measurableSet_ball
              (measurableSet_restCube d (R' n)) (fun x => ‖gradVec (u₂ (n + N₀)) x‖ ^ 2)
        _ = c_haar * (2 * R' n) ^ (d - 2) *
              (∫ x in Metric.ball (0 : Euc 2) (R (n + N₀)), ‖gradVec (u₂ (n + N₀)) x‖ ^ 2) := by
            rw [volume_restCube_toReal hd (hR'_pos n)]
    have havg_sq : (volume (Metric.ball (0 : Euc d) (R' n))).toReal⁻¹ *
        (∫ y in Metric.ball (0 : Euc d) (R' n), ‖gradVec (u n) y‖ ^ 2) ≤
        (c_haar * (2 : ℝ) ^ (d - 2) * (16 / 9) * (V_2 / V_d)) *
        ((volume (Metric.ball (0 : Euc 2) (R (n + N₀)))).toReal⁻¹ *
          (∫ x in Metric.ball (0 : Euc 2) (R (n + N₀)), ‖gradVec (u₂ (n + N₀)) x‖ ^ 2)) := by
      have hvol_d : (volume (Metric.ball (0 : Euc d) (R' n))).toReal = (R' n) ^ d * V_d :=
        volume_ball_toReal hd_pos_nat (hR'_pos n)
      have hvol_2 : (volume (Metric.ball (0 : Euc 2) (R (n + N₀)))).toReal = (R (n + N₀)) ^ 2 * V_2 :=
        volume_ball_toReal (by norm_num : 0 < 2) hRpos
      have hmul := mul_le_mul_of_nonneg_left hint_le
        (inv_nonneg.mpr (volume_ball_toReal_pos (d := d) (hR'_pos n)).le)
      refine hmul.trans (le_of_eq ?_)
      rw [hvol_d, hvol_2]
      have hpow : (R' n) ^ d = (R' n) ^ (d - 2) * (R' n) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hd]
      have h2R : (2 * R' n) ^ (d - 2) = 2 ^ (d - 2) * (R' n) ^ (d - 2) := mul_pow _ _ _
      rw [hpow, h2R]
      have hR'_eq : R' n = (3 / 4) * R (n + N₀) := rfl
      have hR'ne : R' n ≠ 0 := (hR'_pos n).ne'
      have hRne : R (n + N₀) ≠ 0 := hRpos.ne'
      field_simp [hR'ne, pow_ne_zero (d - 2) hR'ne, hRne, hVd_pos.ne', hV2_pos.ne']
      rw [hR'_eq]
      ring
    unfold ballL2GradAvg
    calc Real.sqrt ((volume (Metric.ball (0 : Euc d) (R' n))).toReal⁻¹ *
            (∫ y in Metric.ball (0 : Euc d) (R' n), ‖gradVec (u n) y‖ ^ 2))
        ≤ Real.sqrt ((c_haar * (2 : ℝ) ^ (d - 2) * (16 / 9) * (V_2 / V_d)) *
            ((volume (Metric.ball (0 : Euc 2) (R (n + N₀)))).toReal⁻¹ *
              (∫ x in Metric.ball (0 : Euc 2) (R (n + N₀)), ‖gradVec (u₂ (n + N₀)) x‖ ^ 2))) :=
          Real.sqrt_le_sqrt havg_sq
      _ = C_up * Real.sqrt ((volume (Metric.ball (0 : Euc 2) (R (n + N₀)))).toReal⁻¹ *
            (∫ x in Metric.ball (0 : Euc 2) (R (n + N₀)), ‖gradVec (u₂ (n + N₀)) x‖ ^ 2)) :=
          Real.sqrt_mul (by positivity) _
  -- Lower bound on `ballL2GradAvg (r' n) (u n)`
  set C_lo : ℝ := Real.sqrt (c_haar * (2 / (d : ℝ)) ^ (d - 2) * (V_2 / (V_d * (Real.sqrt 2) ^ d)))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hd)
  have hClo_pos : 0 < C_lo := Real.sqrt_pos.mpr (by positivity)
  have h_lo : ∀ n : ℕ,
      C_lo * ballL2GradAvg (r (n + N₀)) (u₂ (n + N₀)) ≤ ballL2GradAvg (r' n) (u n) := by
    intro n
    have hr_pos : 0 < r (n + N₀) := lt_of_lt_of_le zero_lt_one (hrR (n + N₀)).1
    have ha_pos : 0 < r (n + N₀) / (d : ℝ) := div_pos hr_pos hd_pos
    have hsub : splitMeasEquiv hd ⁻¹'
        (Metric.ball (0 : Euc 2) (r (n + N₀)) ×ˢ restCube d (r (n + N₀) / (d : ℝ))) ⊆
        Metric.ball (0 : Euc d) (r' n) := by
      intro y hy
      rcases hy with ⟨hy2, hyrest⟩
      change projTwo hd y ∈ Metric.ball (0 : Euc 2) (r (n + N₀)) at hy2
      simp only [Metric.mem_ball, dist_zero_right] at hy2 ⊢
      have hsq : ‖y‖ ^ 2 < (r' n) ^ 2 := by
        rw [norm_sq_eq_projTwo_add_rest hd y]
        have h1 : ‖projTwo hd y‖ ^ 2 < (r (n + N₀)) ^ 2 := by
          nlinarith [norm_nonneg (projTwo hd y)]
        have h2 : (∑ i : Fin d, if i.val < 2 then 0 else (y i) ^ 2) ≤ (r (n + N₀)) ^ 2 := by
          have hterm : ∀ i : Fin d, (if i.val < 2 then 0 else (y i) ^ 2) ≤
              (r (n + N₀) / (d : ℝ)) ^ 2 := by
            intro i
            by_cases hi : i.val < 2
            · simp only [if_pos hi]; positivity
            · simp only [if_neg hi]
              have hmem : y i ∈ Set.Ioo (-(r (n + N₀) / (d : ℝ))) (r (n + N₀) / (d : ℝ)) :=
                hyrest ⟨i, hi⟩ (Set.mem_univ _)
              have habs : |y i| < r (n + N₀) / (d : ℝ) := abs_lt.mpr hmem
              nlinarith [abs_nonneg (y i), sq_abs (y i)]
          calc (∑ i : Fin d, if i.val < 2 then 0 else (y i) ^ 2)
              ≤ ∑ _i : Fin d, (r (n + N₀) / (d : ℝ)) ^ 2 :=
                Finset.sum_le_sum fun i _ => hterm i
            _ = (d : ℝ) * (r (n + N₀) / (d : ℝ)) ^ 2 := by
                simp [Finset.sum_const, Finset.card_univ]
            _ = (r (n + N₀)) ^ 2 / (d : ℝ) := by
                field_simp [hd_pos.ne']
            _ ≤ (r (n + N₀)) ^ 2 := by
                have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
                  exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hd)
                exact div_le_self (sq_nonneg _) hd1
        have hr'sq : (r' n) ^ 2 = 2 * (r (n + N₀)) ^ 2 := by
          simp only [r', mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      nlinarith [norm_nonneg y, hr'_pos n]
    have hgrad_eq : (∫ y in Metric.ball (0 : Euc d) (r' n), ‖gradVec (u n) y‖ ^ 2) =
        ∫ y in Metric.ball (0 : Euc d) (r' n), ‖gradVec (u₂ (n + N₀)) (projTwo hd y)‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
      have hy2 : projTwo hd y ∈ Metric.ball (0 : Euc 2) (R (n + N₀)) := by
        simp only [Metric.mem_ball, dist_zero_right] at hy ⊢
        exact lt_trans (lt_of_le_of_lt (norm_projTwo_le hd y) hy)
          (lt_trans (hr'_R' n).2 (hR'_lt_R n))
      show ‖gradVec (fun z => u₂ (n + N₀) (projTwo hd z)) y‖ ^ 2 =
        ‖gradVec (u₂ (n + N₀)) (projTwo hd y)‖ ^ 2
      rw [gradVec_comp_projTwo hd Metric.isOpen_ball (hu₂_sol (n + N₀)).1 hy2, norm_embedTwo]
    have hint_r' : IntegrableOn (fun y : Euc d => ‖gradVec (u₂ (n + N₀)) (projTwo hd y)‖ ^ 2)
        (Metric.ball (0 : Euc d) (r' n)) volume := by
      have hsub_R' : Metric.ball (0 : Euc d) (r' n) ⊆ Metric.ball (0 : Euc d) (R' n) :=
        Metric.ball_subset_ball (le_of_lt (hr'_R' n).2)
      have h1 := (hu_grad_sq_int n).mono_set hsub_R'
      refine h1.congr_fun (fun y hy => ?_) measurableSet_ball
      have hy2 : projTwo hd y ∈ Metric.ball (0 : Euc 2) (R (n + N₀)) := by
        simp only [Metric.mem_ball, dist_zero_right] at hy ⊢
        exact lt_trans (lt_of_le_of_lt (norm_projTwo_le hd y) hy)
          (lt_trans (hr'_R' n).2 (hR'_lt_R n))
      show ‖gradVec (fun z => u₂ (n + N₀) (projTwo hd z)) y‖ ^ 2 =
        ‖gradVec (u₂ (n + N₀)) (projTwo hd y)‖ ^ 2
      rw [gradVec_comp_projTwo hd Metric.isOpen_ball (hu₂_sol (n + N₀)).1 hy2, norm_embedTwo]
    have hpre_meas : MeasurableSet (splitMeasEquiv hd ⁻¹'
        (Metric.ball (0 : Euc 2) (r (n + N₀)) ×ˢ restCube d (r (n + N₀) / (d : ℝ)))) :=
      (measurableSet_ball.prod (measurableSet_restCube d _)).preimage
        (splitMeasEquiv hd).measurable
    have hint_ge : c_haar * (2 * (r (n + N₀) / (d : ℝ))) ^ (d - 2) *
        (∫ x in Metric.ball (0 : Euc 2) (r (n + N₀)), ‖gradVec (u₂ (n + N₀)) x‖ ^ 2) ≤
        ∫ y in Metric.ball (0 : Euc d) (r' n), ‖gradVec (u n) y‖ ^ 2 := by
      rw [hgrad_eq]
      calc c_haar * (2 * (r (n + N₀) / (d : ℝ))) ^ (d - 2) *
            (∫ x in Metric.ball (0 : Euc 2) (r (n + N₀)), ‖gradVec (u₂ (n + N₀)) x‖ ^ 2)
          = c_haar * (volume (restCube d (r (n + N₀) / (d : ℝ)))).toReal *
              (∫ x in Metric.ball (0 : Euc 2) (r (n + N₀)), ‖gradVec (u₂ (n + N₀)) x‖ ^ 2) := by
            rw [volume_restCube_toReal hd ha_pos]
        _ = ∫ y in splitMeasEquiv hd ⁻¹'
              (Metric.ball (0 : Euc 2) (r (n + N₀)) ×ˢ restCube d (r (n + N₀) / (d : ℝ))),
              ‖gradVec (u₂ (n + N₀)) (projTwo hd y)‖ ^ 2 :=
            (setIntegral_preimage_split_prod hd hc_pos hmap_split measurableSet_ball
              (measurableSet_restCube d _) _).symm
        _ ≤ ∫ y in Metric.ball (0 : Euc d) (r' n),
              ‖gradVec (u₂ (n + N₀)) (projTwo hd y)‖ ^ 2 :=
            setIntegral_mono_subset_nonneg hpre_meas measurableSet_ball hsub
              (fun _ => sq_nonneg _) hint_r'
    have havg_sq : (c_haar * (2 / (d : ℝ)) ^ (d - 2) * (V_2 / (V_d * (Real.sqrt 2) ^ d))) *
        ((volume (Metric.ball (0 : Euc 2) (r (n + N₀)))).toReal⁻¹ *
          (∫ x in Metric.ball (0 : Euc 2) (r (n + N₀)), ‖gradVec (u₂ (n + N₀)) x‖ ^ 2)) ≤
        (volume (Metric.ball (0 : Euc d) (r' n))).toReal⁻¹ *
          (∫ y in Metric.ball (0 : Euc d) (r' n), ‖gradVec (u n) y‖ ^ 2) := by
      have hvol_d : (volume (Metric.ball (0 : Euc d) (r' n))).toReal = (r' n) ^ d * V_d :=
        volume_ball_toReal hd_pos_nat (hr'_pos n)
      have hvol_2 : (volume (Metric.ball (0 : Euc 2) (r (n + N₀)))).toReal = (r (n + N₀)) ^ 2 * V_2 :=
        volume_ball_toReal (by norm_num : 0 < 2) hr_pos
      have hmul := mul_le_mul_of_nonneg_left hint_ge
        (inv_nonneg.mpr (volume_ball_toReal_pos (d := d) (hr'_pos n)).le)
      refine le_trans (le_of_eq ?_) hmul
      rw [hvol_d, hvol_2]
      have hpow : (r (n + N₀)) ^ d = (r (n + N₀)) ^ (d - 2) * (r (n + N₀)) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hd]
      have hr'_pow : (r' n) ^ d = (Real.sqrt 2) ^ d * (r (n + N₀)) ^ d := by
        simp only [r', mul_pow]
      have h2r : (2 * (r (n + N₀) / (d : ℝ))) ^ (d - 2) =
          (2 / (d : ℝ)) ^ (d - 2) * (r (n + N₀)) ^ (d - 2) := by
        rw [← mul_pow]
        congr 1
        ring
      rw [hr'_pow, hpow, h2r]
      have hr_ne : r (n + N₀) ≠ 0 := hr_pos.ne'
      have hs2_ne : (Real.sqrt 2) ^ d ≠ 0 := (pow_pos hsqrt2_pos d).ne'
      field_simp [hr_ne, pow_ne_zero (d - 2) hr_ne, hs2_ne, hVd_pos.ne', hV2_pos.ne', hd_pos.ne']
    unfold ballL2GradAvg
    calc C_lo * Real.sqrt ((volume (Metric.ball (0 : Euc 2) (r (n + N₀)))).toReal⁻¹ *
            (∫ x in Metric.ball (0 : Euc 2) (r (n + N₀)), ‖gradVec (u₂ (n + N₀)) x‖ ^ 2))
        = Real.sqrt ((c_haar * (2 / (d : ℝ)) ^ (d - 2) * (V_2 / (V_d * (Real.sqrt 2) ^ d))) *
            ((volume (Metric.ball (0 : Euc 2) (r (n + N₀)))).toReal⁻¹ *
              (∫ x in Metric.ball (0 : Euc 2) (r (n + N₀)), ‖gradVec (u₂ (n + N₀)) x‖ ^ 2))) :=
          (Real.sqrt_mul (by positivity) _).symm
      _ ≤ Real.sqrt ((volume (Metric.ball (0 : Euc d) (r' n))).toReal⁻¹ *
            (∫ y in Metric.ball (0 : Euc d) (r' n), ‖gradVec (u n) y‖ ^ 2)) :=
          Real.sqrt_le_sqrt havg_sq
  -- Positivity of `ballL2GradAvg (R' n) (u n)`
  have hu_pos : ∀ n : ℕ, 0 < ballL2GradAvg (R' n) (u n) := by
    intro n
    have hr'_avg_pos : 0 < ballL2GradAvg (r' n) (u n) :=
      lt_of_lt_of_le (mul_pos hClo_pos (hu₂_r_pos n)) (h_lo n)
    have hr'_int_pos : 0 < ∫ y in Metric.ball (0 : Euc d) (r' n), ‖gradVec (u n) y‖ ^ 2 := by
      unfold ballL2GradAvg at hr'_avg_pos
      have hprod_pos : 0 < (volume (Metric.ball (0 : Euc d) (r' n))).toReal⁻¹ *
          (∫ y in Metric.ball (0 : Euc d) (r' n), ‖gradVec (u n) y‖ ^ 2) :=
        Real.sqrt_pos.mp hr'_avg_pos
      exact pos_of_mul_pos_right hprod_pos
        (inv_nonneg.mpr (volume_ball_toReal_pos (d := d) (hr'_pos n)).le)
    have hR'_int_pos : 0 < ∫ y in Metric.ball (0 : Euc d) (R' n), ‖gradVec (u n) y‖ ^ 2 :=
      lt_of_lt_of_le hr'_int_pos
        (setIntegral_mono_subset_nonneg measurableSet_ball measurableSet_ball
          (Metric.ball_subset_ball (le_of_lt (hr'_R' n).2)) (fun _ => sq_nonneg _)
          (hu_grad_sq_int n))
    unfold ballL2GradAvg
    exact Real.sqrt_pos.mpr (mul_pos (inv_pos.mpr (volume_ball_toReal_pos (d := d) (hR'_pos n)))
      hR'_int_pos)
  -- Large-scale `L²` blow-up in `ℝ^d`
  have hu_blowup :
      Tendsto (fun n => ballL2GradAvg (r' n) (u n) / ballL2GradAvg (R' n) (u n)) atTop atTop := by
    have hshift : Tendsto (fun n =>
        (C_lo / C_up) * (ballL2GradAvg (r (n + N₀)) (u₂ (n + N₀)) /
          ballL2GradAvg (R (n + N₀)) (u₂ (n + N₀)))) atTop atTop :=
      (hu₂_blowup.comp (tendsto_add_atTop_nat N₀)).const_mul_atTop (div_pos hClo_pos hCup_pos)
    refine tendsto_atTop_mono (fun n => ?_) hshift
    have h1 := h_lo n
    have h2 := h_up n
    have hden1 : 0 < C_up * ballL2GradAvg (R (n + N₀)) (u₂ (n + N₀)) :=
      mul_pos hCup_pos (hu₂_pos (n + N₀))
    have hden2 : 0 < ballL2GradAvg (R' n) (u n) := hu_pos n
    have hrew : (C_lo / C_up) * (ballL2GradAvg (r (n + N₀)) (u₂ (n + N₀)) /
        ballL2GradAvg (R (n + N₀)) (u₂ (n + N₀))) =
        (C_lo * ballL2GradAvg (r (n + N₀)) (u₂ (n + N₀))) /
        (C_up * ballL2GradAvg (R (n + N₀)) (u₂ (n + N₀))) := by ring
    rw [hrew, div_le_div_iff₀ hden1 hden2]
    exact mul_le_mul h1 h2 hden2.le ((mul_nonneg hClo_pos.le (Real.sqrt_nonneg _)).trans h1)
  -- Properties of the mean-subtracted rescaled solutions `v n`
  have hv_smooth_closed : ∀ n : ℕ,
      ContDiffOn ℝ ∞ (meanSubtractedRescaled (R' n) (u n)) (Metric.closedBall (0 : Euc d) 1) :=
    fun n => contDiffOn_meanSubtractedRescaled (hR'_pos n) (hu_smooth_closed n) fun x hx => by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hR'_pos n)] at hx ⊢
      nlinarith only [hx, hR'_pos n]
  have hv_smooth_big : ∀ n : ℕ,
      ContDiffOn ℝ ∞ (meanSubtractedRescaled (R' n) (u n))
        (Metric.ball (0 : Euc d) (R (n + N₀) / R' n)) :=
    fun n => contDiffOn_meanSubtractedRescaled (hR'_pos n) (hu_smooth_big n) fun x hx => by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hR'_pos n)] at hx ⊢
      have hlt := (lt_div_iff₀ (hR'_pos n)).mp hx
      linarith only [hlt]
  have hv_bdd : ∀ n : ℕ,
      BddAbove (Set.range fun x : Metric.ball (0 : Euc d) (1 / 2) =>
        ‖gradVec (meanSubtractedRescaled (R' n) (u n)) x.1‖) := by
    intro n
    have hgt : (1 : ℝ) < R (n + N₀) / R' n := (one_lt_div (hR'_pos n)).mpr (hR'_lt_R n)
    have hgrad_cont : ContinuousOn (gradVec (meanSubtractedRescaled (R' n) (u n)))
        (Metric.closedBall (0 : Euc d) (1 / 2)) :=
      continuousOn_gradVec_of_contDiffOn Metric.isOpen_ball
        (fun x hx => by
          simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hx ⊢
          linarith only [hx, hgt])
        (hv_smooth_big n)
    have hcomp_bdd : BddAbove ((fun x => ‖gradVec (meanSubtractedRescaled (R' n) (u n)) x‖) ''
        Metric.closedBall (0 : Euc d) (1 / 2)) :=
      (isCompact_closedBall (0 : Euc d) (1 / 2)).bddAbove_image hgrad_cont.norm
    refine hcomp_bdd.mono ?_
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact ⟨x, Metric.ball_subset_closedBall hx, rfl⟩
  have hv_l2_pos : ∀ n : ℕ, 0 < ballL2Norm 1 (meanSubtractedRescaled (R' n) (u n)) := by
    intro n
    set v := meanSubtractedRescaled (R' n) (u n)
    have hv_int : IntegrableOn (fun x => (v x) ^ 2) (Metric.ball (0 : Euc d) 1) volume :=
      (((hv_smooth_closed n).continuousOn.pow 2).integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
    unfold ballL2Norm
    refine Real.sqrt_pos.mpr ?_
    have hnonneg : 0 ≤ ∫ x in Metric.ball (0 : Euc d) 1, (v x) ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
    by_contra hnot
    have hzero : (∫ x in Metric.ball (0 : Euc d) 1, (v x) ^ 2) = 0 :=
      le_antisymm (not_lt.mp hnot) hnonneg
    have hv_zero : ∀ x ∈ Metric.ball (0 : Euc d) 1, v x = 0 :=
      eq_zero_on_ball_of_setIntegral_sq_eq_zero
        ((hv_smooth_closed n).continuousOn.mono Metric.ball_subset_closedBall) hv_int hzero
    have hgrad_zero : ∀ x ∈ Metric.ball (0 : Euc d) 1, gradVec v x = 0 := by
      intro x hx
      have heq : v =ᶠ[𝓝 x] fun _ : Euc d => (0 : ℝ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Metric.ball (0 : Euc d) 1, Metric.isOpen_ball.mem_nhds hx, hv_zero⟩
      ext i
      simp [gradVec, heq.fderiv_eq]
    have havg0 : ballL2GradAvg 1 v = 0 := by
      unfold ballL2GradAvg
      have hint0 : (∫ x in Metric.ball (0 : Euc d) 1, ‖gradVec v x‖ ^ 2) = 0 := by
        have hcongr : (∫ x in Metric.ball (0 : Euc d) 1, ‖gradVec v x‖ ^ 2) =
            ∫ _x in Metric.ball (0 : Euc d) 1, (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_ball fun x hx => by simp [hgrad_zero x hx]
        rw [hcongr, integral_zero]
      rw [hint0, mul_zero, Real.sqrt_zero]
    have havg_eq : ballL2GradAvg 1 v = ballL2GradAvg (R' n) (u n) := by
      simpa using ballL2GradAvg_meanSubtractedRescaled hd_pos_nat (hR'_pos n) (hR'_lt_R n)
        one_pos le_rfl (hu_smooth_big n)
    linarith [hu_pos n]
  have hv_props : ∀ n : ℕ,
      let v := meanSubtractedRescaled (R' n) (u n)
      IsClassicalEllipticSol (fun x => directSumId hd A₂ (R' n • x)) (Metric.ball (0 : Euc d) 1) v ∧
      0 < ballL2Norm 1 v ∧
      BddAbove (Set.range fun x : Metric.ball (0 : Euc d) (1 / 2) => ‖gradVec v x.1‖) := by
    intro n
    dsimp only
    refine ⟨⟨(hv_smooth_closed n).mono Metric.ball_subset_closedBall, fun x hx => ?_⟩,
      hv_l2_pos n, hv_bdd n⟩
    rw [divVec_meanSubtractedRescaled (hR'_pos n) (hR'_lt_R n) hA_smooth (hu_smooth_big n) hx]
    have hx_R' : R' n • x ∈ Metric.ball (0 : Euc d) (R' n) := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hR'_pos n)] at hx ⊢
      nlinarith only [hx, hR'_pos n]
    rw [(hu_classical n).2 _ hx_R', mul_zero]
  -- Interior Lipschitz blow-up via Poincaré on `B_1(0)` and `L^∞ ≥ L²` average on `B_{r'/R'}(0)`
  obtain ⟨C_P, hCP_pos, hPoinc⟩ := poincare_ball_mean_zero d hd
  have hv_blowup : Tendsto (fun n =>
      let v := meanSubtractedRescaled (R' n) (u n)
      ballLinfGrad (1 / 2) v / ballL2Norm 1 v) atTop atTop := by
    have hconst_pos : 0 < (C_P * Real.sqrt V_d)⁻¹ :=
      inv_pos.mpr (mul_pos hCP_pos (Real.sqrt_pos.mpr hVd_pos))
    have hscaled : Tendsto (fun n =>
        (C_P * Real.sqrt V_d)⁻¹ *
          (ballL2GradAvg (r' n) (u n) / ballL2GradAvg (R' n) (u n))) atTop atTop :=
      hu_blowup.const_mul_atTop hconst_pos
    refine tendsto_atTop_mono (fun n => ?_) hscaled
    dsimp only
    set v := meanSubtractedRescaled (R' n) (u n)
    have hv_mean : (∫ x in Metric.ball (0 : Euc d) 1, v x) = 0 :=
      mean_meanSubtractedRescaled hd_pos_nat (hR'_pos n) (hu_smooth_closed n).continuousOn
    have hp := hPoinc 1 one_pos v (hv_smooth_closed n) hv_mean
    have hnorm_le : ballL2Norm 1 v ≤ (C_P * Real.sqrt V_d) * ballL2GradAvg (R' n) (u n) := by
      have havg1 : ballL2GradAvg 1 v = ballL2GradAvg (R' n) (u n) := by
        simpa using ballL2GradAvg_meanSubtractedRescaled hd_pos_nat (hR'_pos n) (hR'_lt_R n)
          one_pos le_rfl (hu_smooth_big n)
      rw [havg1, mul_one, Real.sqrt_mul (inv_nonneg.mpr hVd_pos.le), Real.sqrt_inv] at hp
      change (Real.sqrt V_d)⁻¹ * ballL2Norm 1 v ≤ C_P * ballL2GradAvg (R' n) (u n) at hp
      have hmul := mul_le_mul_of_nonneg_left hp (Real.sqrt_pos.mpr hVd_pos).le
      rw [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hVd_pos).ne'] at hmul
      linarith [show Real.sqrt V_d * (C_P * ballL2GradAvg (R' n) (u n)) =
        (C_P * Real.sqrt V_d) * ballL2GradAvg (R' n) (u n) by ring]
    have hρ_pos : 0 < r' n / R' n := div_pos (hr'_pos n) (hR'_pos n)
    have hρ_lt_half : r' n / R' n < 1 / 2 := (div_lt_iff₀ (hR'_pos n)).mpr (by linarith [hr'_half n])
    have hv_grad_int : IntegrableOn (fun x => ‖gradVec v x‖ ^ 2)
        (Metric.ball (0 : Euc d) (r' n / R' n)) volume := by
      have hgt : (1 : ℝ) < R (n + N₀) / R' n := (one_lt_div (hR'_pos n)).mpr (hR'_lt_R n)
      have hgc : ContinuousOn (gradVec v) (Metric.closedBall (0 : Euc d) (r' n / R' n)) :=
        continuousOn_gradVec_of_contDiffOn Metric.isOpen_ball
          (fun x hx => by
            simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hx ⊢
            linarith only [hx, hρ_lt_half, hgt])
          (hv_smooth_big n)
      exact ((hgc.norm.pow 2).integrableOn_compact
        (isCompact_closedBall 0 (r' n / R' n))).mono_set Metric.ball_subset_closedBall
    have hlinf_ge : ballL2GradAvg (r' n) (u n) ≤ ballLinfGrad (1 / 2) v := by
      have havg_ρ : ballL2GradAvg (r' n / R' n) v = ballL2GradAvg (r' n) (u n) := by
        have h := ballL2GradAvg_meanSubtractedRescaled hd_pos_nat (hR'_pos n) (hR'_lt_R n) hρ_pos
          (by linarith) (hu_smooth_big n)
        rwa [mul_div_cancel₀ _ (hR'_pos n).ne'] at h
      rw [← havg_ρ]
      exact ballL2GradAvg_le_ballLinfGrad hρ_pos hρ_lt_half.le hv_grad_int (hv_bdd n)
    have hden1 : 0 < (C_P * Real.sqrt V_d) * ballL2GradAvg (R' n) (u n) :=
      mul_pos (mul_pos hCP_pos (Real.sqrt_pos.mpr hVd_pos)) (hu_pos n)
    have hden2 : 0 < ballL2Norm 1 v := hv_l2_pos n
    have hrew : (C_P * Real.sqrt V_d)⁻¹ *
        (ballL2GradAvg (r' n) (u n) / ballL2GradAvg (R' n) (u n)) =
        ballL2GradAvg (r' n) (u n) / ((C_P * Real.sqrt V_d) * ballL2GradAvg (R' n) (u n)) := by
      field_simp [(mul_pos hCP_pos (Real.sqrt_pos.mpr hVd_pos)).ne', (hu_pos n).ne']
    rw [hrew, div_le_div_iff₀ hden1 hden2]
    exact mul_le_mul hlinf_ge hnorm_le hden2.le ((Real.sqrt_nonneg _).trans hlinf_ge)
  refine ⟨r', R', u, hr'_R', ?_, ?_, hu_classical, hu_weak, hu_pos, hu_blowup, hv_props, hv_blowup⟩
  · exact (hR_top.comp (tendsto_add_atTop_nat N₀)).const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 4)
  · have hrew : (fun n => r' n / R' n) =
        fun n => (Real.sqrt 2 / (3 / 4)) * (r (n + N₀) / R (n + N₀)) := by
      funext n
      simp only [r', R']
      ring
    rw [hrew]
    simpa using (hrR_zero.comp (tendsto_add_atTop_nat N₀)).const_mul (Real.sqrt 2 / (3 / 4))

end AlmostPeriodicLipschitzFailure
