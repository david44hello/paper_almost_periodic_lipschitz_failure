module
-- Copyright (C) the author 2026--now. See LICENSE.

public import AlmostPeriodicLipschitzFailure.Defs.Basic
public import AlmostPeriodicLipschitzFailure.Proofs.IBPAndPoincare
public import AlmostPeriodicLipschitzFailure.Proofs.MaxPrinciple
public import AlmostPeriodicLipschitzFailure.Proofs.HomPert
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open scoped ContDiff RealInnerProductSpace
open Filter MeasureTheory Set Topology

namespace AlmostPeriodicLipschitzFailure

section CorrectorsHelpers

/-! ### Elementary `Euc 2` and `Mat 2` linear algebra -/

private lemma real_inner_mul (a b : ℝ) : inner ℝ a b = a * b := by
  have h1 : inner ℝ (a + b) (a + b) = (a + b) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have h2 : inner ℝ a a = a ^ 2 := by
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have h3 : inner ℝ b b = b ^ 2 := by
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have h4 : inner ℝ (a + b) (a + b) = inner ℝ a a + inner ℝ a b + inner ℝ b a + inner ℝ b b := by
    rw [inner_add_left, inner_add_right, inner_add_right]; ring
  have h5 : inner ℝ b a = inner ℝ a b := real_inner_comm a b
  linarith

private lemma euc2_inner_eq (x y : Euc 2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, real_inner_mul, real_inner_mul]

private lemma euc2_norm_sq (x : Euc 2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, euc2_inner_eq]
  ring

private lemma norm_single_one (k : Fin 2) : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 1 := by
    rw [euc2_norm_sq]
    fin_cases k <;> simp
  nlinarith [norm_nonneg (EuclideanSpace.single k (1 : ℝ))]

private lemma inner_single_one (i : Fin 2) (v : Euc 2) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) v = v i := by
  rw [euc2_inner_eq]
  fin_cases i <;> simp

private lemma toEuclideanLin_apply_coord (M : Mat 2) (ξ : Euc 2) (i : Fin 2) :
    (Matrix.toEuclideanLin M ξ) i = ∑ j : Fin 2, M i j * ξ j := by
  change Matrix.mulVec M ξ.ofLp i = ∑ j : Fin 2, M i j * ξ j
  simp [Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_single_coord (M : Mat 2) (i k : Fin 2) :
    (Matrix.toEuclideanLin M (EuclideanSpace.single k (1 : ℝ))) i = M i k := by
  rw [toEuclideanLin_apply_coord, Fin.sum_univ_two]
  fin_cases k <;> dsimp <;> simp

private lemma toEuclideanLin_one_apply (ξ : Euc 2) :
    Matrix.toEuclideanLin (1 : Mat 2) ξ = ξ := by
  ext i
  simp [toEuclideanLin_apply_coord, Matrix.one_apply]

private lemma toEuclideanLin_add_apply (M N : Mat 2) (ξ : Euc 2) :
    Matrix.toEuclideanLin (M + N) ξ = Matrix.toEuclideanLin M ξ + Matrix.toEuclideanLin N ξ := by
  ext i
  simp only [PiLp.add_apply, toEuclideanLin_apply_coord, Matrix.add_apply, Fin.sum_univ_two]
  ring

private lemma toEuclideanLin_sub_apply (M N : Mat 2) (ξ : Euc 2) :
    Matrix.toEuclideanLin (M - N) ξ = Matrix.toEuclideanLin M ξ - Matrix.toEuclideanLin N ξ := by
  ext i
  simp only [PiLp.sub_apply, toEuclideanLin_apply_coord, Matrix.sub_apply, Fin.sum_univ_two]
  ring

private lemma toEuclideanLin_smul_apply (c : ℝ) (M : Mat 2) (ξ : Euc 2) :
    Matrix.toEuclideanLin (c • M) ξ = c • Matrix.toEuclideanLin M ξ := by
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, toEuclideanLin_apply_coord, Matrix.smul_apply,
    Fin.sum_univ_two]
  ring

private lemma inner_toEuclideanLin_eq_quadForm (M : Mat 2) (ξ : Euc 2) :
    inner ℝ ((Matrix.toEuclideanLin M) ξ) ξ = quadForm M ξ := by
  rw [euc2_inner_eq, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord]
  simp [quadForm, Fin.sum_univ_two]
  ring

private lemma norm_toEuclideanLin_le (M : Mat 2) (ξ : Euc 2) :
    ‖(Matrix.toEuclideanLin M) ξ‖ ≤ matOpNorm M * ‖ξ‖ := by
  simpa [matOpNorm] using (Matrix.toEuclideanLin M).toContinuousLinearMap.le_opNorm ξ

private lemma quadForm_and_opNorm_of_sub_one_le {M : Mat 2} {δ : ℝ}
    (hM : ∀ ξ : Euc 2, ‖(Matrix.toEuclideanLin (M - 1)) ξ‖ ≤ δ * ‖ξ‖) (ξ : Euc 2) :
    (1 - δ) * ‖ξ‖ ^ 2 ≤ quadForm M ξ ∧ quadForm M ξ ≤ (1 + δ) * ‖ξ‖ ^ 2 ∧
      ‖(Matrix.toEuclideanLin M) ξ‖ ≤ (1 + δ) * ‖ξ‖ := by
  have hdecomp : (Matrix.toEuclideanLin M) ξ = (Matrix.toEuclideanLin (M - 1)) ξ + ξ := by
    rw [toEuclideanLin_sub_apply, toEuclideanLin_one_apply, sub_add_cancel]
  have hq : quadForm M ξ - ‖ξ‖ ^ 2 = inner ℝ ((Matrix.toEuclideanLin (M - 1)) ξ) ξ := by
    rw [← inner_toEuclideanLin_eq_quadForm, ← real_inner_self_eq_norm_sq, hdecomp, inner_add_left]
    ring
  have hcs : |inner ℝ ((Matrix.toEuclideanLin (M - 1)) ξ) ξ| ≤
      ‖(Matrix.toEuclideanLin (M - 1)) ξ‖ * ‖ξ‖ :=
    abs_real_inner_le_norm _ _
  have hbd : |quadForm M ξ - ‖ξ‖ ^ 2| ≤ δ * ‖ξ‖ ^ 2 := by
    rw [hq]
    calc |inner ℝ ((Matrix.toEuclideanLin (M - 1)) ξ) ξ|
        ≤ ‖(Matrix.toEuclideanLin (M - 1)) ξ‖ * ‖ξ‖ := hcs
      _ ≤ (δ * ‖ξ‖) * ‖ξ‖ := by gcongr; exact hM ξ
      _ = δ * ‖ξ‖ ^ 2 := by ring
  rw [abs_le] at hbd
  have hnorm : ‖(Matrix.toEuclideanLin M) ξ‖ ≤ (1 + δ) * ‖ξ‖ := by
    rw [hdecomp]
    calc ‖(Matrix.toEuclideanLin (M - 1)) ξ + ξ‖
        ≤ ‖(Matrix.toEuclideanLin (M - 1)) ξ‖ + ‖ξ‖ := norm_add_le _ _
      _ ≤ δ * ‖ξ‖ + ‖ξ‖ := by linarith [hM ξ]
      _ = (1 + δ) * ‖ξ‖ := by ring
  exact ⟨by linarith, by linarith, hnorm⟩

private lemma elliptic_of_opNorm_sub_one_le_quarter {B : Euc 2 → Mat 2}
    (hB_sym : ∀ z, (B z).IsSymm)
    (hB_d : ∀ z ξ, ‖(Matrix.toEuclideanLin (B z - 1)) ξ‖ ≤ (1 / 4 : ℝ) * ‖ξ‖) :
    IsSymmElliptic B (3 / 4) (5 / 4) ∧ IsSymmElliptic B (1 / 2) 2 ∧
      ∀ z ξ, ‖(Matrix.toEuclideanLin (B z)) ξ‖ ≤ (5 / 4 : ℝ) * ‖ξ‖ := by
  refine ⟨⟨hB_sym, fun z ξ => ?_⟩, ⟨hB_sym, fun z ξ => ?_⟩, fun z ξ => ?_⟩
  · have h := quadForm_and_opNorm_of_sub_one_le (hB_d z) ξ
    exact ⟨by linarith, by linarith⟩
  · have h := quadForm_and_opNorm_of_sub_one_le (hB_d z) ξ
    have hsq : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg _
    exact ⟨by linarith, by linarith⟩
  · have h := quadForm_and_opNorm_of_sub_one_le (hB_d z) ξ
    linarith [h.2.2]

/-! ### Properties of `radialMat` and its derivative -/

private noncomputable def radialMatDeriv (θ : ℝ) : Mat 2 :=
  !![-2 * Real.sin (2 * θ), 2 * Real.cos (2 * θ);
     2 * Real.cos (2 * θ), 2 * Real.sin (2 * θ)]

private lemma radialMat_props (θ : ℝ) :
    (radialMat θ).IsSymm ∧ Matrix.trace (radialMat θ) = 0 ∧ matOpNorm (radialMat θ) ≤ 1 := by
  have h := radialMatVec_polar 1 θ zero_lt_one
  have hp := radialMatVec_props
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 * Real.cos θ, 1 * Real.sin θ])
  rw [h] at hp
  exact ⟨hp.1, hp.2.1, hp.2.2.1⟩

private lemma radialMat_add_two_pi (θ : ℝ) : radialMat (θ + 2 * Real.pi) = radialMat θ := by
  have h2 : 2 * (θ + 2 * Real.pi) = (2 * θ + 2 * Real.pi) + 2 * Real.pi := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [radialMat, h2, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma radialMat_contDiff (i j : Fin 2) : ContDiff ℝ ∞ (fun θ : ℝ => radialMat θ i j) := by
  have h2 : ContDiff ℝ ∞ (fun θ : ℝ => 2 * θ) := contDiff_const.mul contDiff_id
  fin_cases i <;> fin_cases j <;> dsimp
  · simp [radialMat]; exact h2.cos
  · simp [radialMat]; exact h2.sin
  · simp [radialMat]; exact h2.sin
  · simp [radialMat]; exact h2.cos.neg

private lemma hasDerivAt_radialMat (θ : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s => radialMat s i j) (radialMatDeriv θ i j) θ := by
  have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
  fin_cases i <;> fin_cases j <;> dsimp
  · have hc := (Real.hasDerivAt_cos (2 * θ)).comp θ h2
    convert hc using 1
    · ext s; simp [radialMat]
    · simp [radialMatDeriv]; ring
  · have hs := (Real.hasDerivAt_sin (2 * θ)).comp θ h2
    convert hs using 1
    · ext s; simp [radialMat]
    · simp [radialMatDeriv]; ring
  · have hs := (Real.hasDerivAt_sin (2 * θ)).comp θ h2
    convert hs using 1
    · ext s; simp [radialMat]
    · simp [radialMatDeriv]; ring
  · have hcn := ((Real.hasDerivAt_cos (2 * θ)).comp θ h2).neg
    convert hcn using 1
    · ext s; simp [radialMat]
    · simp [radialMatDeriv]; ring

private lemma norm_toEuclideanLin_radialMatDeriv (θ : ℝ) (ξ : Euc 2) :
    ‖(Matrix.toEuclideanLin (radialMatDeriv θ)) ξ‖ ≤ 2 * ‖ξ‖ := by
  have hsq : ‖(Matrix.toEuclideanLin (radialMatDeriv θ)) ξ‖ ^ 2 = (2 * ‖ξ‖) ^ 2 := by
    rw [euc2_norm_sq, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord,
      Fin.sum_univ_two, Fin.sum_univ_two, mul_pow, euc2_norm_sq]
    simp only [radialMatDeriv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsc := Real.sin_sq_add_cos_sq (2 * θ)
    nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin (radialMatDeriv θ)) ξ), norm_nonneg ξ]

/-! ### Smoothness, partial derivatives, and Schwarz's theorem -/

private lemma contDiff_differentiable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) :
    Differentiable ℝ f :=
  hf.differentiable (by first | simp | (norm_cast; simp))

private lemma contDiff_fderiv_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fderiv ℝ f) :=
  hf.fderiv_right (by first | simp | (norm_cast; simp))

private lemma contDiff_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (w : E) :
    ContDiff ℝ ∞ (fun p : E => fderiv ℝ φ p w) :=
  (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp (contDiff_fderiv_infty hφ)

private lemma contDiff_euc2_of_coords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Euc 2} (hF : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x => F x i)) :
    ContDiff ℝ ∞ F := by
  have hpi : ContDiff ℝ ∞ (fun x => fun i : Fin 2 => F x i) := contDiff_pi.mpr hF
  have heq : F = fun x => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => F x i) := by
    ext x i
    simp
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp hpi

private lemma contDiff_gradVec {u : Euc 2 → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (gradVec u) :=
  contDiff_euc2_of_coords fun i => by
    simpa [gradVec] using contDiff_fderiv_apply hu (EuclideanSpace.single i (1 : ℝ))

private lemma contDiff_perpGrad {u : Euc 2 → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (perpGrad u) :=
  contDiff_euc2_of_coords fun i => by
    fin_cases i
    · simpa [perpGrad] using (contDiff_fderiv_apply hu (EuclideanSpace.single 1 (1 : ℝ))).neg
    · simpa [perpGrad] using contDiff_fderiv_apply hu (EuclideanSpace.single 0 (1 : ℝ))

private lemma contDiff_euc_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {F : E → Euc d} (hF : ContDiff ℝ ∞ F) (i : Fin d) :
    ContDiff ℝ ∞ (fun x => F x i) := by
  have h := (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff.comp hF
  simpa [Function.comp_def] using h

private lemma continuous_euc_coord {E : Type*} [TopologicalSpace E]
    {d : ℕ} {F : E → Euc d} (hF : Continuous F) (i : Fin d) :
    Continuous (fun x => F x i) := by
  have h := (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).continuous.comp hF
  simpa [Function.comp_def] using h

private lemma gradVec_apply (u : Euc 2 → ℝ) (y : Euc 2) (i : Fin 2) :
    gradVec u y i = fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ)) := by
  simp [gradVec]

private lemma perpGrad_apply_zero (ψ : Euc 2 → ℝ) (y : Euc 2) :
    perpGrad ψ y 0 = -(fderiv ℝ ψ y (EuclideanSpace.single 1 (1 : ℝ))) := by
  simp [perpGrad]

private lemma perpGrad_apply_one (ψ : Euc 2 → ℝ) (y : Euc 2) :
    perpGrad ψ y 1 = fderiv ℝ ψ y (EuclideanSpace.single 0 (1 : ℝ)) := by
  simp [perpGrad]

private lemma contDiff_mat_mul_vec {B : Euc 2 → Mat 2} {F : Euc 2 → Euc 2}
    (hB : IsSmoothMat B) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun z => (Matrix.toEuclideanLin (B z)) (F z)) :=
  contDiff_euc2_of_coords fun i => by
    have heq : (fun z => (Matrix.toEuclideanLin (B z) (F z)) i) =
        fun z => B z i 0 * F z 0 + B z i 1 * F z 1 := by
      ext z
      rw [toEuclideanLin_apply_coord, Fin.sum_univ_two]
    rw [heq]
    exact ((hB i 0).mul (contDiff_euc_coord hF 0)).add
      ((hB i 1).mul (contDiff_euc_coord hF 1))

private lemma fderiv_snd_eq {φ : ℝ × Euc 2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (θ : ℝ) (z v : Euc 2) :
    fderiv ℝ (fun u => φ (θ, u)) z v = fderiv ℝ φ (θ, z) (0, v) := by
  have hg : HasFDerivAt (fun u : Euc 2 => (θ, u))
      ((0 : Euc 2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Euc 2))) z :=
    (hasFDerivAt_const θ z).prodMk (hasFDerivAt_id z)
  have hφd : HasFDerivAt φ (fderiv ℝ φ (θ, z)) (θ, z) :=
    (contDiff_differentiable hφ (θ, z)).hasFDerivAt
  have hc := (hφd.comp z hg).fderiv
  have hcomp : (fun u => φ (θ, u)) = φ ∘ (fun u => (θ, u)) := rfl
  rw [hcomp, hc]
  simp

private lemma deriv_fst_eq {φ : ℝ × Euc 2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (θ : ℝ) (z : Euc 2) :
    deriv (fun s => φ (s, z)) θ = fderiv ℝ φ (θ, z) (1, 0) := by
  have hg : HasFDerivAt (fun s : ℝ => (s, z))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Euc 2)) θ :=
    (hasFDerivAt_id θ).prodMk (hasFDerivAt_const z θ)
  have hφd : HasFDerivAt φ (fderiv ℝ φ (θ, z)) (θ, z) :=
    (contDiff_differentiable hφ (θ, z)).hasFDerivAt
  have hc := (hφd.comp θ hg).hasDerivAt.deriv
  have hcomp : (fun s => φ (s, z)) = φ ∘ (fun s => (s, z)) := rfl
  rw [hcomp, hc]
  simp

private lemma deriv_coord_eq {F : ℝ → Euc 2} {θ : ℝ} (hF : DifferentiableAt ℝ F θ) (i : Fin 2) :
    deriv (fun s => F s i) θ = (deriv F θ) i := by
  have h1 := ((EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt θ hF.hasDerivAt).deriv
  simpa [Function.comp_def] using h1

private lemma deriv_fderiv_comm {φ : ℝ × Euc 2 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (θ : ℝ) (z v : Euc 2) :
    deriv (fun s => fderiv ℝ (fun u => φ (s, u)) z v) θ =
      fderiv ℝ (fun u => deriv (fun s => φ (s, u)) θ) z v := by
  have hL : (fun s => fderiv ℝ (fun u => φ (s, u)) z v) =
      fun s => fderiv ℝ φ (s, z) (0, v) := by
    ext s
    exact fderiv_snd_eq hφ s z v
  have hR : (fun u => deriv (fun s => φ (s, u)) θ) =
      fun u => fderiv ℝ φ (θ, u) (1, 0) := by
    ext u
    exact deriv_fst_eq hφ θ u
  rw [hL, hR, deriv_fst_eq (contDiff_fderiv_apply hφ (0, v)) θ z,
    fderiv_snd_eq (contDiff_fderiv_apply hφ (1, 0)) θ z v]
  have hG : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (θ, z)) (θ, z) :=
    (contDiff_differentiable (contDiff_fderiv_infty hφ) (θ, z)).hasFDerivAt
  have happly : ∀ w u : ℝ × Euc 2,
      fderiv ℝ (fun p => fderiv ℝ φ p w) (θ, z) u = fderiv ℝ (fderiv ℝ φ) (θ, z) u w := by
    intro w u
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (θ, z) hG).fderiv
    have hcomp : (fun p => fderiv ℝ φ p w) = (ContinuousLinearMap.apply ℝ ℝ w) ∘ fderiv ℝ φ := rfl
    rw [hcomp, h1]
    simp
  rw [happly (0, v) (1, 0), happly (1, 0) (0, v)]
  exact second_derivative_symmetric
    (fun p => (contDiff_differentiable hφ p).hasFDerivAt)
    hG (1, 0) (0, v)

private lemma deriv_divVec_eq {G : ℝ × Euc 2 → Euc 2} (hG : ContDiff ℝ ∞ G)
    (θ : ℝ) (z : Euc 2) :
    deriv (fun s => divVec (fun w => G (s, w)) z) θ =
      divVec (fun w => deriv (fun s => G (s, w)) θ) z := by
  have hg : ∀ i : Fin 2, ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => G p i) :=
    fun i => contDiff_euc_coord hG i
  have hdiff : ∀ i : Fin 2,
      DifferentiableAt ℝ (fun s => fderiv ℝ (fun w => G (s, w) i) z (EuclideanSpace.single i 1)) θ := by
    intro i
    have heq : (fun s => fderiv ℝ (fun w => G (s, w) i) z (EuclideanSpace.single i 1)) =
        fun s => fderiv ℝ (fun p => G p i) (s, z) (0, EuclideanSpace.single i 1) := by
      ext s
      exact fderiv_snd_eq (hg i) s z (EuclideanSpace.single i 1)
    rw [heq]
    exact contDiff_differentiable
      ((contDiff_fderiv_apply (hg i) (0, EuclideanSpace.single i 1)).comp
        (contDiff_id.prodMk contDiff_const)) θ
  have hsum : (fun s => divVec (fun w => G (s, w)) z) =
      fun s => fderiv ℝ (fun w => G (s, w) 0) z (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun w => G (s, w) 1) z (EuclideanSpace.single 1 1) := by
    ext s
    simp [divVec, Fin.sum_univ_two]
  have hderiv : deriv (fun s =>
      fderiv ℝ (fun w => G (s, w) 0) z (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun w => G (s, w) 1) z (EuclideanSpace.single 1 1)) θ =
      deriv (fun s => fderiv ℝ (fun w => G (s, w) 0) z (EuclideanSpace.single 0 1)) θ +
      deriv (fun s => fderiv ℝ (fun w => G (s, w) 1) z (EuclideanSpace.single 1 1)) θ :=
    ((hdiff 0).hasDerivAt.add (hdiff 1).hasDerivAt).deriv
  rw [hsum, hderiv,
    deriv_fderiv_comm (hg 0) θ z (EuclideanSpace.single 0 1),
    deriv_fderiv_comm (hg 1) θ z (EuclideanSpace.single 1 1)]
  have hcoord : ∀ (i : Fin 2) (w : Euc 2),
      deriv (fun s => G (s, w) i) θ = (deriv (fun s => G (s, w)) θ) i := by
    intro i w
    have hGw_s : ContDiff ℝ ∞ (fun s : ℝ => G (s, w)) :=
      hG.comp (contDiff_id.prodMk contDiff_const)
    exact deriv_coord_eq (contDiff_differentiable hGw_s θ) i
  have h0 : (fun w => deriv (fun s => G (s, w) 0) θ) = fun w => (deriv (fun s => G (s, w)) θ) 0 :=
    funext (hcoord 0)
  have h1 : (fun w => deriv (fun s => G (s, w) 1) θ) = fun w => (deriv (fun s => G (s, w)) θ) 1 :=
    funext (hcoord 1)
  simp only [divVec, Fin.sum_univ_two, h0, h1]

private lemma deriv_perpGrad_eq {ψ : ℝ × Euc 2 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (θ : ℝ) (z : Euc 2) (i : Fin 2) :
    deriv (fun s => perpGrad (fun w => ψ (s, w)) z i) θ =
      perpGrad (fun w => deriv (fun s => ψ (s, w)) θ) z i := by
  fin_cases i <;> dsimp
  · have heq : (fun s => perpGrad (fun w => ψ (s, w)) z 0) =
        fun s => -(fderiv ℝ (fun w => ψ (s, w)) z (EuclideanSpace.single 1 1)) := by
      ext s; exact perpGrad_apply_zero _ _
    have hd : DifferentiableAt ℝ (fun s => fderiv ℝ (fun w => ψ (s, w)) z (EuclideanSpace.single 1 1)) θ := by
      have h1 : (fun s => fderiv ℝ (fun w => ψ (s, w)) z (EuclideanSpace.single 1 1)) =
          fun s => fderiv ℝ ψ (s, z) (0, EuclideanSpace.single 1 1) := by
        ext s; exact fderiv_snd_eq hψ s z (EuclideanSpace.single 1 1)
      rw [h1]
      exact contDiff_differentiable
        ((contDiff_fderiv_apply hψ (0, EuclideanSpace.single 1 1)).comp
          (contDiff_id.prodMk contDiff_const)) θ
    have hneg : deriv (fun s => -(fderiv ℝ (fun w => ψ (s, w)) z (EuclideanSpace.single 1 1))) θ =
        -(deriv (fun s => fderiv ℝ (fun w => ψ (s, w)) z (EuclideanSpace.single 1 1)) θ) :=
      hd.hasDerivAt.neg.deriv
    rw [heq, hneg, deriv_fderiv_comm hψ θ z (EuclideanSpace.single 1 1),
      perpGrad_apply_zero]
  · have heq : (fun s => perpGrad (fun w => ψ (s, w)) z 1) =
        fun s => fderiv ℝ (fun w => ψ (s, w)) z (EuclideanSpace.single 0 1) := by
      ext s; exact perpGrad_apply_one _ _
    rw [heq, deriv_fderiv_comm hψ θ z (EuclideanSpace.single 0 1), perpGrad_apply_one]

private lemma gradVec_sub {u v : Euc 2 → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (z : Euc 2) :
    gradVec (fun w => u w - v w) z = gradVec u z - gradVec v z := by
  have hf : fderiv ℝ (fun w => u w - v w) z = fderiv ℝ u z - fderiv ℝ v z :=
    ((contDiff_differentiable hu z).hasFDerivAt.sub
      (contDiff_differentiable hv z).hasFDerivAt).fderiv
  ext i
  rw [PiLp.sub_apply, gradVec_apply, gradVec_apply, gradVec_apply, hf]
  rfl

private lemma perpGrad_sub {u v : Euc 2 → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (z : Euc 2) :
    perpGrad (fun w => u w - v w) z = perpGrad u z - perpGrad v z := by
  have hf : fderiv ℝ (fun w => u w - v w) z = fderiv ℝ u z - fderiv ℝ v z :=
    ((contDiff_differentiable hu z).hasFDerivAt.sub
      (contDiff_differentiable hv z).hasFDerivAt).fderiv
  ext i
  fin_cases i <;> dsimp
  · rw [perpGrad_apply_zero, perpGrad_apply_zero, perpGrad_apply_zero, hf]
    change -(fderiv ℝ u z (EuclideanSpace.single 1 1) - fderiv ℝ v z (EuclideanSpace.single 1 1)) = _
    ring
  · rw [perpGrad_apply_one, perpGrad_apply_one, perpGrad_apply_one, hf]
    rfl

private lemma divVec_sub {F G : Euc 2 → Euc 2} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (z : Euc 2) :
    divVec (fun w => F w - G w) z = divVec F z - divVec G z := by
  have hFc : ∀ i : Fin 2, DifferentiableAt ℝ (fun w => F w i) z :=
    fun i => contDiff_differentiable (contDiff_euc_coord hF i) z
  have hGc : ∀ i : Fin 2, DifferentiableAt ℝ (fun w => G w i) z :=
    fun i => contDiff_differentiable (contDiff_euc_coord hG i) z
  have hf0 : fderiv ℝ (fun w => F w 0 - G w 0) z =
      fderiv ℝ (fun w => F w 0) z - fderiv ℝ (fun w => G w 0) z :=
    ((hFc 0).hasFDerivAt.sub (hGc 0).hasFDerivAt).fderiv
  have hf1 : fderiv ℝ (fun w => F w 1 - G w 1) z =
      fderiv ℝ (fun w => F w 1) z - fderiv ℝ (fun w => G w 1) z :=
    ((hFc 1).hasFDerivAt.sub (hGc 1).hasFDerivAt).fderiv
  simp only [divVec, Fin.sum_univ_two, PiLp.sub_apply]
  rw [hf0, hf1]
  change (fderiv ℝ (fun w => F w 0) z (EuclideanSpace.single 0 1) -
      fderiv ℝ (fun w => G w 0) z (EuclideanSpace.single 0 1)) +
      (fderiv ℝ (fun w => F w 1) z (EuclideanSpace.single 1 1) -
      fderiv ℝ (fun w => G w 1) z (EuclideanSpace.single 1 1)) = _
  ring

private lemma divVec_sub_const {F : Euc 2 → Euc 2} (hF : ContDiff ℝ ∞ F) (c : Euc 2) (z : Euc 2) :
    divVec (fun w => F w - c) z = divVec F z := by
  rw [divVec_sub hF contDiff_const z]
  have h0 : divVec (fun _ : Euc 2 => c) z = 0 := by
    simp [divVec, fderiv_const]
  rw [h0, sub_zero]

/-! ### Periodicity helpers -/

private lemma isHexPeriodic_gradVec {L : ℝ} {u : Euc 2 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hu_p : IsHexPeriodic L u) :
    IsHexPeriodic L (gradVec u) := by
  intro y n₁ n₂
  set c : Euc 2 := L • hexLatticeVec n₁ n₂
  have hadd : HasFDerivAt (fun w : Euc 2 => w + c) (ContinuousLinearMap.id ℝ (Euc 2)) y :=
    (hasFDerivAt_id y).add_const c
  have h1 := ((contDiff_differentiable hu (y + c)).hasFDerivAt.comp y hadd).fderiv
  have heq : (u ∘ fun w => w + c) = u := funext fun w => hu_p w n₁ n₂
  rw [heq] at h1
  simp only [ContinuousLinearMap.comp_id] at h1
  ext i
  rw [gradVec_apply, gradVec_apply, h1]

private lemma isHexPeriodic_deriv_fst {L : ℝ} {φ : ℝ × Euc 2 → ℝ}
    (hφ_p : ∀ s : ℝ, IsHexPeriodic L (fun z => φ (s, z))) (θ : ℝ) :
    IsHexPeriodic L (fun z => deriv (fun s => φ (s, z)) θ) := by
  intro y n₁ n₂
  dsimp only
  have heq : (fun s => φ (s, y + L • hexLatticeVec n₁ n₂)) = fun s => φ (s, y) :=
    funext fun s => hφ_p s y n₁ n₂
  rw [heq]

private lemma isHexPeriodic_mul {L₁ : ℝ} {m : ℕ} {α : Type*} {f : Euc 2 → α}
    (hf : IsHexPeriodic L₁ f) :
    IsHexPeriodic (L₁ * (m : ℝ)) f := by
  intro y n₁ n₂
  have hvec : (L₁ * (m : ℝ)) • hexLatticeVec n₁ n₂ =
      L₁ • hexLatticeVec ((m : ℤ) * n₁) ((m : ℤ) * n₂) := by
    simp only [hexLatticeVec, Int.cast_mul, Int.cast_natCast, smul_add, smul_smul]
    congr 1 <;> [congr 1; congr 1] <;> ring
  rw [hvec]
  exact hf y ((m : ℤ) * n₁) ((m : ℤ) * n₂)

/-! ### Geometry, measurability, integrability, and scaling of `hexCell L` -/

private lemma norm_vHex1 : ‖vHex1‖ = 1 := by
  have hsq : ‖vHex1‖ ^ 2 = 1 := by
    rw [euc2_norm_sq]; simp [vHex1]
  nlinarith [norm_nonneg vHex1]

private lemma norm_vHex2 : ‖vHex2‖ = 1 := by
  have hsq : ‖vHex2‖ ^ 2 = 1 := by
    rw [euc2_norm_sq]
    have h0 : vHex2 0 = 1 / 2 := by simp [vHex2]
    have h1 : vHex2 1 = Real.sqrt 3 / 2 := by simp [vHex2]
    rw [h0, h1]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith [norm_nonneg vHex2]

private lemma hexCell_subset_closedBall {L : ℝ} (hL : 0 < L) :
    hexCell L ⊆ Metric.closedBall (0 : Euc 2) (2 * L) := by
  rintro y ⟨s₁, hs₁, s₂, hs₂, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖(L * s₁) • vHex1 + (L * s₂) • vHex2‖
      ≤ ‖(L * s₁) • vHex1‖ + ‖(L * s₂) • vHex2‖ := norm_add_le _ _
    _ = |L * s₁| * ‖vHex1‖ + |L * s₂| * ‖vHex2‖ := by simp [norm_smul]
    _ = L * s₁ + L * s₂ := by
        rw [norm_vHex1, norm_vHex2, abs_of_nonneg (mul_nonneg (le_of_lt hL) hs₁.1),
          abs_of_nonneg (mul_nonneg (le_of_lt hL) hs₂.1)]
        ring
    _ ≤ 2 * L := by nlinarith [hs₁.2, hs₂.2]

private lemma vol_hexCell_pos {L : ℝ} (hL : 0 < L) : 0 < (volume (hexCell L)).toReal := by
  rw [volume_hexCell hL]
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  positivity

private lemma volume_hexCell_ne_top {L : ℝ} (hL : 0 < L) : volume (hexCell L) ≠ ⊤ := by
  intro htop
  have hpos := vol_hexCell_pos hL
  rw [htop, ENNReal.toReal_top] at hpos
  exact lt_irrefl 0 hpos

private lemma continuous_integrableOn_hexCell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} (hL : 0 < L) {f : Euc 2 → E} (hf : Continuous f) :
    IntegrableOn f (hexCell L) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Euc 2) (2 * L))).mono_set
    (hexCell_subset_closedBall hL)

private noncomputable def hexCoord (L : ℝ) (y : Euc 2) : ℝ × ℝ :=
  (L⁻¹ * (y 0 - y 1 / Real.sqrt 3), L⁻¹ * (2 * y 1 / Real.sqrt 3))

private lemma hexCoord_continuous (L : ℝ) : Continuous (hexCoord L) := by
  unfold hexCoord
  have h0 : Continuous (fun y : Euc 2 => y 0) := continuous_euc_coord continuous_id 0
  have h1 : Continuous (fun y : Euc 2 => y 1) := continuous_euc_coord continuous_id 1
  exact (continuous_const.mul (h0.sub (h1.div_const _))).prodMk
    (continuous_const.mul ((continuous_const.mul h1).div_const _))

private lemma hexCoord_linear_comb {L : ℝ} (hL : 0 < L) (s₁ s₂ : ℝ) :
    hexCoord L ((L * s₁) • vHex1 + (L * s₂) • vHex2) = (s₁, s₂) := by
  have hL0 : L ≠ 0 := ne_of_gt hL
  have h3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext <;> simp [hexCoord, vHex1, vHex2] <;> field_simp <;> ring

private lemma eq_linear_comb_of_hexCoord {L : ℝ} (hL : 0 < L) (y : Euc 2) :
    y = (L * (hexCoord L y).1) • vHex1 + (L * (hexCoord L y).2) • vHex2 := by
  have hL0 : L ≠ 0 := ne_of_gt hL
  have h3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext i
  fin_cases i <;> dsimp <;> simp [hexCoord, vHex1, vHex2] <;> field_simp <;> ring

private lemma hexCoord_add_lattice {L : ℝ} (hL : 0 < L) (y : Euc 2) (n₁ n₂ : ℤ) :
    hexCoord L (y + L • hexLatticeVec n₁ n₂) =
      ((hexCoord L y).1 + (n₁ : ℝ), (hexCoord L y).2 + (n₂ : ℝ)) := by
  have hL0 : L ≠ 0 := ne_of_gt hL
  have h3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext <;> simp [hexCoord, hexLatticeVec, vHex1, vHex2] <;> field_simp <;> ring

private lemma mem_hexCell_iff {L : ℝ} (hL : 0 < L) (y : Euc 2) :
    y ∈ hexCell L ↔ hexCoord L y ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
  constructor
  · rintro ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    rw [hexCoord_linear_comb hL]
    exact ⟨hs₁, hs₂⟩
  · intro h
    refine ⟨(hexCoord L y).1, h.1, (hexCoord L y).2, h.2, eq_linear_comb_of_hexCoord hL y⟩

private lemma measurableSet_hexCell {L : ℝ} (hL : 0 < L) : MeasurableSet (hexCell L) := by
  have heq : hexCell L = hexCoord L ⁻¹' (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) := by
    ext y; exact mem_hexCell_iff hL y
  rw [heq]
  exact (measurableSet_Ico.prod measurableSet_Ico).preimage (hexCoord_continuous L).measurable

private lemma integral_hexCell_mul {L₁ : ℝ} (hL₁ : 0 < L₁) (m : ℕ) (hm : 0 < m)
    {f : Euc 2 → ℝ} (hf_cont : Continuous f) (hf_per : IsHexPeriodic L₁ f) :
    (∫ z in hexCell (L₁ * (m : ℝ)), f z) = (m : ℝ) ^ 2 * (∫ z in hexCell L₁, f z) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hL₂ : 0 < L₁ * (m : ℝ) := mul_pos hL₁ hm_pos
  let S : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.range m
  let shiftCell : ℕ × ℕ → Set (Euc 2) := fun p =>
    (fun z => z + L₁ • hexLatticeVec (p.1 : ℤ) (p.2 : ℤ)) '' hexCell L₁
  have hmeas_shift : ∀ p : ℕ × ℕ, MeasurableSet (shiftCell p) := by
    intro p
    have heq : shiftCell p =
        (fun z => z - L₁ • hexLatticeVec (p.1 : ℤ) (p.2 : ℤ)) ⁻¹' hexCell L₁ := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa using hw
      · intro hz; exact ⟨z - L₁ • hexLatticeVec (p.1 : ℤ) (p.2 : ℤ), hz, sub_add_cancel _ _⟩
    rw [heq]
    exact (measurableSet_hexCell hL₁).preimage (continuous_id.sub continuous_const).measurable
  have hpart : hexCell (L₁ * (m : ℝ)) = ⋃ p ∈ S, shiftCell p := by
    ext y
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hy
      rw [mem_hexCell_iff hL₂] at hy
      set s₁ := (hexCoord (L₁ * (m : ℝ)) y).1
      set s₂ := (hexCoord (L₁ * (m : ℝ)) y).2
      set k₁ : ℕ := Nat.floor ((m : ℝ) * s₁)
      set k₂ : ℕ := Nat.floor ((m : ℝ) * s₂)
      have hk₁ : k₁ < m := (Nat.floor_lt (mul_nonneg (le_of_lt hm_pos) hy.1.1)).mpr
        (by nlinarith [hy.1.2])
      have hk₂ : k₂ < m := (Nat.floor_lt (mul_nonneg (le_of_lt hm_pos) hy.2.1)).mpr
        (by nlinarith [hy.2.2])
      set t₁ : ℝ := (m : ℝ) * s₁ - (k₁ : ℝ)
      set t₂ : ℝ := (m : ℝ) * s₂ - (k₂ : ℝ)
      have ht₁ : t₁ ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg (le_of_lt hm_pos) hy.1.1)),
          by linarith [Nat.lt_floor_add_one ((m : ℝ) * s₁)]⟩
      have ht₂ : t₂ ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg (le_of_lt hm_pos) hy.2.1)),
          by linarith [Nat.lt_floor_add_one ((m : ℝ) * s₂)]⟩
      refine ⟨(k₁, k₂), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk₁, Finset.mem_range.mpr hk₂⟩,
        (L₁ * t₁) • vHex1 + (L₁ * t₂) • vHex2, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, ?_⟩
      have hy_eq := eq_linear_comb_of_hexCoord hL₂ y
      rw [hy_eq]
      simp only [hexLatticeVec, Int.cast_natCast, smul_add, smul_smul, t₁, t₂]
      ext i
      fin_cases i <;> dsimp <;> simp [vHex1, vHex2] <;> ring
    · rintro ⟨p, hp, z, hz, rfl⟩
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_product.mp hp
      rw [Finset.mem_range] at hk₁ hk₂
      rw [mem_hexCell_iff hL₁] at hz
      rw [mem_hexCell_iff hL₂]
      have hz_eq := eq_linear_comb_of_hexCoord hL₁ z
      set t₁ := (hexCoord L₁ z).1
      set t₂ := (hexCoord L₁ z).2
      have hcomb : z + L₁ • hexLatticeVec (p.1 : ℤ) (p.2 : ℤ) =
          (L₁ * (m : ℝ) * (((p.1 : ℝ) + t₁) / (m : ℝ))) • vHex1 +
          (L₁ * (m : ℝ) * (((p.2 : ℝ) + t₂) / (m : ℝ))) • vHex2 := by
        conv_lhs => rw [hz_eq]
        have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        simp only [hexLatticeVec, Int.cast_natCast, smul_add, smul_smul]
        ext i
        fin_cases i <;> dsimp <;> simp [vHex1, vHex2] <;> field_simp <;> ring
      dsimp only
      rw [hcomb, hexCoord_linear_comb hL₂]
      have hp₁_le : (p.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk₁
      have hp₂_le : (p.2 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk₂
      refine ⟨⟨div_nonneg (by linarith [hz.1.1, Nat.cast_nonneg (α := ℝ) p.1]) (le_of_lt hm_pos),
          (div_lt_one hm_pos).mpr (by linarith [hz.1.2])⟩,
        ⟨div_nonneg (by linarith [hz.2.1, Nat.cast_nonneg (α := ℝ) p.2]) (le_of_lt hm_pos),
          (div_lt_one hm_pos).mpr (by linarith [hz.2.2])⟩⟩
  have hdisj : Set.PairwiseDisjoint (S : Set (ℕ × ℕ)) shiftCell := by
    intro p _ q _ hpq
    change Disjoint (shiftCell p) (shiftCell q)
    rw [Set.disjoint_left]
    rintro y ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    rw [mem_hexCell_iff hL₁] at hz₁ hz₂
    have hcoord := congrArg (hexCoord L₁) heq
    rw [hexCoord_add_lattice hL₁, hexCoord_add_lattice hL₁] at hcoord
    simp only [Int.cast_natCast, Prod.mk.injEq] at hcoord
    have h1 : p.1 = q.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (p.1 : ℝ) + 1 ≤ (q.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [hz₁.1.2, hz₂.1.1, hcoord.1]
      · have : (q.1 : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith [hz₂.1.2, hz₁.1.1, hcoord.1]
    have h2 : p.2 = q.2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (p.2 : ℝ) + 1 ≤ (q.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [hz₁.2.2, hz₂.2.1, hcoord.2]
      · have : (q.2 : ℝ) + 1 ≤ (p.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith [hz₂.2.2, hz₁.2.1, hcoord.2]
    exact hpq (Prod.ext h1 h2)
  have hint_shift : ∀ p : ℕ × ℕ, (∫ z in shiftCell p, f z) = ∫ z in hexCell L₁, f z := by
    intro p
    set c : Euc 2 := L₁ • hexLatticeVec (p.1 : ℤ) (p.2 : ℤ)
    rw [← integral_indicator (hmeas_shift p), ← integral_add_right_eq_self _ c]
    have hind : (fun z => (shiftCell p).indicator f (z + c)) = (hexCell L₁).indicator f := by
      ext z
      by_cases hz : z ∈ hexCell L₁
      · have hz' : z + c ∈ shiftCell p := ⟨z, hz, rfl⟩
        simp [Set.indicator, hz, hz', c, hf_per z (p.1 : ℤ) (p.2 : ℤ)]
      · have hz' : z + c ∉ shiftCell p := by
          rintro ⟨w, hw, hwc⟩
          exact hz (add_right_cancel hwc ▸ hw)
        simp [Set.indicator, hz, hz']
    rw [hind, integral_indicator (measurableSet_hexCell hL₁)]
  rw [hpart, integral_biUnion_finset S (fun p _ => hmeas_shift p) hdisj
    (fun p hp => (continuous_integrableOn_hexCell hL₂ hf_cont).mono_set
      (by intro y hy; rw [hpart]; exact Set.mem_biUnion hp hy))]
  simp only [hint_shift, Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.card : ℝ) = (m : ℝ) ^ 2 := by
    simp only [S, Finset.card_product, Finset.card_range, Nat.cast_mul]
    ring
  rw [hcard]

private lemma l2av_hexCell_mul {L₁ : ℝ} (hL₁ : 0 < L₁) (m : ℕ) (hm : 0 < m)
    {f : Euc 2 → ℝ} (hf_cont : Continuous f) (hf_per : IsHexPeriodic L₁ f) :
    (volume (hexCell (L₁ * (m : ℝ)))).toReal⁻¹ * (∫ z in hexCell (L₁ * (m : ℝ)), f z) =
      (volume (hexCell L₁)).toReal⁻¹ * (∫ z in hexCell L₁, f z) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hL₂ : 0 < L₁ * (m : ℝ) := mul_pos hL₁ hm_pos
  rw [integral_hexCell_mul hL₁ m hm hf_cont hf_per, volume_hexCell hL₂, volume_hexCell hL₁]
  have h3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hL₁0 : L₁ ≠ 0 := ne_of_gt hL₁
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  field_simp

/-! ### Zero-integral vanishing, Cauchy–Schwarz, energy, and stream estimates on `hexCell L` -/

private lemma eq_zero_on_hexCell_of_integral_eq_zero {L : ℝ} (hL : 0 < L)
    {h : Euc 2 → ℝ} (hh_cont : Continuous h) (hh_nonneg : ∀ z, 0 ≤ h z)
    (hh_int : (∫ z in hexCell L, h z) = 0) :
    ∀ z ∈ hexCell L, h z = 0 := by
  intro z₀ hz₀
  by_contra hne
  have hz₀_pos : 0 < h z₀ := lt_of_le_of_ne (hh_nonneg z₀) (Ne.symm hne)
  obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := hz₀
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hh_cont.continuousAt
    (h ((L * s₁) • vHex1 + (L * s₂) • vHex2) / 2) (by linarith)
  set ε : ℝ := min ((1 - s₁) / 2) (min ((1 - s₂) / 2) (r / (4 * L)))
  have hε_pos : 0 < ε := by
    refine lt_min (by linarith [hs₁.2]) (lt_min (by linarith [hs₂.2]) ?_)
    positivity
  have hε₁ : s₁ + ε < 1 := by linarith [min_le_left ((1 - s₁) / 2) (min ((1 - s₂) / 2) (r / (4 * L))), hs₁.2]
  have hε₂ : s₂ + ε < 1 := by
    have := (min_le_right ((1 - s₁) / 2) (min ((1 - s₂) / 2) (r / (4 * L)))).trans
      (min_le_left ((1 - s₂) / 2) (r / (4 * L)))
    linarith [hs₂.2]
  have hεr : L * ε ≤ r / 4 := by
    have h1 : ε ≤ r / (4 * L) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hL0 : L ≠ 0 := ne_of_gt hL
    have : L * ε ≤ L * (r / (4 * L)) := mul_le_mul_of_nonneg_left h1 (le_of_lt hL)
    calc L * ε ≤ L * (r / (4 * L)) := this
      _ = r / 4 := by field_simp
  set U : Set (Euc 2) := hexCoord L ⁻¹' (Set.Ioo s₁ (s₁ + ε) ×ˢ Set.Ioo s₂ (s₂ + ε))
  have hU_open : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).preimage (hexCoord_continuous L)
  have hU_nonempty : U.Nonempty := by
    refine ⟨(L * (s₁ + ε / 2)) • vHex1 + (L * (s₂ + ε / 2)) • vHex2, ?_⟩
    change hexCoord L ((L * (s₁ + ε / 2)) • vHex1 + (L * (s₂ + ε / 2)) • vHex2) ∈
      Set.Ioo s₁ (s₁ + ε) ×ˢ Set.Ioo s₂ (s₂ + ε)
    rw [hexCoord_linear_comb hL]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hU_sub : U ⊆ hexCell L := by
    intro y hy
    rw [mem_hexCell_iff hL]
    exact ⟨⟨le_of_lt (lt_of_le_of_lt hs₁.1 hy.1.1), lt_trans hy.1.2 hε₁⟩,
      ⟨le_of_lt (lt_of_le_of_lt hs₂.1 hy.2.1), lt_trans hy.2.2 hε₂⟩⟩
  have hU_ge : ∀ y ∈ U, h ((L * s₁) • vHex1 + (L * s₂) • vHex2) / 2 ≤ h y := by
    intro y hy
    have hdist : dist y ((L * s₁) • vHex1 + (L * s₂) • vHex2) < r := by
      rw [dist_eq_norm]
      have hy_eq := eq_linear_comb_of_hexCoord hL y
      have hdiff : y - ((L * s₁) • vHex1 + (L * s₂) • vHex2) =
          (L * ((hexCoord L y).1 - s₁)) • vHex1 + (L * ((hexCoord L y).2 - s₂)) • vHex2 := by
        conv_lhs => rw [hy_eq]
        ext i; fin_cases i <;> dsimp <;> simp [vHex1, vHex2] <;> ring
      rw [hdiff]
      calc ‖(L * ((hexCoord L y).1 - s₁)) • vHex1 + (L * ((hexCoord L y).2 - s₂)) • vHex2‖
          ≤ ‖(L * ((hexCoord L y).1 - s₁)) • vHex1‖ + ‖(L * ((hexCoord L y).2 - s₂)) • vHex2‖ :=
            norm_add_le _ _
        _ = |L * ((hexCoord L y).1 - s₁)| * ‖vHex1‖ + |L * ((hexCoord L y).2 - s₂)| * ‖vHex2‖ := by
            simp [norm_smul]
        _ = L * ((hexCoord L y).1 - s₁) + L * ((hexCoord L y).2 - s₂) := by
            rw [norm_vHex1, norm_vHex2,
              abs_of_nonneg (mul_nonneg (le_of_lt hL) (sub_nonneg.mpr (le_of_lt hy.1.1))),
              abs_of_nonneg (mul_nonneg (le_of_lt hL) (sub_nonneg.mpr (le_of_lt hy.2.1)))]
            ring
        _ < L * ε + L * ε := by nlinarith [hy.1.2, hy.2.2]
        _ ≤ r / 2 := by linarith
        _ < r := by linarith
    have hd := hr hdist
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.1]
  have hU_vol_ne_top : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_hexCell_ne_top hL) (measure_mono hU_sub)
  have hU_vol_pos : 0 < (volume U).toReal :=
    ENNReal.toReal_pos (ne_of_gt (hU_open.measure_pos volume hU_nonempty)) hU_vol_ne_top
  have hle1 : (h ((L * s₁) • vHex1 + (L * s₂) • vHex2) / 2) * (volume U).toReal ≤ ∫ y in U, h y := by
    have hconst : (∫ _ in U, h ((L * s₁) • vHex1 + (L * s₂) • vHex2) / 2) =
        (h ((L * s₁) • vHex1 + (L * s₂) • vHex2) / 2) * (volume U).toReal := by
      rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on
      ((continuous_integrableOn_hexCell hL continuous_const).mono_set hU_sub)
      ((continuous_integrableOn_hexCell hL hh_cont).mono_set hU_sub)
      hU_open.measurableSet hU_ge
  have hle2 : (∫ y in U, h y) ≤ ∫ y in hexCell L, h y :=
    setIntegral_mono_set (continuous_integrableOn_hexCell hL hh_cont)
      (Eventually.of_forall hh_nonneg) (Eventually.of_forall fun _ hy => hU_sub hy)
  have hprod_pos : 0 < (h ((L * s₁) • vHex1 + (L * s₂) • vHex2) / 2) * (volume U).toReal := by
    positivity
  linarith

private lemma eq_zero_of_hexPeriodic_eq_zero_on_hexCell {L : ℝ} (hL : 0 < L)
    {g : Euc 2 → ℝ} (hg_per : IsHexPeriodic L g) (hg_cell : ∀ z ∈ hexCell L, g z = 0) :
    ∀ z : Euc 2, g z = 0 := by
  intro z
  set n₁ : ℤ := Int.floor (hexCoord L z).1
  set n₂ : ℤ := Int.floor (hexCoord L z).2
  set z' : Euc 2 := z + L • hexLatticeVec (-n₁) (-n₂)
  have hz' : z' ∈ hexCell L := by
    rw [mem_hexCell_iff hL, hexCoord_add_lattice hL]
    simp only [Int.cast_neg]
    exact ⟨⟨by linarith [Int.floor_le (hexCoord L z).1],
        by linarith [Int.lt_floor_add_one (hexCoord L z).1]⟩,
      ⟨by linarith [Int.floor_le (hexCoord L z).2],
        by linarith [Int.lt_floor_add_one (hexCoord L z).2]⟩⟩
  rw [← hg_per z (-n₁) (-n₂)]
  exact hg_cell z' hz'

private lemma cauchy_schwarz_hexCell {L : ℝ} (hL : 0 < L)
    {f g : Euc 2 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ z in hexCell L, f z * g z) ≤
      Real.sqrt (∫ z in hexCell L, (f z) ^ 2) * Real.sqrt (∫ z in hexCell L, (g z) ^ 2) := by
  set A := ∫ z in hexCell L, (f z) ^ 2
  set B := ∫ z in hexCell L, f z * g z
  set C := ∫ z in hexCell L, (g z) ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hf2 : IntegrableOn (fun z => (f z) ^ 2) (hexCell L) volume :=
    continuous_integrableOn_hexCell hL (hf.pow 2)
  have hfg : IntegrableOn (fun z => f z * g z) (hexCell L) volume :=
    continuous_integrableOn_hexCell hL (hf.mul hg)
  have hg2 : IntegrableOn (fun z => (g z) ^ 2) (hexCell L) volume :=
    continuous_integrableOn_hexCell hL (hg.pow 2)
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hnn : 0 ≤ ∫ z in hexCell L, (t * f z - g z) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun z => (t * f z - g z) ^ 2) =
        fun z => (t ^ 2 * (f z) ^ 2 - (2 * t) * (f z * g z)) + (g z) ^ 2 := by
      ext z; ring
    have h1_int : IntegrableOn (fun z => t ^ 2 * (f z) ^ 2) (hexCell L) volume :=
      hf2.const_mul (t ^ 2)
    have h2_int : IntegrableOn (fun z => (2 * t) * (f z * g z)) (hexCell L) volume :=
      hfg.const_mul (2 * t)
    have h12_int : IntegrableOn (fun z => t ^ 2 * (f z) ^ 2 - (2 * t) * (f z * g z))
        (hexCell L) volume := h1_int.sub h2_int
    rw [hexp, integral_add h12_int hg2, integral_sub h1_int h2_int,
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hB2 : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · by_cases hB0 : B = 0
      · simp [hB0, hA0]
      · have h := hq ((C + 1) / (2 * B))
        rw [hA0] at h
        have hcalc : (2 * ((C + 1) / (2 * B))) * B = C + 1 := by field_simp
        linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h := hq (B / A)
      have hcalc : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
        field_simp; ring
      rw [hcalc] at h
      have := (div_nonneg_iff.mp h).resolve_right (by intro ⟨_, hle⟩; linarith)
      linarith
  calc B ≤ |B| := le_abs_self B
    _ = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hB2
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

private lemma l2av_add_le {L : ℝ} (hL : 0 < L)
    {f g : Euc 2 → Euc 2} (hf : Continuous f) (hg : Continuous g) :
    Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖f z + g z‖ ^ 2)) ≤
      Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖f z‖ ^ 2)) +
      Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖g z‖ ^ 2)) := by
  have hV : 0 ≤ (volume (hexCell L)).toReal⁻¹ := inv_nonneg.mpr (le_of_lt (vol_hexCell_pos hL))
  set If := ∫ z in hexCell L, ‖f z‖ ^ 2
  set Ig := ∫ z in hexCell L, ‖g z‖ ^ 2
  have hIf : 0 ≤ If := integral_nonneg fun _ => sq_nonneg _
  have hIg : 0 ≤ Ig := integral_nonneg fun _ => sq_nonneg _
  have hmono : (∫ z in hexCell L, ‖f z + g z‖ ^ 2) ≤ (Real.sqrt If + Real.sqrt Ig) ^ 2 := by
    have hpt : ∀ z, ‖f z + g z‖ ^ 2 ≤ (‖f z‖ ^ 2 + 2 * (‖f z‖ * ‖g z‖)) + ‖g z‖ ^ 2 := by
      intro z
      have := norm_add_le (f z) (g z)
      nlinarith [norm_nonneg (f z + g z), norm_nonneg (f z), norm_nonneg (g z)]
    have hf2 : IntegrableOn (fun z => ‖f z‖ ^ 2) (hexCell L) volume :=
      continuous_integrableOn_hexCell hL (hf.norm.pow 2)
    have hfg : IntegrableOn (fun z => ‖f z‖ * ‖g z‖) (hexCell L) volume :=
      continuous_integrableOn_hexCell hL (hf.norm.mul hg.norm)
    have hg2 : IntegrableOn (fun z => ‖g z‖ ^ 2) (hexCell L) volume :=
      continuous_integrableOn_hexCell hL (hg.norm.pow 2)
    have h2fg : IntegrableOn (fun z => 2 * (‖f z‖ * ‖g z‖)) (hexCell L) volume := hfg.const_mul 2
    have hf2fg : IntegrableOn (fun z => ‖f z‖ ^ 2 + 2 * (‖f z‖ * ‖g z‖)) (hexCell L) volume :=
      hf2.add h2fg
    have hfg_sum : IntegrableOn (fun z => ‖f z + g z‖ ^ 2) (hexCell L) volume :=
      continuous_integrableOn_hexCell hL ((hf.add hg).norm.pow 2)
    have hrhs_int : IntegrableOn (fun z => (‖f z‖ ^ 2 + 2 * (‖f z‖ * ‖g z‖)) + ‖g z‖ ^ 2)
        (hexCell L) volume := hf2fg.add hg2
    have hle := integral_mono hfg_sum hrhs_int hpt
    rw [integral_add hf2fg hg2, integral_add hf2 h2fg, integral_const_mul] at hle
    have hcs := cauchy_schwarz_hexCell hL hf.norm hg.norm
    have hsf : Real.sqrt If ^ 2 = If := Real.sq_sqrt hIf
    have hsg : Real.sqrt Ig ^ 2 = Ig := Real.sq_sqrt hIg
    nlinarith
  calc Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖f z + g z‖ ^ 2))
      ≤ Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (Real.sqrt If + Real.sqrt Ig) ^ 2) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmono hV)
    _ = Real.sqrt (volume (hexCell L)).toReal⁻¹ * Real.sqrt ((Real.sqrt If + Real.sqrt Ig) ^ 2) :=
        Real.sqrt_mul hV _
    _ = Real.sqrt (volume (hexCell L)).toReal⁻¹ * (Real.sqrt If + Real.sqrt Ig) := by
        rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    _ = Real.sqrt ((volume (hexCell L)).toReal⁻¹ * If) +
        Real.sqrt ((volume (hexCell L)).toReal⁻¹ * Ig) := by
        rw [mul_add, ← Real.sqrt_mul hV If, ← Real.sqrt_mul hV Ig]

private lemma l2av_const_vec {L : ℝ} (hL : 0 < L) (v : Euc 2) :
    Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ _ in hexCell L, ‖v‖ ^ 2)) = ‖v‖ := by
  have hV : (volume (hexCell L)).toReal ≠ 0 := ne_of_gt (vol_hexCell_pos hL)
  rw [setIntegral_const, Measure.real_def, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hV, one_mul,
    Real.sqrt_sq (norm_nonneg v)]

private lemma l2av_pointwise_mul_le {L : ℝ} (hL : 0 < L)
    {f g : Euc 2 → Euc 2} (hf : Continuous f) (hg : Continuous g)
    {M : ℝ} (hM : 0 ≤ M) (hfg : ∀ z, ‖f z‖ ≤ M * ‖g z‖) :
    Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖f z‖ ^ 2)) ≤
      M * Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖g z‖ ^ 2)) := by
  have hV : 0 ≤ (volume (hexCell L)).toReal⁻¹ := inv_nonneg.mpr (le_of_lt (vol_hexCell_pos hL))
  have hpt : ∀ z, ‖f z‖ ^ 2 ≤ M ^ 2 * ‖g z‖ ^ 2 := by
    intro z
    have := hfg z
    nlinarith [norm_nonneg (f z), norm_nonneg (g z)]
  have hle : (∫ z in hexCell L, ‖f z‖ ^ 2) ≤ M ^ 2 * (∫ z in hexCell L, ‖g z‖ ^ 2) := by
    rw [← integral_const_mul]
    exact integral_mono (continuous_integrableOn_hexCell hL (hf.norm.pow 2))
      ((continuous_integrableOn_hexCell hL (hg.norm.pow 2)).const_mul (M ^ 2)) hpt
  calc Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖f z‖ ^ 2))
      ≤ Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (M ^ 2 * (∫ z in hexCell L, ‖g z‖ ^ 2))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hV)
    _ = Real.sqrt (M ^ 2 * ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖g z‖ ^ 2))) := by
        ring_nf
    _ = Real.sqrt (M ^ 2) * Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖g z‖ ^ 2)) :=
        Real.sqrt_mul (sq_nonneg M) _
    _ = M * Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖g z‖ ^ 2)) := by
        rw [Real.sqrt_sq hM]

private lemma l2av_energy_bound {L lam : ℝ} (hL : 0 < L) (hlam : 0 < lam)
    {B : Euc 2 → Mat 2} (hB_s : IsSmoothMat B) (hB_p : IsHexPeriodic L B)
    (hB_ell : ∀ z ξ, lam * ‖ξ‖ ^ 2 ≤ quadForm (B z) ξ)
    {u : Euc 2 → ℝ} (hu_s : ContDiff ℝ ∞ u) (hu_p : IsHexPeriodic L u)
    {F : Euc 2 → Euc 2} (hF_s : ContDiff ℝ ∞ F) (hF_p : IsHexPeriodic L F)
    (heq : ∀ z, divVec (fun w => (Matrix.toEuclideanLin (B w)) (gradVec u w) + F w) z = 0) :
    lam * Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖gradVec u z‖ ^ 2)) ≤
      Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖F z‖ ^ 2)) := by
  have hG_s : ContDiff ℝ ∞ (fun w => (Matrix.toEuclideanLin (B w)) (gradVec u w) + F w) :=
    (contDiff_mat_mul_vec hB_s (contDiff_gradVec hu_s)).add hF_s
  have hG_p : IsHexPeriodic L (fun w => (Matrix.toEuclideanLin (B w)) (gradVec u w) + F w) := by
    intro y n₁ n₂
    simp only [hB_p y n₁ n₂, isHexPeriodic_gradVec hu_s hu_p y n₁ n₂, hF_p y n₁ n₂]
  have hibp := ibp_hexCell hL hG_s hG_p hu_s hu_p
  simp only [heq, zero_mul, integral_zero] at hibp
  have hzero : (∫ z in hexCell L,
      inner ℝ ((Matrix.toEuclideanLin (B z)) (gradVec u z) + F z) (gradVec u z)) = 0 := by
    linarith
  have hgu_cont : Continuous (gradVec u) := (contDiff_gradVec hu_s).continuous
  have hBgu_cont : Continuous (fun z => (Matrix.toEuclideanLin (B z)) (gradVec u z)) :=
    (contDiff_mat_mul_vec hB_s (contDiff_gradVec hu_s)).continuous
  have h1_int : IntegrableOn (fun z => inner ℝ ((Matrix.toEuclideanLin (B z)) (gradVec u z)) (gradVec u z))
      (hexCell L) volume :=
    continuous_integrableOn_hexCell hL (hBgu_cont.inner hgu_cont)
  have h2_int : IntegrableOn (fun z => inner ℝ (F z) (gradVec u z)) (hexCell L) volume :=
    continuous_integrableOn_hexCell hL (hF_s.continuous.inner hgu_cont)
  have hsplit : (fun z => inner ℝ ((Matrix.toEuclideanLin (B z)) (gradVec u z) + F z) (gradVec u z)) =
      fun z => inner ℝ ((Matrix.toEuclideanLin (B z)) (gradVec u z)) (gradVec u z) +
        inner ℝ (F z) (gradVec u z) := by
    ext z; exact inner_add_left _ _ _
  rw [hsplit, integral_add h1_int h2_int] at hzero
  have hlow : lam * (∫ z in hexCell L, ‖gradVec u z‖ ^ 2) ≤
      ∫ z in hexCell L, inner ℝ ((Matrix.toEuclideanLin (B z)) (gradVec u z)) (gradVec u z) := by
    rw [← integral_const_mul]
    exact integral_mono ((continuous_integrableOn_hexCell hL (hgu_cont.norm.pow 2)).const_mul lam)
      h1_int (fun z => by rw [inner_toEuclideanLin_eq_quadForm]; exact hB_ell z (gradVec u z))
  have hhigh : -(∫ z in hexCell L, inner ℝ (F z) (gradVec u z)) ≤
      ∫ z in hexCell L, ‖F z‖ * ‖gradVec u z‖ := by
    rw [← integral_neg]
    exact integral_mono h2_int.neg
      (continuous_integrableOn_hexCell hL (hF_s.continuous.norm.mul hgu_cont.norm))
      (fun z => by
        have := abs_real_inner_le_norm (F z) (gradVec u z)
        linarith [(abs_le.mp this).1])
  have hcs := cauchy_schwarz_hexCell hL hF_s.continuous.norm hgu_cont.norm
  set Iu := ∫ z in hexCell L, ‖gradVec u z‖ ^ 2
  set IF := ∫ z in hexCell L, ‖F z‖ ^ 2
  have hIu_nn : 0 ≤ Iu := integral_nonneg fun _ => sq_nonneg _
  have hbound : lam * Iu ≤ Real.sqrt IF * Real.sqrt Iu := by linarith
  have hsqrt_le : lam * Real.sqrt Iu ≤ Real.sqrt IF := by
    by_cases h0 : Real.sqrt Iu = 0
    · rw [h0, mul_zero]; exact Real.sqrt_nonneg _
    · have hpos : 0 < Real.sqrt Iu := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hsq : Iu = Real.sqrt Iu * Real.sqrt Iu := (Real.mul_self_sqrt hIu_nn).symm
      rw [hsq] at hbound
      nlinarith
  have hV : 0 ≤ (volume (hexCell L)).toReal⁻¹ := inv_nonneg.mpr (le_of_lt (vol_hexCell_pos hL))
  rw [Real.sqrt_mul hV Iu, Real.sqrt_mul hV IF]
  have := mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg (volume (hexCell L)).toReal⁻¹)
  linarith

private lemma coord_integral_eq {L : ℝ} (hL : 0 < L)
    {F : Euc 2 → Euc 2} (hF : Continuous F) (i : Fin 2) :
    (∫ z in hexCell L, F z) i = ∫ z in hexCell L, F z i := by
  have h := (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ).integral_comp_comm
    (continuous_integrableOn_hexCell hL hF)
  simpa [Function.comp_def] using h.symm

private lemma integral_perpGrad_hexCell_eq_zero {L : ℝ} (hL : 0 < L)
    {ψ : Euc 2 → ℝ} (hψ_s : ContDiff ℝ ∞ ψ) (hψ_p : IsHexPeriodic L ψ) :
    (∫ z in hexCell L, perpGrad ψ z) = 0 := by
  have hgrad := integral_gradVec_hexCell_eq_zero hL hψ_s hψ_p
  ext i
  rw [coord_integral_eq hL (contDiff_perpGrad hψ_s).continuous i]
  fin_cases i <;> dsimp
  · have heq : (fun z => perpGrad ψ z 0) = fun z => -(gradVec ψ z 1) := by
      ext z; rw [perpGrad_apply_zero, gradVec_apply]
    rw [heq, integral_neg, ← coord_integral_eq hL (contDiff_gradVec hψ_s).continuous 1, hgrad]
    simp
  · have heq : (fun z => perpGrad ψ z 1) = fun z => gradVec ψ z 0 := by
      ext z; rw [perpGrad_apply_one, gradVec_apply]
    rw [heq, ← coord_integral_eq hL (contDiff_gradVec hψ_s).continuous 0, hgrad]
    simp

private lemma l2av_stream_bound {L : ℝ} (hL : 0 < L)
    {ψ : Euc 2 → ℝ} (hψ_s : ContDiff ℝ ∞ ψ) (hψ_p : IsHexPeriodic L ψ)
    {F : Euc 2 → Euc 2} (hF_cont : Continuous F) (c : Euc 2)
    (heq : ∀ z, perpGrad ψ z = F z - c) :
    Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖gradVec ψ z‖ ^ 2)) ≤
      Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖F z‖ ^ 2)) := by
  have hV : 0 ≤ (volume (hexCell L)).toReal⁻¹ := inv_nonneg.mpr (le_of_lt (vol_hexCell_pos hL))
  have hmean : (∫ z in hexCell L, (F z - c)) = 0 := by
    have hfun : (fun z => F z - c) = perpGrad ψ := funext fun z => (heq z).symm
    rw [hfun]
    exact integral_perpGrad_hexCell_eq_zero hL hψ_s hψ_p
  have hFc_cont : Continuous (fun z => F z - c) := hF_cont.sub continuous_const
  have hcross : (∫ z in hexCell L, inner ℝ (F z - c) c) = 0 := by
    have hfun : (fun z => inner ℝ (F z - c) c) =
        fun z => (F z - c) 0 * c 0 + (F z - c) 1 * c 1 := by
      ext z; exact euc2_inner_eq _ _
    have hc0 : IntegrableOn (fun z => (F z - c) 0 * c 0) (hexCell L) volume :=
      (continuous_integrableOn_hexCell hL
        (continuous_euc_coord hFc_cont 0)).mul_const (c 0)
    have hc1 : IntegrableOn (fun z => (F z - c) 1 * c 1) (hexCell L) volume :=
      (continuous_integrableOn_hexCell hL
        (continuous_euc_coord hFc_cont 1)).mul_const (c 1)
    rw [hfun, integral_add hc0 hc1, integral_mul_const, integral_mul_const,
      ← coord_integral_eq hL hFc_cont 0,
      ← coord_integral_eq hL hFc_cont 1, hmean]
    simp
  have hpt : (fun z => ‖gradVec ψ z‖ ^ 2) =
      fun z => (‖F z‖ ^ 2 - 2 * inner ℝ (F z - c) c) - ‖c‖ ^ 2 := by
    ext z
    rw [← norm_perpGrad_eq_norm_gradVec, heq z, euc2_norm_sq, euc2_norm_sq, euc2_norm_sq,
      euc2_inner_eq]
    simp only [PiLp.sub_apply]
    ring
  have hle : (∫ z in hexCell L, ‖gradVec ψ z‖ ^ 2) ≤ ∫ z in hexCell L, ‖F z‖ ^ 2 := by
    have hF2 : IntegrableOn (fun z => ‖F z‖ ^ 2) (hexCell L) volume :=
      continuous_integrableOn_hexCell hL (hF_cont.norm.pow 2)
    have hinner_cont : Continuous (fun z => inner ℝ (F z - c) c) :=
      hFc_cont.inner continuous_const
    have hFc : IntegrableOn (fun z => 2 * inner ℝ (F z - c) c) (hexCell L) volume :=
      (continuous_integrableOn_hexCell hL hinner_cont).const_mul 2
    have hF2c : IntegrableOn (fun z => ‖F z‖ ^ 2 - 2 * inner ℝ (F z - c) c) (hexCell L) volume :=
      hF2.sub hFc
    rw [hpt, integral_sub hF2c (continuous_integrableOn_hexCell hL continuous_const),
      integral_sub hF2 hFc, integral_const_mul, hcross]
    have hnn : 0 ≤ ∫ _ in hexCell L, ‖c‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    linarith
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hV)

/-! ### Uniqueness of zero-mean periodic correctors & stream functions, and `homMatrix` flux identity -/

private lemma periodic_cell_unique {L : ℝ} (hL : 0 < L)
    {B : Euc 2 → Mat 2} (hB_s : IsSmoothMat B) (hB_p : IsHexPeriodic L B)
    (hB_ell : IsSymmElliptic B (1 / 2) 2) {ξ : Euc 2}
    {φ₁ φ₂ : Euc 2 → ℝ}
    (hφ₁_s : ContDiff ℝ ∞ φ₁) (hφ₁_p : IsHexPeriodic L φ₁) (hφ₁_m : (∫ z in hexCell L, φ₁ z) = 0)
    (hφ₁_eq : ∀ z, divVec (fun w => (Matrix.toEuclideanLin (B w)) (ξ + gradVec φ₁ w)) z = 0)
    (hφ₂_s : ContDiff ℝ ∞ φ₂) (hφ₂_p : IsHexPeriodic L φ₂) (hφ₂_m : (∫ z in hexCell L, φ₂ z) = 0)
    (hφ₂_eq : ∀ z, divVec (fun w => (Matrix.toEuclideanLin (B w)) (ξ + gradVec φ₂ w)) z = 0) :
    φ₁ = φ₂ := by
  set d : Euc 2 → ℝ := fun z => φ₁ z - φ₂ z
  have hd_s : ContDiff ℝ ∞ d := hφ₁_s.sub hφ₂_s
  have hd_p : IsHexPeriodic L d := fun y n₁ n₂ => by simp [d, hφ₁_p y n₁ n₂, hφ₂_p y n₁ n₂]
  have hd_m : (∫ z in hexCell L, d z) = 0 := by
    rw [integral_sub (continuous_integrableOn_hexCell hL hφ₁_s.continuous)
      (continuous_integrableOn_hexCell hL hφ₂_s.continuous), hφ₁_m, hφ₂_m, sub_zero]
  have hd_eq : ∀ z, divVec (fun w => (Matrix.toEuclideanLin (B w)) (gradVec d w) + (0 : Euc 2)) z = 0 := by
    intro z
    have hfun : (fun w => (Matrix.toEuclideanLin (B w)) (gradVec d w) + (0 : Euc 2)) =
        fun w => (Matrix.toEuclideanLin (B w)) (ξ + gradVec φ₁ w) -
          (Matrix.toEuclideanLin (B w)) (ξ + gradVec φ₂ w) := by
      ext w i
      rw [add_zero, gradVec_sub hφ₁_s hφ₂_s w]
      simp only [PiLp.sub_apply, PiLp.add_apply, toEuclideanLin_apply_coord, Fin.sum_univ_two]
      ring
    rw [hfun, divVec_sub
      (contDiff_mat_mul_vec hB_s (contDiff_const.add (contDiff_gradVec hφ₁_s)))
      (contDiff_mat_mul_vec hB_s (contDiff_const.add (contDiff_gradVec hφ₂_s))),
      hφ₁_eq z, hφ₂_eq z, sub_zero]
  have hen := l2av_energy_bound hL (by norm_num : (0 : ℝ) < 1 / 2) hB_s hB_p
    (fun z v => (hB_ell.2 z v).1) hd_s hd_p contDiff_const (fun _ _ _ => rfl) hd_eq
  simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), integral_zero, mul_zero,
    Real.sqrt_zero] at hen
  obtain ⟨C_P, hCP_pos, hCP⟩ := poincare_hexCell
  have hpoinc := hCP L hL d hd_s hd_p hd_m
  have hgrad0 : Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖gradVec d z‖ ^ 2)) = 0 :=
    le_antisymm (by linarith) (Real.sqrt_nonneg _)
  rw [hgrad0, mul_zero] at hpoinc
  have hd2_sqrt0 : Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, (d z) ^ 2)) = 0 := by
    have hL_inv : 0 < L⁻¹ := inv_pos.mpr hL
    have hnn := Real.sqrt_nonneg ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, (d z) ^ 2))
    nlinarith
  have hd2_zero : (∫ z in hexCell L, (d z) ^ 2) = 0 := by
    have hnn : 0 ≤ (volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, (d z) ^ 2) :=
      mul_nonneg (inv_nonneg.mpr (le_of_lt (vol_hexCell_pos hL)))
        (integral_nonneg fun _ => sq_nonneg _)
    have hmul0 : (volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, (d z) ^ 2) = 0 := by
      rw [← Real.sq_sqrt hnn, hd2_sqrt0]; ring
    exact (mul_eq_zero.mp hmul0).resolve_left (inv_ne_zero (ne_of_gt (vol_hexCell_pos hL)))
  have hcell : ∀ z ∈ hexCell L, d z = 0 := fun z hz =>
    sq_eq_zero_iff.mp (eq_zero_on_hexCell_of_integral_eq_zero hL (hd_s.continuous.pow 2)
      (fun _ => sq_nonneg _) hd2_zero z hz)
  funext z
  have := eq_zero_of_hexPeriodic_eq_zero_on_hexCell hL hd_p hcell z
  exact sub_eq_zero.mp this

private lemma torus_stream_unique {L : ℝ} (hL : 0 < L)
    {ψ₁ ψ₂ : Euc 2 → ℝ}
    (hψ₁_s : ContDiff ℝ ∞ ψ₁) (hψ₁_p : IsHexPeriodic L ψ₁) (hψ₁_m : (∫ z in hexCell L, ψ₁ z) = 0)
    (hψ₂_s : ContDiff ℝ ∞ ψ₂) (hψ₂_p : IsHexPeriodic L ψ₂) (hψ₂_m : (∫ z in hexCell L, ψ₂ z) = 0)
    (heq : ∀ z, perpGrad ψ₁ z = perpGrad ψ₂ z) :
    ψ₁ = ψ₂ := by
  set d : Euc 2 → ℝ := fun z => ψ₁ z - ψ₂ z
  have hd_s : ContDiff ℝ ∞ d := hψ₁_s.sub hψ₂_s
  have hd_p : IsHexPeriodic L d := fun y n₁ n₂ => by simp [d, hψ₁_p y n₁ n₂, hψ₂_p y n₁ n₂]
  have hd_m : (∫ z in hexCell L, d z) = 0 := by
    rw [integral_sub (continuous_integrableOn_hexCell hL hψ₁_s.continuous)
      (continuous_integrableOn_hexCell hL hψ₂_s.continuous), hψ₁_m, hψ₂_m, sub_zero]
  have hgrad0 : ∀ z, ‖gradVec d z‖ = 0 := by
    intro z
    rw [← norm_perpGrad_eq_norm_gradVec, perpGrad_sub hψ₁_s hψ₂_s z, heq z, sub_self, norm_zero]
  obtain ⟨C_P, _, hCP⟩ := poincare_hexCell
  have hpoinc := hCP L hL d hd_s hd_p hd_m
  simp only [hgrad0, zero_pow (by norm_num : 2 ≠ 0), integral_zero, mul_zero,
    Real.sqrt_zero] at hpoinc
  have hd2_sqrt0 : Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, (d z) ^ 2)) = 0 := by
    have hL_inv : 0 < L⁻¹ := inv_pos.mpr hL
    have hnn := Real.sqrt_nonneg ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, (d z) ^ 2))
    nlinarith
  have hd2_zero : (∫ z in hexCell L, (d z) ^ 2) = 0 := by
    have hnn : 0 ≤ (volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, (d z) ^ 2) :=
      mul_nonneg (inv_nonneg.mpr (le_of_lt (vol_hexCell_pos hL)))
        (integral_nonneg fun _ => sq_nonneg _)
    have hmul0 : (volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, (d z) ^ 2) = 0 := by
      rw [← Real.sq_sqrt hnn, hd2_sqrt0]; ring
    exact (mul_eq_zero.mp hmul0).resolve_left (inv_ne_zero (ne_of_gt (vol_hexCell_pos hL)))
  have hcell : ∀ z ∈ hexCell L, d z = 0 := fun z hz =>
    sq_eq_zero_iff.mp (eq_zero_on_hexCell_of_integral_eq_zero hL (hd_s.continuous.pow 2)
      (fun _ => sq_nonneg _) hd2_zero z hz)
  funext z
  have := eq_zero_of_hexPeriodic_eq_zero_on_hexCell hL hd_p hcell z
  exact sub_eq_zero.mp this

private lemma homMatrix_flux_mean_zero (hPDE : ClassicalEllipticPDE)
    {L : ℝ} (hL : 0 < L)
    {B : Euc 2 → Mat 2} (hB_s : IsSmoothMat B) (hB_p : IsHexPeriodic L B)
    (hB_ell : IsSymmElliptic B (1 / 2) 2) (k : Fin 2)
    {χ : Euc 2 → ℝ} (hχ_s : ContDiff ℝ ∞ χ) (hχ_p : IsHexPeriodic L χ)
    (hχ_m : (∫ z in hexCell L, χ z) = 0)
    (hχ_eq : ∀ z, divVec (fun w => (Matrix.toEuclideanLin (B w))
      (EuclideanSpace.single k 1 + gradVec χ w)) z = 0) :
    (∫ z in hexCell L,
      ((Matrix.toEuclideanLin (B z)) (EuclideanSpace.single k 1 + gradVec χ z) -
        (Matrix.toEuclideanLin (homMatrix hPDE L B)) (EuclideanSpace.single k 1))) = 0 := by
  set F : Euc 2 → Euc 2 := fun z =>
    (Matrix.toEuclideanLin (B z)) (EuclideanSpace.single k 1 + gradVec χ z)
  set c : Euc 2 := (Matrix.toEuclideanLin (homMatrix hPDE L B)) (EuclideanSpace.single k 1)
  have hF_cont : Continuous F :=
    (contDiff_mat_mul_vec hB_s (contDiff_const.add (contDiff_gradVec hχ_s))).continuous
  have hcond : 0 < L ∧ IsSmoothMat B ∧ IsHexPeriodic L B ∧ IsSymmElliptic B (1 / 2) 2 :=
    ⟨hL, hB_s, hB_p, hB_ell⟩
  have hV : (volume (hexCell L)).toReal ≠ 0 := ne_of_gt (vol_hexCell_pos hL)
  have hFc_cont : Continuous (fun z => F z - c) := hF_cont.sub continuous_const
  ext i
  change (∫ z in hexCell L, (F z - c)) i = (0 : Euc 2) i
  rw [coord_integral_eq hL hFc_cont i]
  have hsub : (fun z => (F z - c) i) = fun z => F z i - c i := by ext z; rfl
  rw [hsub, integral_sub
    (continuous_integrableOn_hexCell hL (continuous_euc_coord hF_cont i))
    (continuous_integrableOn_hexCell hL continuous_const),
    setIntegral_const, Measure.real_def, smul_eq_mul]
  have hci : c i = (volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, F z i) := by
    simp only [c, toEuclideanLin_single_coord, homMatrix, dif_pos hcond, Matrix.of_apply]
    have hspec := Classical.choose_spec
      (hPDE.periodic_cell_exists L hL B hB_s hB_p hB_ell (EuclideanSpace.single k (1 : ℝ)))
    have huniq : Classical.choose
        (hPDE.periodic_cell_exists L hL B hB_s hB_p hB_ell (EuclideanSpace.single k (1 : ℝ))) = χ :=
      periodic_cell_unique hL hB_s hB_p hB_ell hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2
        hχ_s hχ_p hχ_m hχ_eq
    rw [huniq]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun z => inner_single_one i (F z))
  rw [hci, ← mul_assoc, mul_inv_cancel₀ hV, one_mul, sub_self]
  simp

/-! ### Differentiating zero-mean parametric functions under the integral sign -/

private lemma integral_deriv_hexCell_eq_zero {L : ℝ} (hL : 0 < L)
    {φ : ℝ × Euc 2 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hmean : ∀ s : ℝ, (∫ z in hexCell L, φ (s, z)) = 0) (θ : ℝ) :
    (∫ z in hexCell L, deriv (fun s => φ (s, z)) θ) = 0 := by
  let h : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hh_pos : ∀ n, 0 < h n := fun n => inv_pos.mpr (by positivity)
  have hh_le : ∀ n, h n ≤ 1 := fun n => by
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact inv_le_one_of_one_le₀ this
  have hh_lim : Tendsto h atTop (𝓝 0) := by
    simpa [h, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let F : ℕ → Euc 2 → ℝ := fun n z => (φ (θ + h n, z) - φ (θ, z)) / h n
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (hexCell L)) := fun n =>
    (((hφ.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (hφ.continuous.comp (continuous_const.prodMk continuous_id))).div_const _).aestronglyMeasurable
  have hF_int : ∀ n, (∫ z in hexCell L, F n z) = 0 := by
    intro n
    simp only [F, integral_div]
    have hi1 : IntegrableOn (fun z => φ (θ + h n, z)) (hexCell L) volume :=
      continuous_integrableOn_hexCell hL (hφ.continuous.comp (continuous_const.prodMk continuous_id))
    have hi2 : IntegrableOn (fun z => φ (θ, z)) (hexCell L) volume :=
      continuous_integrableOn_hexCell hL (hφ.continuous.comp (continuous_const.prodMk continuous_id))
    rw [integral_sub hi1 hi2, hmean (θ + h n), hmean θ, sub_self, zero_div]
  let K : Set (ℝ × Euc 2) := Set.Icc θ (θ + 1) ×ˢ Metric.closedBall (0 : Euc 2) (2 * L)
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall (0 : Euc 2) (2 * L))
  have hK_ne : K.Nonempty := ⟨(θ, 0), ⟨left_mem_Icc.mpr (by linarith),
    Metric.mem_closedBall_self (by positivity)⟩⟩
  let D : ℝ × Euc 2 → ℝ := fun p => ‖fderiv ℝ φ p (1, 0)‖
  have hD_cont : Continuous D := (contDiff_fderiv_apply hφ (1, 0)).continuous.norm
  obtain ⟨p₀, _, hp₀⟩ := hK_comp.exists_isMaxOn hK_ne hD_cont.continuousOn
  set M : ℝ := D p₀
  have hbound : ∀ n, ∀ᵐ z ∂(volume.restrict (hexCell L)), ‖F n z‖ ≤ M := by
    intro n
    refine ae_restrict_of_forall_mem (measurableSet_hexCell hL) fun z hz => ?_
    have hz_ball : z ∈ Metric.closedBall (0 : Euc 2) (2 * L) := hexCell_subset_closedBall hL hz
    have hline : ContDiff ℝ ∞ (fun s : ℝ => φ (s, z)) :=
      hφ.comp (contDiff_id.prodMk contDiff_const)
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun s => φ (s, z))
      (by linarith [hh_pos n] : θ < θ + h n)
      hline.continuous.continuousOn
      (contDiff_differentiable hline).differentiableOn
    have hF_eq : F n z = deriv (fun s => φ (s, z)) c := by
      simp only [F]
      rw [hslope]
      ring_nf
    rw [hF_eq, deriv_fst_eq hφ c z]
    have hcK : (c, z) ∈ K := ⟨⟨le_of_lt hc.1, by linarith [hc.2, hh_le n]⟩, hz_ball⟩
    exact hp₀ hcK
  have hpt_lim : ∀ᵐ z ∂(volume.restrict (hexCell L)),
      Tendsto (fun n => F n z) atTop (𝓝 (deriv (fun s => φ (s, z)) θ)) := by
    refine Eventually.of_forall fun z => ?_
    have hline : ContDiff ℝ ∞ (fun s : ℝ => φ (s, z)) :=
      hφ.comp (contDiff_id.prodMk contDiff_const)
    have hd : HasDerivAt (fun s => φ (s, z)) (deriv (fun s => φ (s, z)) θ) θ :=
      (contDiff_differentiable hline θ).hasDerivAt
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
    have hh_nhds : Tendsto h atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hh_lim, Eventually.of_forall fun n => ne_of_gt (hh_pos n)⟩
    have hcomp := hslope.comp hh_nhds
    refine hcomp.congr fun n => ?_
    simp only [Function.comp_apply, smul_eq_mul, F]
    ring
  have hlim := tendsto_integral_of_dominated_convergence (fun _ : Euc 2 => M)
    hF_meas (continuous_integrableOn_hexCell hL continuous_const) hbound hpt_lim
  have hlim0 : Tendsto (fun n => ∫ z in hexCell L, F n z) atTop (𝓝 0) := by
    simpa [hF_int] using tendsto_const_nhds (x := (0 : ℝ)) (f := atTop)
  exact tendsto_nhds_unique hlim hlim0

private noncomputable def toEuc1 (θ : ℝ) : Euc 1 :=
  θ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private lemma toEuc1_zero (θ : ℝ) : toEuc1 θ 0 = θ := by
  simp [toEuc1]

private lemma contDiff_toEuc1 : ContDiff ℝ ∞ toEuc1 :=
  contDiff_id.smul contDiff_const

private lemma corrector_bound_deriv
    {C_P : ℝ} (hCP_pos : 0 < C_P)
    (hCP : ∀ L : ℝ, 0 < L → ∀ f : Euc 2 → ℝ, ContDiff ℝ ∞ f → IsHexPeriodic L f →
      (∫ z in hexCell L, f z) = 0 →
      L⁻¹ * Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, (f z) ^ 2)) ≤
        C_P * Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖gradVec f z‖ ^ 2)))
    {L₁ : ℕ} (hL₁_pos : (0 : ℝ) < (L₁ : ℝ))
    {A₁ : Euc 2 → Mat 2} {η : ℝ} (hη_pos : 0 < η)
    (hA₁_s : IsSmoothMat A₁) (hA₁_p : IsHexPeriodic (L₁ : ℝ) A₁)
    (k : Fin 2)
    {Abar : ℝ → Mat 2} (hAbar_s : ∀ i j, ContDiff ℝ ∞ (fun θ => Abar θ i j))
    {χ₁θ ψ₁θ : ℝ → Euc 2 → ℝ}
    (hχ₁θ_pair_s : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => χ₁θ p.1 p.2))
    (hψ₁θ_pair_s : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => ψ₁θ p.1 p.2))
    (hχ₁θ_p : ∀ θ, IsHexPeriodic (L₁ : ℝ) (χ₁θ θ))
    (hψ₁θ_p : ∀ θ, IsHexPeriodic (L₁ : ℝ) (ψ₁θ θ))
    (hχ₁θ_m : ∀ θ, (∫ z in hexCell (L₁ : ℝ), χ₁θ θ z) = 0)
    (hψ₁θ_m : ∀ θ, (∫ z in hexCell (L₁ : ℝ), ψ₁θ θ z) = 0)
    (hBθ_s : ∀ θ, IsSmoothMat (fun z => A₁ z + η • radialMat θ))
    (hBθ_p : ∀ θ, IsHexPeriodic (L₁ : ℝ) (fun z => A₁ z + η • radialMat θ))
    (hBθ_ell_all : ∀ θ,
      IsSymmElliptic (fun z => A₁ z + η • radialMat θ) (3 / 4) (5 / 4) ∧
      IsSymmElliptic (fun z => A₁ z + η • radialMat θ) (1 / 2) 2 ∧
      ∀ z ξ, ‖(Matrix.toEuclideanLin (A₁ z + η • radialMat θ)) ξ‖ ≤ (5 / 4 : ℝ) * ‖ξ‖)
    (hχ₁θ_eq : ∀ θ z,
      divVec (fun w => (Matrix.toEuclideanLin (A₁ w + η • radialMat θ))
        (EuclideanSpace.single k (1 : ℝ) + gradVec (χ₁θ θ) w)) z = 0)
    (hψ₁θ_eq : ∀ θ z,
      (Matrix.toEuclideanLin (A₁ z + η • radialMat θ)) (EuclideanSpace.single k (1 : ℝ) + gradVec (χ₁θ θ) z) -
        (Matrix.toEuclideanLin (Abar θ)) (EuclideanSpace.single k (1 : ℝ)) = perpGrad (ψ₁θ θ) z)
    (hgrad_χ₁θ_pair_s : ∀ j : Fin 2, ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => gradVec (χ₁θ p.1) p.2 j))
    (hek_grad_χ₁θ_le : ∀ θ : ℝ,
      Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ *
        (∫ z in hexCell (L₁ : ℝ), ‖EuclideanSpace.single k (1 : ℝ) + gradVec (χ₁θ θ) z‖ ^ 2)) ≤ 3) :
    ∀ θ : ℝ,
      Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), ‖gradVec (fun z => deriv (fun s => χ₁θ s z) θ) z‖ ^ 2)) +
      Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), ‖gradVec (fun z => deriv (fun s => ψ₁θ s z) θ) z‖ ^ 2)) +
      (L₁ : ℝ)⁻¹ * (Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), (deriv (fun s => χ₁θ s z) θ) ^ 2)) +
        Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), (deriv (fun s => ψ₁θ s z) θ) ^ 2))) ≤
        24 * (1 + C_P) * η := by
  intro θ
  set ek : Euc 2 := EuclideanSpace.single k (1 : ℝ)
  have hχ₁θ_z_s : ∀ s : ℝ, ContDiff ℝ ∞ (χ₁θ s) := fun s =>
    hχ₁θ_pair_s.comp (contDiff_const.prodMk contDiff_id)
  set uθ : Euc 2 → ℝ := fun z => deriv (fun s => χ₁θ s z) θ
  set vθ : Euc 2 → ℝ := fun z => deriv (fun s => ψ₁θ s z) θ
  have huθ_s : ContDiff ℝ ∞ uθ := by
    have heq : uθ = fun z => fderiv ℝ (fun p : ℝ × Euc 2 => χ₁θ p.1 p.2) (θ, z) (1, 0) :=
      funext fun z => deriv_fst_eq hχ₁θ_pair_s θ z
    rw [heq]
    exact (contDiff_fderiv_apply hχ₁θ_pair_s (1, 0)).comp (contDiff_const.prodMk contDiff_id)
  have hvθ_s : ContDiff ℝ ∞ vθ := by
    have heq : vθ = fun z => fderiv ℝ (fun p : ℝ × Euc 2 => ψ₁θ p.1 p.2) (θ, z) (1, 0) :=
      funext fun z => deriv_fst_eq hψ₁θ_pair_s θ z
    rw [heq]
    exact (contDiff_fderiv_apply hψ₁θ_pair_s (1, 0)).comp (contDiff_const.prodMk contDiff_id)
  have huθ_p : IsHexPeriodic (L₁ : ℝ) uθ :=
    isHexPeriodic_deriv_fst (φ := fun p : ℝ × Euc 2 => χ₁θ p.1 p.2) hχ₁θ_p θ
  have hvθ_p : IsHexPeriodic (L₁ : ℝ) vθ :=
    isHexPeriodic_deriv_fst (φ := fun p : ℝ × Euc 2 => ψ₁θ p.1 p.2) hψ₁θ_p θ
  have huθ_m : (∫ z in hexCell (L₁ : ℝ), uθ z) = 0 :=
    integral_deriv_hexCell_eq_zero hL₁_pos hχ₁θ_pair_s hχ₁θ_m θ
  have hvθ_m : (∫ z in hexCell (L₁ : ℝ), vθ z) = 0 :=
    integral_deriv_hexCell_eq_zero hL₁_pos hψ₁θ_pair_s hψ₁θ_m θ
  let G : ℝ × Euc 2 → Euc 2 := fun p =>
    (Matrix.toEuclideanLin (A₁ p.2 + η • radialMat p.1)) (ek + gradVec (χ₁θ p.1) p.2)
  have hG_s : ContDiff ℝ ∞ G := by
    refine contDiff_euc2_of_coords fun i => ?_
    have heq : (fun p : ℝ × Euc 2 => G p i) = fun p =>
        (A₁ p.2 i 0 + η * radialMat p.1 i 0) * (ek 0 + gradVec (χ₁θ p.1) p.2 0) +
        (A₁ p.2 i 1 + η * radialMat p.1 i 1) * (ek 1 + gradVec (χ₁θ p.1) p.2 1) := by
      ext p
      simp only [G, toEuclideanLin_apply_coord, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        PiLp.add_apply, Fin.sum_univ_two]
    rw [heq]
    exact ((((hA₁_s i 0).comp contDiff_snd).add (contDiff_const.mul ((radialMat_contDiff i 0).comp contDiff_fst))).mul
        (contDiff_const.add (hgrad_χ₁θ_pair_s 0))).add
      ((((hA₁_s i 1).comp contDiff_snd).add (contDiff_const.mul ((radialMat_contDiff i 1).comp contDiff_fst))).mul
        (contDiff_const.add (hgrad_χ₁θ_pair_s 1)))
  let Fθ : Euc 2 → Euc 2 := fun w =>
    (Matrix.toEuclideanLin (η • radialMatDeriv θ)) (ek + gradVec (χ₁θ θ) w)
  have hFθ_s : ContDiff ℝ ∞ Fθ :=
    contDiff_mat_mul_vec (fun _ _ => contDiff_const) (contDiff_const.add (contDiff_gradVec (hχ₁θ_z_s θ)))
  have hFθ_p : IsHexPeriodic (L₁ : ℝ) Fθ := fun y n₁ n₂ => by
    simp only [Fθ, isHexPeriodic_gradVec (hχ₁θ_z_s θ) (hχ₁θ_p θ) y n₁ n₂]
  have hG_deriv : ∀ w : Euc 2,
      deriv (fun s => G (s, w)) θ =
        (Matrix.toEuclideanLin (A₁ w + η • radialMat θ)) (gradVec uθ w) + Fθ w := by
    intro w
    have hGw_s : ContDiff ℝ ∞ (fun s : ℝ => G (s, w)) :=
      hG_s.comp (contDiff_id.prodMk contDiff_const)
    ext i
    rw [← deriv_coord_eq (contDiff_differentiable hGw_s θ) i]
    have hterm : ∀ j : Fin 2,
        HasDerivAt (fun s => (A₁ w i j + η * radialMat s i j) * (ek j + gradVec (χ₁θ s) w j))
          ((η * radialMatDeriv θ i j) * (ek j + gradVec (χ₁θ θ) w j) +
            (A₁ w i j + η * radialMat θ i j) * gradVec uθ w j) θ := by
      intro j
      have h1 : HasDerivAt (fun s => A₁ w i j + η * radialMat s i j) (η * radialMatDeriv θ i j) θ :=
        ((hasDerivAt_radialMat θ i j).const_mul η).const_add (A₁ w i j)
      have h2d : HasDerivAt (fun s => gradVec (χ₁θ s) w j) (gradVec uθ w j) θ := by
        have hdiff : DifferentiableAt ℝ (fun s => gradVec (χ₁θ s) w j) θ :=
          contDiff_differentiable ((hgrad_χ₁θ_pair_s j).comp (contDiff_id.prodMk contDiff_const)) θ
        have hcomm : deriv (fun s => gradVec (χ₁θ s) w j) θ = gradVec uθ w j := by
          rw [gradVec_apply]
          have hfun : (fun s => gradVec (χ₁θ s) w j) =
              fun s => fderiv ℝ (fun u => χ₁θ s u) w (EuclideanSpace.single j 1) :=
            funext fun s => gradVec_apply (χ₁θ s) w j
          rw [hfun]
          exact deriv_fderiv_comm hχ₁θ_pair_s θ w (EuclideanSpace.single j 1)
        rw [← hcomm]
        exact hdiff.hasDerivAt
      have h2 : HasDerivAt (fun s => ek j + gradVec (χ₁θ s) w j) (gradVec uθ w j) θ :=
        h2d.const_add (ek j)
      exact h1.mul h2
    have hcoord_eq : (fun s => G (s, w) i) =
        (fun s => (A₁ w i 0 + η * radialMat s i 0) * (ek 0 + gradVec (χ₁θ s) w 0)) +
        (fun s => (A₁ w i 1 + η * radialMat s i 1) * (ek 1 + gradVec (χ₁θ s) w 1)) := by
      ext s
      simp only [G, Pi.add_apply, toEuclideanLin_apply_coord, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, PiLp.add_apply, Fin.sum_univ_two]
    rw [hcoord_eq, ((hterm 0).add (hterm 1)).deriv]
    simp only [Fθ, PiLp.add_apply, toEuclideanLin_apply_coord, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_two]
    ring
  have huθ_eq : ∀ z,
      divVec (fun w => (Matrix.toEuclideanLin (A₁ w + η • radialMat θ)) (gradVec uθ w) + Fθ w) z = 0 := by
    intro z
    have hfun : (fun w => (Matrix.toEuclideanLin (A₁ w + η • radialMat θ)) (gradVec uθ w) + Fθ w) =
        fun w => deriv (fun s => G (s, w)) θ := funext fun w => (hG_deriv w).symm
    rw [hfun, ← deriv_divVec_eq hG_s θ z]
    have h0 : (fun s => divVec (fun w => G (s, w)) z) = fun _ => 0 := funext fun s => hχ₁θ_eq s z
    rw [h0, deriv_const]
  have hFθ_le : Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ *
      (∫ z in hexCell (L₁ : ℝ), ‖Fθ z‖ ^ 2)) ≤ 6 * η := by
    have hpt : ∀ z, ‖Fθ z‖ ≤ (2 * η) * ‖ek + gradVec (χ₁θ θ) z‖ := fun z => by
      simp only [Fθ, toEuclideanLin_smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
      have hrad := norm_toEuclideanLin_radialMatDeriv θ (ek + gradVec (χ₁θ θ) z)
      nlinarith only [hrad, hη_pos]
    have hc : Continuous (fun z => ek + gradVec (χ₁θ θ) z) :=
      continuous_const.add (contDiff_gradVec (hχ₁θ_z_s θ)).continuous
    have hmul := l2av_pointwise_mul_le hL₁_pos hFθ_s.continuous hc (by positivity) hpt
    nlinarith only [hmul, hek_grad_χ₁θ_le θ, hη_pos]
  have hgrad_uθ_le : Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ *
      (∫ z in hexCell (L₁ : ℝ), ‖gradVec uθ z‖ ^ 2)) ≤ 8 * η := by
    have hen := l2av_energy_bound hL₁_pos (by norm_num : (0 : ℝ) < 3 / 4)
      (hBθ_s θ) (hBθ_p θ) (fun z v => ((hBθ_ell_all θ).1.2 z v).1)
      huθ_s huθ_p hFθ_s hFθ_p huθ_eq
    linarith only [hen, hFθ_le]
  set cθ : Euc 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i =>
    deriv (fun s => Abar s i k) θ
  have hvθ_eq : ∀ w,
      perpGrad vθ w =
        ((Matrix.toEuclideanLin (A₁ w + η • radialMat θ)) (gradVec uθ w) + Fθ w) - cθ := by
    intro w
    ext i
    rw [← hG_deriv w]
    have hstream_i : (fun s => perpGrad (ψ₁θ s) w i) =
        fun s => G (s, w) i - Abar s i k := by
      ext s
      rw [← hψ₁θ_eq s w]
      have hAk : (Matrix.toEuclideanLin (Abar s) ek) i = Abar s i k :=
        toEuclideanLin_single_coord (Abar s) i k
      simp only [G, PiLp.sub_apply, hAk]
    have hGw_s : ContDiff ℝ ∞ (fun s : ℝ => G (s, w)) :=
      hG_s.comp (contDiff_id.prodMk contDiff_const)
    have hGd : DifferentiableAt ℝ (fun s => G (s, w) i) θ :=
      contDiff_differentiable (contDiff_euc_coord hGw_s i) θ
    have hAd : DifferentiableAt ℝ (fun s => Abar s i k) θ :=
      contDiff_differentiable (hAbar_s i k) θ
    have hL := deriv_perpGrad_eq hψ₁θ_pair_s θ w i
    have hsub_d : deriv (fun s => G (s, w) i - Abar s i k) θ =
        deriv (fun s => G (s, w) i) θ - deriv (fun s => Abar s i k) θ := by
      change deriv ((fun s => G (s, w) i) - (fun s => Abar s i k)) θ = _
      exact (hGd.hasDerivAt.sub hAd.hasDerivAt).deriv
    rw [hstream_i, hsub_d, deriv_coord_eq (contDiff_differentiable hGw_s θ) i] at hL
    have hcθ_i : cθ i = deriv (fun s => Abar s i k) θ := by simp [cθ]
    rw [PiLp.sub_apply, hcθ_i]
    exact hL.symm
  have hgrad_vθ_le : Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ *
      (∫ z in hexCell (L₁ : ℝ), ‖gradVec vθ z‖ ^ 2)) ≤ 16 * η := by
    have hsum_c : Continuous (fun z => (Matrix.toEuclideanLin (A₁ z + η • radialMat θ)) (gradVec uθ z) + Fθ z) :=
      (contDiff_mat_mul_vec (hBθ_s θ) (contDiff_gradVec huθ_s)).continuous.add hFθ_s.continuous
    have hst := l2av_stream_bound hL₁_pos hvθ_s hvθ_p hsum_c cθ hvθ_eq
    have htri := l2av_add_le hL₁_pos
      (contDiff_mat_mul_vec (hBθ_s θ) (contDiff_gradVec huθ_s)).continuous hFθ_s.continuous
    have hmul := l2av_pointwise_mul_le hL₁_pos
      (contDiff_mat_mul_vec (hBθ_s θ) (contDiff_gradVec huθ_s)).continuous
      (contDiff_gradVec huθ_s).continuous (by norm_num : (0 : ℝ) ≤ 5 / 4)
      (fun z => (hBθ_ell_all θ).2.2 z (gradVec uθ z))
    linarith only [hst, htri, hmul, hgrad_uθ_le, hFθ_le]
  have hp1 := hCP (L₁ : ℝ) hL₁_pos uθ huθ_s huθ_p huθ_m
  have hp2 := hCP (L₁ : ℝ) hL₁_pos vθ hvθ_s hvθ_p hvθ_m
  nlinarith only [hgrad_uθ_le, hgrad_vθ_le, hp1, hp2, hCP_pos, hη_pos]

private lemma corrector_bound_theta_diff
    {C_P : ℝ} (hCP_pos : 0 < C_P)
    (hCP : ∀ L : ℝ, 0 < L → ∀ f : Euc 2 → ℝ, ContDiff ℝ ∞ f → IsHexPeriodic L f →
      (∫ z in hexCell L, f z) = 0 →
      L⁻¹ * Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, (f z) ^ 2)) ≤
        C_P * Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖gradVec f z‖ ^ 2)))
    {L₁ : ℕ} (hL₁_pos : (0 : ℝ) < (L₁ : ℝ))
    {A₁ : Euc 2 → Mat 2} {η a₁ : ℝ} (hη_pos : 0 < η)
    (hA₁_s : IsSmoothMat A₁) (k : Fin 2)
    {Abar : ℝ → Mat 2}
    {χ₁ ψ₁ : Euc 2 → ℝ} {χ₁θ ψ₁θ : ℝ → Euc 2 → ℝ}
    (hχ₁_s : ContDiff ℝ ∞ χ₁) (hχ₁_p : IsHexPeriodic (L₁ : ℝ) χ₁)
    (hχ₁_m : (∫ z in hexCell (L₁ : ℝ), χ₁ z) = 0)
    (hψ₁_s : ContDiff ℝ ∞ ψ₁) (hψ₁_p : IsHexPeriodic (L₁ : ℝ) ψ₁)
    (hψ₁_m : (∫ z in hexCell (L₁ : ℝ), ψ₁ z) = 0)
    (hχ₁_eq : ∀ z, divVec (fun w => (Matrix.toEuclideanLin (A₁ w)) (EuclideanSpace.single k (1 : ℝ) + gradVec χ₁ w)) z = 0)
    (hψ₁_eq : ∀ z, (Matrix.toEuclideanLin (A₁ z)) (EuclideanSpace.single k (1 : ℝ) + gradVec χ₁ z) - a₁ • EuclideanSpace.single k (1 : ℝ) = perpGrad ψ₁ z)
    (hχ₁θ_z_s : ∀ θ, ContDiff ℝ ∞ (χ₁θ θ)) (hχ₁θ_p : ∀ θ, IsHexPeriodic (L₁ : ℝ) (χ₁θ θ))
    (hχ₁θ_m : ∀ θ, (∫ z in hexCell (L₁ : ℝ), χ₁θ θ z) = 0)
    (hψ₁θ_z_s : ∀ θ, ContDiff ℝ ∞ (ψ₁θ θ)) (hψ₁θ_p : ∀ θ, IsHexPeriodic (L₁ : ℝ) (ψ₁θ θ))
    (hψ₁θ_m : ∀ θ, (∫ z in hexCell (L₁ : ℝ), ψ₁θ θ z) = 0)
    (hBθ_s : ∀ θ, IsSmoothMat (fun z => A₁ z + η • radialMat θ))
    (hBθ_p : ∀ θ, IsHexPeriodic (L₁ : ℝ) (fun z => A₁ z + η • radialMat θ))
    (hBθ_ell_all : ∀ θ,
      IsSymmElliptic (fun z => A₁ z + η • radialMat θ) (3 / 4) (5 / 4) ∧
      IsSymmElliptic (fun z => A₁ z + η • radialMat θ) (1 / 2) 2 ∧
      ∀ z ξ, ‖(Matrix.toEuclideanLin (A₁ z + η • radialMat θ)) ξ‖ ≤ (5 / 4 : ℝ) * ‖ξ‖)
    (hχ₁θ_eq : ∀ θ z,
      divVec (fun w => (Matrix.toEuclideanLin (A₁ w + η • radialMat θ))
        (EuclideanSpace.single k (1 : ℝ) + gradVec (χ₁θ θ) w)) z = 0)
    (hψ₁θ_eq : ∀ θ z,
      (Matrix.toEuclideanLin (A₁ z + η • radialMat θ)) (EuclideanSpace.single k (1 : ℝ) + gradVec (χ₁θ θ) z) -
        (Matrix.toEuclideanLin (Abar θ)) (EuclideanSpace.single k (1 : ℝ)) = perpGrad (ψ₁θ θ) z)
    (hek_grad_χ₁_le :
      Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ *
        (∫ z in hexCell (L₁ : ℝ), ‖EuclideanSpace.single k (1 : ℝ) + gradVec χ₁ z‖ ^ 2)) ≤ 3) :
    ∀ θ : ℝ,
      Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), ‖gradVec (fun z => χ₁θ θ z - χ₁ z) z‖ ^ 2)) +
      Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), ‖gradVec (fun z => ψ₁θ θ z - ψ₁ z) z‖ ^ 2)) +
      (L₁ : ℝ)⁻¹ * (Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), (χ₁θ θ z - χ₁ z) ^ 2)) +
        Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), (ψ₁θ θ z - ψ₁ z) ^ 2))) ≤
        24 * (1 + C_P) * η := by
  intro θ
  set ek : Euc 2 := EuclideanSpace.single k (1 : ℝ)
  set δχ : Euc 2 → ℝ := fun z => χ₁θ θ z - χ₁ z
  set δψ : Euc 2 → ℝ := fun z => ψ₁θ θ z - ψ₁ z
  have hδχ_s : ContDiff ℝ ∞ δχ := (hχ₁θ_z_s θ).sub hχ₁_s
  have hδψ_s : ContDiff ℝ ∞ δψ := (hψ₁θ_z_s θ).sub hψ₁_s
  have hδχ_p : IsHexPeriodic (L₁ : ℝ) δχ := fun y n₁ n₂ => by simp [δχ, hχ₁θ_p θ y n₁ n₂, hχ₁_p y n₁ n₂]
  have hδψ_p : IsHexPeriodic (L₁ : ℝ) δψ := fun y n₁ n₂ => by simp [δψ, hψ₁θ_p θ y n₁ n₂, hψ₁_p y n₁ n₂]
  have hδχ_m : (∫ z in hexCell (L₁ : ℝ), δχ z) = 0 := by
    rw [integral_sub (continuous_integrableOn_hexCell hL₁_pos (hχ₁θ_z_s θ).continuous)
      (continuous_integrableOn_hexCell hL₁_pos hχ₁_s.continuous), hχ₁θ_m θ, hχ₁_m, sub_zero]
  have hδψ_m : (∫ z in hexCell (L₁ : ℝ), δψ z) = 0 := by
    rw [integral_sub (continuous_integrableOn_hexCell hL₁_pos (hψ₁θ_z_s θ).continuous)
      (continuous_integrableOn_hexCell hL₁_pos hψ₁_s.continuous), hψ₁θ_m θ, hψ₁_m, sub_zero]
  let Fδ : Euc 2 → Euc 2 := fun w => (Matrix.toEuclideanLin (η • radialMat θ)) (ek + gradVec χ₁ w)
  have hFδ_s : ContDiff ℝ ∞ Fδ :=
    contDiff_mat_mul_vec (fun _ _ => contDiff_const) (contDiff_const.add (contDiff_gradVec hχ₁_s))
  have hFδ_p : IsHexPeriodic (L₁ : ℝ) Fδ := fun y n₁ n₂ => by
    simp only [Fδ, isHexPeriodic_gradVec hχ₁_s hχ₁_p y n₁ n₂]
  have hflux_diff : ∀ w,
      (Matrix.toEuclideanLin (A₁ w + η • radialMat θ)) (gradVec δχ w) + Fδ w =
        (Matrix.toEuclideanLin (A₁ w + η • radialMat θ)) (ek + gradVec (χ₁θ θ) w) -
          (Matrix.toEuclideanLin (A₁ w)) (ek + gradVec χ₁ w) := by
    intro w
    ext i
    rw [gradVec_sub (hχ₁θ_z_s θ) hχ₁_s w]
    simp only [Fδ, PiLp.add_apply, PiLp.sub_apply, toEuclideanLin_apply_coord, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    ring
  have hδχ_eq : ∀ z,
      divVec (fun w => (Matrix.toEuclideanLin (A₁ w + η • radialMat θ)) (gradVec δχ w) + Fδ w) z = 0 := by
    intro z
    have hfun := funext hflux_diff
    rw [hfun, divVec_sub
      (contDiff_mat_mul_vec (hBθ_s θ) (contDiff_const.add (contDiff_gradVec (hχ₁θ_z_s θ))))
      (contDiff_mat_mul_vec hA₁_s (contDiff_const.add (contDiff_gradVec hχ₁_s))),
      hχ₁θ_eq θ z, hχ₁_eq z, sub_zero]
  have hFδ_le : Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ *
      (∫ z in hexCell (L₁ : ℝ), ‖Fδ z‖ ^ 2)) ≤ 3 * η := by
    have hpt : ∀ z, ‖Fδ z‖ ≤ η * ‖ek + gradVec χ₁ z‖ := fun z => by
      simp only [Fδ, toEuclideanLin_smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
      calc η * ‖(Matrix.toEuclideanLin (radialMat θ)) (ek + gradVec χ₁ z)‖
          ≤ η * (matOpNorm (radialMat θ) * ‖ek + gradVec χ₁ z‖) := by
            gcongr; exact norm_toEuclideanLin_le _ _
        _ ≤ η * (1 * ‖ek + gradVec χ₁ z‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (radialMat_props θ).2.2 (norm_nonneg _))
              (le_of_lt hη_pos)
        _ = η * ‖ek + gradVec χ₁ z‖ := by ring
    have hc : Continuous (fun z => ek + gradVec χ₁ z) :=
      continuous_const.add (contDiff_gradVec hχ₁_s).continuous
    have hmul := l2av_pointwise_mul_le hL₁_pos hFδ_s.continuous hc (le_of_lt hη_pos) hpt
    nlinarith only [hmul, hek_grad_χ₁_le, hη_pos]
  have hgrad_δχ_le : Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ *
      (∫ z in hexCell (L₁ : ℝ), ‖gradVec δχ z‖ ^ 2)) ≤ 4 * η := by
    have hen := l2av_energy_bound hL₁_pos (by norm_num : (0 : ℝ) < 3 / 4)
      (hBθ_s θ) (hBθ_p θ) (fun z v => ((hBθ_ell_all θ).1.2 z v).1)
      hδχ_s hδχ_p hFδ_s hFδ_p hδχ_eq
    linarith only [hen, hFδ_le]
  have hδψ_eq : ∀ w,
      perpGrad δψ w =
        ((Matrix.toEuclideanLin (A₁ w + η • radialMat θ)) (gradVec δχ w) + Fδ w) -
          ((Matrix.toEuclideanLin (Abar θ)) ek - a₁ • ek) := by
    intro w
    rw [perpGrad_sub (hψ₁θ_z_s θ) hψ₁_s w, ← hψ₁θ_eq θ w, ← hψ₁_eq w, hflux_diff w]
    abel
  have hgrad_δψ_le : Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ *
      (∫ z in hexCell (L₁ : ℝ), ‖gradVec δψ z‖ ^ 2)) ≤ 8 * η := by
    have hsum_c : Continuous (fun z => (Matrix.toEuclideanLin (A₁ z + η • radialMat θ)) (gradVec δχ z) + Fδ z) :=
      (contDiff_mat_mul_vec (hBθ_s θ) (contDiff_gradVec hδχ_s)).continuous.add hFδ_s.continuous
    have hst := l2av_stream_bound hL₁_pos hδψ_s hδψ_p hsum_c
      ((Matrix.toEuclideanLin (Abar θ)) ek - a₁ • ek) hδψ_eq
    have htri := l2av_add_le hL₁_pos
      (contDiff_mat_mul_vec (hBθ_s θ) (contDiff_gradVec hδχ_s)).continuous hFδ_s.continuous
    have hmul := l2av_pointwise_mul_le hL₁_pos
      (contDiff_mat_mul_vec (hBθ_s θ) (contDiff_gradVec hδχ_s)).continuous
      (contDiff_gradVec hδχ_s).continuous (by norm_num : (0 : ℝ) ≤ 5 / 4)
      (fun z => (hBθ_ell_all θ).2.2 z (gradVec δχ z))
    linarith only [hst, htri, hmul, hgrad_δχ_le, hFδ_le]
  have hp1 := hCP (L₁ : ℝ) hL₁_pos δχ hδχ_s hδχ_p hδχ_m
  have hp2 := hCP (L₁ : ℝ) hL₁_pos δψ hδψ_s hδψ_p hδψ_m
  nlinarith only [hgrad_δχ_le, hgrad_δψ_le, hp1, hp2, hCP_pos, hη_pos]

private lemma corrector_bound_scale_diff
    {C_P : ℝ} (hCP_pos : 0 < C_P)
    (hCP : ∀ L : ℝ, 0 < L → ∀ f : Euc 2 → ℝ, ContDiff ℝ ∞ f → IsHexPeriodic L f →
      (∫ z in hexCell L, f z) = 0 →
      L⁻¹ * Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, (f z) ^ 2)) ≤
        C_P * Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖gradVec f z‖ ^ 2)))
    {L₁ L₂ : ℕ} (hL₁_pos : (0 : ℝ) < (L₁ : ℝ)) (hL₂_pos : (0 : ℝ) < (L₂ : ℝ))
    (hL₂ : 0 < L₂) (hdvd : L₁ ∣ L₂)
    {A₁ A₂ : Euc 2 → Mat 2} {η a₁ a₂ : ℝ} (hη_pos : 0 < η)
    (hA₁_s : IsSmoothMat A₁) (hA₁_p : IsHexPeriodic (L₁ : ℝ) A₁)
    (hA₂_s : IsSmoothMat A₂) (hA₂_p : IsHexPeriodic (L₂ : ℝ) A₂)
    (hA₂_ell_all :
      IsSymmElliptic A₂ (3 / 4) (5 / 4) ∧
      IsSymmElliptic A₂ (1 / 2) 2 ∧
      ∀ z ξ, ‖(Matrix.toEuclideanLin (A₂ z)) ξ‖ ≤ (5 / 4 : ℝ) * ‖ξ‖)
    (hdiff : ∀ z, matOpNorm (A₂ z - A₁ z) ≤ η)
    (k : Fin 2)
    {χ₁ ψ₁ χ₂ ψ₂ : Euc 2 → ℝ}
    (hχ₁_s : ContDiff ℝ ∞ χ₁) (hχ₁_p : IsHexPeriodic (L₁ : ℝ) χ₁)
    (hχ₁_m : (∫ z in hexCell (L₁ : ℝ), χ₁ z) = 0)
    (hψ₁_s : ContDiff ℝ ∞ ψ₁) (hψ₁_p : IsHexPeriodic (L₁ : ℝ) ψ₁)
    (hψ₁_m : (∫ z in hexCell (L₁ : ℝ), ψ₁ z) = 0)
    (hχ₁_eq : ∀ z, divVec (fun w => (Matrix.toEuclideanLin (A₁ w)) (EuclideanSpace.single k (1 : ℝ) + gradVec χ₁ w)) z = 0)
    (hψ₁_eq : ∀ z, (Matrix.toEuclideanLin (A₁ z)) (EuclideanSpace.single k (1 : ℝ) + gradVec χ₁ z) - a₁ • EuclideanSpace.single k (1 : ℝ) = perpGrad ψ₁ z)
    (hχ₂_s : ContDiff ℝ ∞ χ₂) (hχ₂_p : IsHexPeriodic (L₂ : ℝ) χ₂)
    (hχ₂_m : (∫ z in hexCell (L₂ : ℝ), χ₂ z) = 0)
    (hψ₂_s : ContDiff ℝ ∞ ψ₂) (hψ₂_p : IsHexPeriodic (L₂ : ℝ) ψ₂)
    (hψ₂_m : (∫ z in hexCell (L₂ : ℝ), ψ₂ z) = 0)
    (hχ₂_eq : ∀ z, divVec (fun w => (Matrix.toEuclideanLin (A₂ w)) (EuclideanSpace.single k (1 : ℝ) + gradVec χ₂ w)) z = 0)
    (hψ₂_eq : ∀ z, (Matrix.toEuclideanLin (A₂ z)) (EuclideanSpace.single k (1 : ℝ) + gradVec χ₂ z) - a₂ • EuclideanSpace.single k (1 : ℝ) = perpGrad ψ₂ z)
    (hek_grad_χ₁_le :
      Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ *
        (∫ z in hexCell (L₁ : ℝ), ‖EuclideanSpace.single k (1 : ℝ) + gradVec χ₁ z‖ ^ 2)) ≤ 3) :
    Real.sqrt ((volume (hexCell (L₂ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₂ : ℝ), ‖gradVec (fun z => χ₂ z - χ₁ z) z‖ ^ 2)) +
    (L₂ : ℝ)⁻¹ * Real.sqrt ((volume (hexCell (L₂ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₂ : ℝ), (χ₂ z - χ₁ z) ^ 2)) +
    Real.sqrt ((volume (hexCell (L₂ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₂ : ℝ), ‖gradVec (fun z => ψ₂ z - ψ₁ z) z‖ ^ 2)) +
    (L₂ : ℝ)⁻¹ * Real.sqrt ((volume (hexCell (L₂ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₂ : ℝ), (ψ₂ z - ψ₁ z) ^ 2)) ≤
      24 * (1 + C_P) * η := by
  set ek : Euc 2 := EuclideanSpace.single k (1 : ℝ)
  obtain ⟨m, hm_eq⟩ := hdvd
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp at hm_eq; omega
    · exact hpos
  have hL₂_cast : (L₂ : ℝ) = (L₁ : ℝ) * (m : ℝ) := by exact_mod_cast hm_eq
  have hA₁_p₂ : IsHexPeriodic (L₂ : ℝ) A₁ := by rw [hL₂_cast]; exact isHexPeriodic_mul hA₁_p
  have hχ₁_p₂ : IsHexPeriodic (L₂ : ℝ) χ₁ := by rw [hL₂_cast]; exact isHexPeriodic_mul hχ₁_p
  have hψ₁_p₂ : IsHexPeriodic (L₂ : ℝ) ψ₁ := by rw [hL₂_cast]; exact isHexPeriodic_mul hψ₁_p
  have hχ₁_m₂ : (∫ z in hexCell (L₂ : ℝ), χ₁ z) = 0 := by
    rw [hL₂_cast, integral_hexCell_mul hL₁_pos m hm_pos hχ₁_s.continuous hχ₁_p, hχ₁_m, mul_zero]
  have hψ₁_m₂ : (∫ z in hexCell (L₂ : ℝ), ψ₁ z) = 0 := by
    rw [hL₂_cast, integral_hexCell_mul hL₁_pos m hm_pos hψ₁_s.continuous hψ₁_p, hψ₁_m, mul_zero]
  have hek_grad_χ₁_L₂ :
      Real.sqrt ((volume (hexCell (L₂ : ℝ))).toReal⁻¹ *
        (∫ z in hexCell (L₂ : ℝ), ‖ek + gradVec χ₁ z‖ ^ 2)) ≤ 3 := by
    have hper_sq : IsHexPeriodic (L₁ : ℝ) (fun z => ‖ek + gradVec χ₁ z‖ ^ 2) := fun y n₁ n₂ => by
      simp only [isHexPeriodic_gradVec hχ₁_s hχ₁_p y n₁ n₂]
    have hc_sq : Continuous (fun z => ‖ek + gradVec χ₁ z‖ ^ 2) :=
      (continuous_const.add (contDiff_gradVec hχ₁_s).continuous).norm.pow 2
    rw [hL₂_cast, l2av_hexCell_mul hL₁_pos m hm_pos hc_sq hper_sq]
    exact hek_grad_χ₁_le
  set Δχ : Euc 2 → ℝ := fun z => χ₂ z - χ₁ z
  set Δψ : Euc 2 → ℝ := fun z => ψ₂ z - ψ₁ z
  have hΔχ_s : ContDiff ℝ ∞ Δχ := hχ₂_s.sub hχ₁_s
  have hΔψ_s : ContDiff ℝ ∞ Δψ := hψ₂_s.sub hψ₁_s
  have hΔχ_p : IsHexPeriodic (L₂ : ℝ) Δχ := fun y n₁ n₂ => by simp [Δχ, hχ₂_p y n₁ n₂, hχ₁_p₂ y n₁ n₂]
  have hΔψ_p : IsHexPeriodic (L₂ : ℝ) Δψ := fun y n₁ n₂ => by simp [Δψ, hψ₂_p y n₁ n₂, hψ₁_p₂ y n₁ n₂]
  have hΔχ_m : (∫ z in hexCell (L₂ : ℝ), Δχ z) = 0 := by
    rw [integral_sub (continuous_integrableOn_hexCell hL₂_pos hχ₂_s.continuous)
      (continuous_integrableOn_hexCell hL₂_pos hχ₁_s.continuous), hχ₂_m, hχ₁_m₂, sub_zero]
  have hΔψ_m : (∫ z in hexCell (L₂ : ℝ), Δψ z) = 0 := by
    rw [integral_sub (continuous_integrableOn_hexCell hL₂_pos hψ₂_s.continuous)
      (continuous_integrableOn_hexCell hL₂_pos hψ₁_s.continuous), hψ₂_m, hψ₁_m₂, sub_zero]
  let FΔ : Euc 2 → Euc 2 := fun w => (Matrix.toEuclideanLin (A₂ w - A₁ w)) (ek + gradVec χ₁ w)
  have hFΔ_s : ContDiff ℝ ∞ FΔ :=
    contDiff_mat_mul_vec (fun i j => (hA₂_s i j).sub (hA₁_s i j))
      (contDiff_const.add (contDiff_gradVec hχ₁_s))
  have hFΔ_p : IsHexPeriodic (L₂ : ℝ) FΔ := fun y n₁ n₂ => by
    simp only [FΔ, hA₂_p y n₁ n₂, hA₁_p₂ y n₁ n₂, isHexPeriodic_gradVec hχ₁_s hχ₁_p₂ y n₁ n₂]
  have hflux_diff : ∀ w,
      (Matrix.toEuclideanLin (A₂ w)) (gradVec Δχ w) + FΔ w =
        (Matrix.toEuclideanLin (A₂ w)) (ek + gradVec χ₂ w) -
          (Matrix.toEuclideanLin (A₁ w)) (ek + gradVec χ₁ w) := by
    intro w
    ext i
    rw [gradVec_sub hχ₂_s hχ₁_s w]
    simp only [FΔ, PiLp.add_apply, PiLp.sub_apply, toEuclideanLin_apply_coord, Matrix.sub_apply,
      Fin.sum_univ_two]
    ring
  have hΔχ_eq : ∀ z,
      divVec (fun w => (Matrix.toEuclideanLin (A₂ w)) (gradVec Δχ w) + FΔ w) z = 0 := by
    intro z
    have hfun := funext hflux_diff
    rw [hfun, divVec_sub
      (contDiff_mat_mul_vec hA₂_s (contDiff_const.add (contDiff_gradVec hχ₂_s)))
      (contDiff_mat_mul_vec hA₁_s (contDiff_const.add (contDiff_gradVec hχ₁_s))),
      hχ₂_eq z, hχ₁_eq z, sub_zero]
  have hFΔ_le : Real.sqrt ((volume (hexCell (L₂ : ℝ))).toReal⁻¹ *
      (∫ z in hexCell (L₂ : ℝ), ‖FΔ z‖ ^ 2)) ≤ 3 * η := by
    have hpt : ∀ z, ‖FΔ z‖ ≤ η * ‖ek + gradVec χ₁ z‖ := fun z => by
      calc ‖FΔ z‖ ≤ matOpNorm (A₂ z - A₁ z) * ‖ek + gradVec χ₁ z‖ := norm_toEuclideanLin_le _ _
        _ ≤ η * ‖ek + gradVec χ₁ z‖ := by gcongr; exact hdiff z
    have hc : Continuous (fun z => ek + gradVec χ₁ z) :=
      continuous_const.add (contDiff_gradVec hχ₁_s).continuous
    have hmul := l2av_pointwise_mul_le hL₂_pos hFΔ_s.continuous hc (le_of_lt hη_pos) hpt
    nlinarith only [hmul, hek_grad_χ₁_L₂, hη_pos]
  have hgrad_Δχ_le : Real.sqrt ((volume (hexCell (L₂ : ℝ))).toReal⁻¹ *
      (∫ z in hexCell (L₂ : ℝ), ‖gradVec Δχ z‖ ^ 2)) ≤ 4 * η := by
    have hen := l2av_energy_bound hL₂_pos (by norm_num : (0 : ℝ) < 3 / 4)
      hA₂_s hA₂_p (fun z v => (hA₂_ell_all.1.2 z v).1) hΔχ_s hΔχ_p hFΔ_s hFΔ_p hΔχ_eq
    linarith only [hen, hFΔ_le]
  have hΔψ_eq : ∀ w,
      perpGrad Δψ w =
        ((Matrix.toEuclideanLin (A₂ w)) (gradVec Δχ w) + FΔ w) - (a₂ • ek - a₁ • ek) := by
    intro w
    rw [perpGrad_sub hψ₂_s hψ₁_s w, ← hψ₂_eq w, ← hψ₁_eq w, hflux_diff w]
    abel
  have hgrad_Δψ_le : Real.sqrt ((volume (hexCell (L₂ : ℝ))).toReal⁻¹ *
      (∫ z in hexCell (L₂ : ℝ), ‖gradVec Δψ z‖ ^ 2)) ≤ 8 * η := by
    have hsum_c : Continuous (fun z => (Matrix.toEuclideanLin (A₂ z)) (gradVec Δχ z) + FΔ z) :=
      (contDiff_mat_mul_vec hA₂_s (contDiff_gradVec hΔχ_s)).continuous.add hFΔ_s.continuous
    have hst := l2av_stream_bound hL₂_pos hΔψ_s hΔψ_p hsum_c (a₂ • ek - a₁ • ek) hΔψ_eq
    have htri := l2av_add_le hL₂_pos
      (contDiff_mat_mul_vec hA₂_s (contDiff_gradVec hΔχ_s)).continuous hFΔ_s.continuous
    have hmul := l2av_pointwise_mul_le hL₂_pos
      (contDiff_mat_mul_vec hA₂_s (contDiff_gradVec hΔχ_s)).continuous
      (contDiff_gradVec hΔχ_s).continuous (by norm_num : (0 : ℝ) ≤ 5 / 4)
      (fun z => hA₂_ell_all.2.2 z (gradVec Δχ z))
    linarith only [hst, htri, hmul, hgrad_Δχ_le, hFΔ_le]
  have hp1 := hCP (L₂ : ℝ) hL₂_pos Δχ hΔχ_s hΔχ_p hΔχ_m
  have hp2 := hCP (L₂ : ℝ) hL₂_pos Δψ hΔψ_s hΔψ_p hΔψ_m
  nlinarith only [hgrad_Δχ_le, hgrad_Δψ_le, hp1, hp2, hCP_pos, hη_pos]

private lemma corrector_bound_unif
    {C_P : ℝ} (hCP_pos : 0 < C_P)
    (hCP : ∀ L : ℝ, 0 < L → ∀ f : Euc 2 → ℝ, ContDiff ℝ ∞ f → IsHexPeriodic L f →
      (∫ z in hexCell L, f z) = 0 →
      L⁻¹ * Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, (f z) ^ 2)) ≤
        C_P * Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖gradVec f z‖ ^ 2)))
    {L : ℝ} (hL_pos : 0 < L)
    {B : Euc 2 → Mat 2} (hB_s : IsSmoothMat B) (hB_p : IsHexPeriodic L B)
    (hB_ell : IsSymmElliptic B (3 / 4) (5 / 4) ∧
      IsSymmElliptic B (1 / 2) 2 ∧
      ∀ z ξ, ‖(Matrix.toEuclideanLin (B z)) ξ‖ ≤ (5 / 4 : ℝ) * ‖ξ‖)
    (k : Fin 2) (c_vec : Euc 2)
    {χ ψ : Euc 2 → ℝ}
    (hχ_s : ContDiff ℝ ∞ χ) (hχ_p : IsHexPeriodic L χ) (hχ_m : (∫ z in hexCell L, χ z) = 0)
    (hψ_s : ContDiff ℝ ∞ ψ) (hψ_p : IsHexPeriodic L ψ) (hψ_m : (∫ z in hexCell L, ψ z) = 0)
    (hχ_eq : ∀ z, divVec (fun w => (Matrix.toEuclideanLin (B w)) (EuclideanSpace.single k (1 : ℝ) + gradVec χ w)) z = 0)
    (hψ_eq : ∀ z, (Matrix.toEuclideanLin (B z)) (EuclideanSpace.single k (1 : ℝ) + gradVec χ z) - c_vec = perpGrad ψ z) :
    Real.sqrt ((volume (hexCell L)).toReal⁻¹ *
      (∫ z in hexCell L, ‖EuclideanSpace.single k (1 : ℝ) + gradVec χ z‖ ^ 2)) ≤ 3 ∧
    Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖gradVec χ z‖ ^ 2)) +
    Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖gradVec ψ z‖ ^ 2)) +
    L⁻¹ * (Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, (χ z) ^ 2)) +
      Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, (ψ z) ^ 2))) ≤
      24 * (1 + C_P) := by
  set ek : Euc 2 := EuclideanSpace.single k (1 : ℝ)
  have hek_norm : ‖ek‖ = 1 := norm_single_one k
  have hgrad_χ_le :
      Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖gradVec χ z‖ ^ 2)) ≤ 2 := by
    have heq' : ∀ z, divVec (fun w => (Matrix.toEuclideanLin (B w)) (gradVec χ w) +
        (Matrix.toEuclideanLin (B w)) ek) z = 0 := fun z => by
      have hfun : (fun w => (Matrix.toEuclideanLin (B w)) (gradVec χ w) +
          (Matrix.toEuclideanLin (B w)) ek) =
          fun w => (Matrix.toEuclideanLin (B w)) (ek + gradVec χ w) := by
        ext w i; simp only [PiLp.add_apply, toEuclideanLin_apply_coord, Fin.sum_univ_two]; ring
      rw [hfun]; exact hχ_eq z
    have hen := l2av_energy_bound hL_pos (by norm_num : (0 : ℝ) < 3 / 4) hB_s hB_p
      (fun z v => (hB_ell.1.2 z v).1) hχ_s hχ_p
      (contDiff_mat_mul_vec hB_s contDiff_const) (fun y n₁ n₂ => by simp [hB_p y n₁ n₂]) heq'
    have hF_le : Real.sqrt ((volume (hexCell L)).toReal⁻¹ *
        (∫ z in hexCell L, ‖(Matrix.toEuclideanLin (B z)) ek‖ ^ 2)) ≤ 5 / 4 := by
      calc Real.sqrt ((volume (hexCell L)).toReal⁻¹ *
              (∫ z in hexCell L, ‖(Matrix.toEuclideanLin (B z)) ek‖ ^ 2))
          ≤ (5 / 4 : ℝ) * Real.sqrt ((volume (hexCell L)).toReal⁻¹ *
              (∫ _ in hexCell L, ‖ek‖ ^ 2)) :=
            l2av_pointwise_mul_le hL_pos
              (contDiff_mat_mul_vec hB_s contDiff_const).continuous continuous_const
              (by norm_num) (fun z => hB_ell.2.2 z ek)
        _ = 5 / 4 := by rw [l2av_const_vec hL_pos ek, hek_norm, mul_one]
    linarith only [hen, hF_le]
  have hek_grad_χ_le :
      Real.sqrt ((volume (hexCell L)).toReal⁻¹ *
        (∫ z in hexCell L, ‖ek + gradVec χ z‖ ^ 2)) ≤ 3 := by
    have htri := l2av_add_le hL_pos (continuous_const (y := ek)) (contDiff_gradVec hχ_s).continuous
    rw [l2av_const_vec hL_pos ek, hek_norm] at htri
    linarith only [htri, hgrad_χ_le]
  have hgrad_ψ_le :
      Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖gradVec ψ z‖ ^ 2)) ≤ 4 := by
    have hc1 : Continuous (fun z => (Matrix.toEuclideanLin (B z)) (ek + gradVec χ z)) :=
      (contDiff_mat_mul_vec hB_s (contDiff_const.add (contDiff_gradVec hχ_s))).continuous
    have hc2 : Continuous (fun z => ek + gradVec χ z) :=
      continuous_const.add (contDiff_gradVec hχ_s).continuous
    have hst := l2av_stream_bound hL_pos hψ_s hψ_p hc1 c_vec (fun z => (hψ_eq z).symm)
    have hmul := l2av_pointwise_mul_le hL_pos hc1 hc2
      (by norm_num : (0 : ℝ) ≤ 5 / 4) (fun z => hB_ell.2.2 z (ek + gradVec χ z))
    linarith only [hst, hmul, hek_grad_χ_le]
  refine ⟨hek_grad_χ_le, ?_⟩
  have hp1 := hCP L hL_pos χ hχ_s hχ_p hχ_m
  have hp2 := hCP L hL_pos ψ hψ_s hψ_p hψ_m
  nlinarith only [hgrad_χ_le, hgrad_ψ_le, hp1, hp2, hCP_pos]

private lemma corrector_build_single (hPDE : ClassicalEllipticPDE)
    {L : ℝ} (hL_pos : 0 < L) {A : Euc 2 → Mat 2} {a : ℝ}
    (hA_s : IsSmoothMat A) (hA_p : IsHexPeriodic L A)
    (hA_ell : IsSymmElliptic A (1 / 2) 2)
    (hHom : homMatrix hPDE L A = a • (1 : Mat 2)) (k : Fin 2) :
    ∃ (χ ψ : Euc 2 → ℝ),
      ContDiff ℝ ∞ χ ∧ IsHexPeriodic L χ ∧ (∫ z in hexCell L, χ z) = 0 ∧
      (∀ z, divVec (fun w => (Matrix.toEuclideanLin (A w)) (EuclideanSpace.single k 1 + gradVec χ w)) z = 0) ∧
      ContDiff ℝ ∞ ψ ∧ IsHexPeriodic L ψ ∧ (∫ z in hexCell L, ψ z) = 0 ∧
      (∀ z, (Matrix.toEuclideanLin (A z)) (EuclideanSpace.single k 1 + gradVec χ z) -
        a • EuclideanSpace.single k 1 = perpGrad ψ z) := by
  set ek : Euc 2 := EuclideanSpace.single k (1 : ℝ)
  obtain ⟨χ, hχ_s, hχ_p, hχ_m, hχ_eq⟩ :=
    hPDE.periodic_cell_exists L hL_pos A hA_s hA_p hA_ell ek
  let q : Euc 0 × Euc 2 → Euc 2 := fun p =>
    (Matrix.toEuclideanLin (A p.2)) (ek + gradVec χ p.2) - a • ek
  have hq_s : ContDiff ℝ ∞ q :=
    ((contDiff_mat_mul_vec hA_s (contDiff_const.add (contDiff_gradVec hχ_s))).sub
      contDiff_const).comp contDiff_snd
  have hq_p : ∀ p : Euc 0, IsHexPeriodic L (fun z => q (p, z)) := fun _ y n₁ n₂ => by
    simp only [q, hA_p y n₁ n₂, isHexPeriodic_gradVec hχ_s hχ_p y n₁ n₂]
  have hq_div : ∀ p : Euc 0, ∀ z : Euc 2, divVec (fun w => q (p, w)) z = 0 := fun _ z => by
    change divVec (fun w => (Matrix.toEuclideanLin (A w)) (ek + gradVec χ w) - a • ek) z = 0
    rw [divVec_sub_const (contDiff_mat_mul_vec hA_s (contDiff_const.add (contDiff_gradVec hχ_s)))]
    exact hχ_eq z
  have hq_mean : ∀ p : Euc 0, (∫ z in hexCell L, q (p, z)) = 0 := fun _ => by
    have ha : a • ek = (Matrix.toEuclideanLin (homMatrix hPDE L A)) ek := by
      rw [hHom, toEuclideanLin_smul_apply, toEuclideanLin_one_apply]
    simpa only [q, ha] using
      homMatrix_flux_mean_zero hPDE hL_pos hA_s hA_p hA_ell k hχ_s hχ_p hχ_m hχ_eq
  obtain ⟨ψ_p, hψp_s, hψp_p, hψp_m, hψp_eq⟩ :=
    hPDE.torus_stream_exists L hL_pos 0 q hq_s hq_p hq_div hq_mean
  refine ⟨χ, fun z => ψ_p (0, z), hχ_s, hχ_p, hχ_m, hχ_eq,
    hψp_s.comp (contDiff_const.prodMk contDiff_id), hψp_p 0, hψp_m 0,
    fun z => (hψp_eq 0 z).symm⟩

private lemma corrector_build_theta (hPDE : ClassicalEllipticPDE)
    {L₁ : ℝ} (hL₁_pos : 0 < L₁) {A₁ : Euc 2 → Mat 2} {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 8)
    (hA₁_s : IsSmoothMat A₁) (hA₁_p : IsHexPeriodic L₁ A₁)
    (hA₁_sym : ∀ z, (A₁ z).IsSymm) (hA₁_d : ∀ z, matOpNorm (A₁ z - 1) ≤ 1 / 8)
    (hBθ_s : ∀ θ : ℝ, IsSmoothMat (fun z => A₁ z + η • radialMat θ))
    (hBθ_p : ∀ θ : ℝ, IsHexPeriodic L₁ (fun z => A₁ z + η • radialMat θ))
    (hBθ_ell_all : ∀ θ : ℝ,
      IsSymmElliptic (fun z => A₁ z + η • radialMat θ) (3 / 4) (5 / 4) ∧
      IsSymmElliptic (fun z => A₁ z + η • radialMat θ) (1 / 2) 2 ∧
      ∀ z ξ, ‖(Matrix.toEuclideanLin (A₁ z + η • radialMat θ)) ξ‖ ≤ (5 / 4 : ℝ) * ‖ξ‖)
    {Abar : ℝ → Mat 2}
    (hAbar_eq : Abar = fun θ => homMatrix hPDE L₁ (fun w => A₁ w + η • radialMat θ))
    (hAbar_s : ∀ i j : Fin 2, ContDiff ℝ ∞ (fun θ => Abar θ i j))
    (hAbar_per : ∀ θ : ℝ, Abar (θ + 2 * Real.pi) = Abar θ)
    (k : Fin 2) :
    ∃ (χ₁θ ψ₁θ : ℝ → Euc 2 → ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => χ₁θ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => ψ₁θ p.1 p.2) ∧
      (∀ θ, ContDiff ℝ ∞ (χ₁θ θ)) ∧ (∀ θ, IsHexPeriodic L₁ (χ₁θ θ)) ∧
      (∀ θ, (∫ z in hexCell L₁, χ₁θ θ z) = 0) ∧
      (∀ θ, ContDiff ℝ ∞ (ψ₁θ θ)) ∧ (∀ θ, IsHexPeriodic L₁ (ψ₁θ θ)) ∧
      (∀ θ, (∫ z in hexCell L₁, ψ₁θ θ z) = 0) ∧
      (∀ θ, χ₁θ (θ + 2 * Real.pi) = χ₁θ θ) ∧ (∀ θ, ψ₁θ (θ + 2 * Real.pi) = ψ₁θ θ) ∧
      (∀ θ z, divVec (fun w => (Matrix.toEuclideanLin (A₁ w + η • radialMat θ))
        (EuclideanSpace.single k 1 + gradVec (χ₁θ θ) w)) z = 0) ∧
      (∀ θ z, (Matrix.toEuclideanLin (A₁ z + η • radialMat θ))
        (EuclideanSpace.single k 1 + gradVec (χ₁θ θ) z) -
        (Matrix.toEuclideanLin (Abar θ)) (EuclideanSpace.single k 1) = perpGrad (ψ₁θ θ) z) ∧
      (∀ j : Fin 2, ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => gradVec (χ₁θ p.1) p.2 j)) := by
  set ek : Euc 2 := EuclideanSpace.single k (1 : ℝ)
  obtain ⟨φ_param, hφp_s, hφp_props⟩ :=
    hPDE.periodic_cell_param_smooth L₁ hL₁_pos A₁ hA₁_s hA₁_p hA₁_sym hA₁_d
      1 (fun p : Euc 1 => radialMat (p 0))
      (fun i j => by
        simpa [Function.comp_def] using
          (radialMat_contDiff i j).comp (contDiff_euc_coord contDiff_id (0 : Fin 1)))
      (fun p => (radialMat_props (p 0)).1)
      (fun p => (radialMat_props (p 0)).2.2) ek
  have hη_mem : η ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith, by linarith⟩
  let χ₁θ : ℝ → Euc 2 → ℝ := fun θ z => φ_param (η, toEuc1 θ, z)
  have hχ₁θ_pair_s : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => χ₁θ p.1 p.2) := by
    let g : ℝ × Euc 2 → ℝ × Euc 1 × Euc 2 := fun p => (η, toEuc1 p.1, p.2)
    have hg_s : ContDiff ℝ ∞ g :=
      contDiff_const.prodMk ((contDiff_toEuc1.comp contDiff_fst).prodMk contDiff_snd)
    exact contDiffOn_univ.mp (hφp_s.comp hg_s.contDiffOn fun _ _ => ⟨hη_mem, trivial, trivial⟩)
  have hχ₁θ_z_s : ∀ θ : ℝ, ContDiff ℝ ∞ (χ₁θ θ) := fun θ =>
    hχ₁θ_pair_s.comp (contDiff_const.prodMk contDiff_id)
  have hχ₁θ_p : ∀ θ : ℝ, IsHexPeriodic L₁ (χ₁θ θ) := fun θ =>
    (hφp_props η hη_mem (toEuc1 θ)).1
  have hχ₁θ_m : ∀ θ : ℝ, (∫ z in hexCell L₁, χ₁θ θ z) = 0 := fun θ =>
    (hφp_props η hη_mem (toEuc1 θ)).2.1
  have hχ₁θ_eq : ∀ θ z,
      divVec (fun w => (Matrix.toEuclideanLin (A₁ w + η • radialMat θ))
        (ek + gradVec (χ₁θ θ) w)) z = 0 := fun θ z => by
    simpa [χ₁θ, toEuc1_zero] using (hφp_props η hη_mem (toEuc1 θ)).2.2 z
  have hχ₁θ_2pi : ∀ θ : ℝ, χ₁θ (θ + 2 * Real.pi) = χ₁θ θ := fun θ =>
    periodic_cell_unique hL₁_pos (hBθ_s θ) (hBθ_p θ) (hBθ_ell_all θ).2.1
      (hχ₁θ_z_s (θ + 2 * Real.pi)) (hχ₁θ_p (θ + 2 * Real.pi)) (hχ₁θ_m (θ + 2 * Real.pi))
      (fun z => by simpa only [radialMat_add_two_pi] using hχ₁θ_eq (θ + 2 * Real.pi) z)
      (hχ₁θ_z_s θ) (hχ₁θ_p θ) (hχ₁θ_m θ) (hχ₁θ_eq θ)
  let q₁θ : Euc 1 × Euc 2 → Euc 2 := fun p =>
    (Matrix.toEuclideanLin (A₁ p.2 + η • radialMat (p.1 0))) (ek + gradVec (χ₁θ (p.1 0)) p.2) -
      (Matrix.toEuclideanLin (Abar (p.1 0))) ek
  have hgrad_χ₁θ_pair_s : ∀ j : Fin 2,
      ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => gradVec (χ₁θ p.1) p.2 j) := fun j => by
    have heq : (fun p : ℝ × Euc 2 => gradVec (χ₁θ p.1) p.2 j) =
        fun p => fderiv ℝ (fun r : ℝ × Euc 2 => χ₁θ r.1 r.2) p (0, EuclideanSpace.single j 1) := by
      ext p; rw [gradVec_apply]
      exact fderiv_snd_eq hχ₁θ_pair_s p.1 p.2 (EuclideanSpace.single j 1)
    rw [heq]
    exact contDiff_fderiv_apply hχ₁θ_pair_s (0, EuclideanSpace.single j 1)
  have hq₁θ_s : ContDiff ℝ ∞ q₁θ := by
    refine contDiff_euc2_of_coords fun i => ?_
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 1 × Euc 2 => p.1 0) :=
      contDiff_euc_coord contDiff_fst (0 : Fin 1)
    have hmap : ContDiff ℝ ∞ (fun p : Euc 1 × Euc 2 => (p.1 0, p.2)) :=
      hp0.prodMk contDiff_snd
    have heq : (fun p : Euc 1 × Euc 2 => q₁θ p i) = fun p =>
        ((A₁ p.2 i 0 + η * radialMat (p.1 0) i 0) * (ek 0 + gradVec (χ₁θ (p.1 0)) p.2 0) +
         (A₁ p.2 i 1 + η * radialMat (p.1 0) i 1) * (ek 1 + gradVec (χ₁θ (p.1 0)) p.2 1)) -
        Abar (p.1 0) i k := by
      ext p
      have hAk : (Matrix.toEuclideanLin (Abar (p.1 0)) ek) i = Abar (p.1 0) i k :=
        toEuclideanLin_single_coord (Abar (p.1 0)) i k
      simp only [q₁θ, PiLp.sub_apply, hAk, toEuclideanLin_apply_coord,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, PiLp.add_apply, Fin.sum_univ_two]
    rw [heq]
    exact (((((hA₁_s i 0).comp contDiff_snd).add (contDiff_const.mul ((radialMat_contDiff i 0).comp hp0))).mul
        (contDiff_const.add ((hgrad_χ₁θ_pair_s 0).comp hmap))).add
      ((((hA₁_s i 1).comp contDiff_snd).add (contDiff_const.mul ((radialMat_contDiff i 1).comp hp0))).mul
        (contDiff_const.add ((hgrad_χ₁θ_pair_s 1).comp hmap)))).sub
      ((hAbar_s i k).comp hp0)
  have hq₁θ_p : ∀ p : Euc 1, IsHexPeriodic L₁ (fun z => q₁θ (p, z)) := fun p y n₁ n₂ => by
    simp only [q₁θ, hA₁_p y n₁ n₂, isHexPeriodic_gradVec (hχ₁θ_z_s (p 0)) (hχ₁θ_p (p 0)) y n₁ n₂]
  have hq₁θ_div : ∀ p : Euc 1, ∀ z : Euc 2, divVec (fun w => q₁θ (p, w)) z = 0 := fun p z => by
    change divVec (fun w => (Matrix.toEuclideanLin (A₁ w + η • radialMat (p 0)))
      (ek + gradVec (χ₁θ (p 0)) w) - (Matrix.toEuclideanLin (Abar (p 0))) ek) z = 0
    rw [divVec_sub_const (contDiff_mat_mul_vec (hBθ_s (p 0))
      (contDiff_const.add (contDiff_gradVec (hχ₁θ_z_s (p 0)))))]
    exact hχ₁θ_eq (p 0) z
  have hq₁θ_mean : ∀ p : Euc 1, (∫ z in hexCell L₁, q₁θ (p, z)) = 0 := fun p => by
    have := homMatrix_flux_mean_zero hPDE hL₁_pos (hBθ_s (p 0)) (hBθ_p (p 0)) (hBθ_ell_all (p 0)).2.1 k
      (hχ₁θ_z_s (p 0)) (hχ₁θ_p (p 0)) (hχ₁θ_m (p 0)) (hχ₁θ_eq (p 0))
    simpa only [q₁θ, hAbar_eq] using this
  obtain ⟨ψ₁θ_p, hψ₁θp_s, hψ₁θp_p, hψ₁θp_m, hψ₁θp_eq⟩ :=
    hPDE.torus_stream_exists L₁ hL₁_pos 1 q₁θ hq₁θ_s hq₁θ_p hq₁θ_div hq₁θ_mean
  let ψ₁θ : ℝ → Euc 2 → ℝ := fun θ z => ψ₁θ_p (toEuc1 θ, z)
  have hψ₁θ_pair_s : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => ψ₁θ p.1 p.2) :=
    hψ₁θp_s.comp ((contDiff_toEuc1.comp contDiff_fst).prodMk contDiff_snd)
  have hψ₁θ_z_s : ∀ θ : ℝ, ContDiff ℝ ∞ (ψ₁θ θ) := fun θ =>
    hψ₁θ_pair_s.comp (contDiff_const.prodMk contDiff_id)
  have hψ₁θ_p : ∀ θ : ℝ, IsHexPeriodic L₁ (ψ₁θ θ) := fun θ => hψ₁θp_p (toEuc1 θ)
  have hψ₁θ_m : ∀ θ : ℝ, (∫ z in hexCell L₁, ψ₁θ θ z) = 0 := fun θ => hψ₁θp_m (toEuc1 θ)
  have hψ₁θ_eq : ∀ θ z,
      (Matrix.toEuclideanLin (A₁ z + η • radialMat θ)) (ek + gradVec (χ₁θ θ) z) -
        (Matrix.toEuclideanLin (Abar θ)) ek = perpGrad (ψ₁θ θ) z := fun θ z => by
    simpa only [ψ₁θ, q₁θ, toEuc1_zero] using (hψ₁θp_eq (toEuc1 θ) z).symm
  have hψ₁θ_2pi : ∀ θ : ℝ, ψ₁θ (θ + 2 * Real.pi) = ψ₁θ θ := fun θ =>
    torus_stream_unique hL₁_pos
      (hψ₁θ_z_s (θ + 2 * Real.pi)) (hψ₁θ_p (θ + 2 * Real.pi)) (hψ₁θ_m (θ + 2 * Real.pi))
      (hψ₁θ_z_s θ) (hψ₁θ_p θ) (hψ₁θ_m θ) (fun z => by
        rw [← hψ₁θ_eq (θ + 2 * Real.pi) z, ← hψ₁θ_eq θ z, radialMat_add_two_pi, hχ₁θ_2pi θ,
          hAbar_per θ])
  exact ⟨χ₁θ, ψ₁θ, hχ₁θ_pair_s, hψ₁θ_pair_s, hχ₁θ_z_s, hχ₁θ_p, hχ₁θ_m,
    hψ₁θ_z_s, hψ₁θ_p, hψ₁θ_m, hχ₁θ_2pi, hψ₁θ_2pi, hχ₁θ_eq, hψ₁θ_eq, hgrad_χ₁θ_pair_s⟩

end CorrectorsHelpers

end AlmostPeriodicLipschitzFailure

@[expose] public section

open scoped ContDiff RealInnerProductSpace
open Filter MeasureTheory Set Topology

namespace AlmostPeriodicLipschitzFailure

/-!
# Lemma 4.1: Uniform and Incremental Corrector & 2D Stream-Function Estimates
-/

/-- **Lemma 4.1 (`lem:correctors`)**: Uniform scale-normalized `L²_av(Y_{L₁})` bounds on
`(χ₁, ψ₁)` and `(χ₁(·;θ), ψ₁(·;θ))`, `O(η)` bounds on `θ`-derivatives and differences,
and incremental split `(δχ, δψ) = (χ₂ - χ₁, ψ₂ - ψ₁)` bounds on `Y_{L₂}`. -/
theorem corrector_and_stream_bounds (hPDE : ClassicalEllipticPDE) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (L₁ L₂ : ℕ), 0 < L₁ → 0 < L₂ → L₁ ∣ L₂ →
    ∀ (A₁ A₂ : Euc 2 → Mat 2) (η : ℝ), 0 < η → η ≤ 1 / 8 →
      IsSmoothMat A₁ → IsHexPeriodic (L₁ : ℝ) A₁ → IsD6Invariant A₁ →
      (∀ z, (A₁ z).IsSymm) → (∀ z, matOpNorm (A₁ z - 1) ≤ 1 / 8) →
      IsSmoothMat A₂ → IsHexPeriodic (L₂ : ℝ) A₂ → IsD6Invariant A₂ →
      (∀ z, (A₂ z).IsSymm) → (∀ z, matOpNorm (A₂ z - 1) ≤ 1 / 8) →
      (∀ z, matOpNorm (A₂ z - A₁ z) ≤ η) →
      ∀ k : Fin 2,
        ∃ (χ₁ ψ₁ χ₂ ψ₂ : Euc 2 → ℝ) (χ₁θ ψ₁θ : ℝ → Euc 2 → ℝ) (a₁ a₂ : ℝ),
          homMatrix hPDE (L₁ : ℝ) A₁ = a₁ • (1 : Mat 2) ∧
          homMatrix hPDE (L₂ : ℝ) A₂ = a₂ • (1 : Mat 2) ∧
          ContDiff ℝ ∞ χ₁ ∧ IsHexPeriodic (L₁ : ℝ) χ₁ ∧ (∫ z in hexCell (L₁ : ℝ), χ₁ z) = 0 ∧
          ContDiff ℝ ∞ ψ₁ ∧ IsHexPeriodic (L₁ : ℝ) ψ₁ ∧ (∫ z in hexCell (L₁ : ℝ), ψ₁ z) = 0 ∧
          (∀ z, (Matrix.toEuclideanLin (A₁ z)) (EuclideanSpace.single k 1 + gradVec χ₁ z) -
            a₁ • EuclideanSpace.single k 1 = perpGrad ψ₁ z) ∧
          ContDiff ℝ ∞ χ₂ ∧ IsHexPeriodic (L₂ : ℝ) χ₂ ∧ (∫ z in hexCell (L₂ : ℝ), χ₂ z) = 0 ∧
          ContDiff ℝ ∞ ψ₂ ∧ IsHexPeriodic (L₂ : ℝ) ψ₂ ∧ (∫ z in hexCell (L₂ : ℝ), ψ₂ z) = 0 ∧
          (∀ z, (Matrix.toEuclideanLin (A₂ z)) (EuclideanSpace.single k 1 + gradVec χ₂ z) -
            a₂ • EuclideanSpace.single k 1 = perpGrad ψ₂ z) ∧
          ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => χ₁θ p.1 p.2) ∧
          ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => ψ₁θ p.1 p.2) ∧
          (∀ θ, IsHexPeriodic (L₁ : ℝ) (χ₁θ θ) ∧ IsHexPeriodic (L₁ : ℝ) (ψ₁θ θ) ∧
            χ₁θ (θ + 2 * Real.pi) = χ₁θ θ ∧ ψ₁θ (θ + 2 * Real.pi) = ψ₁θ θ ∧
            ∀ z, (Matrix.toEuclideanLin (A₁ z + η • radialMat θ))
              (EuclideanSpace.single k 1 + gradVec (χ₁θ θ) z) -
              (Matrix.toEuclideanLin (homMatrix hPDE (L₁ : ℝ) (fun w => A₁ w + η • radialMat θ)))
                (EuclideanSpace.single k 1) = perpGrad (ψ₁θ θ) z) ∧
          Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), ‖gradVec χ₁ z‖ ^ 2)) +
          Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), ‖gradVec ψ₁ z‖ ^ 2)) +
          (L₁ : ℝ)⁻¹ * (Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), (χ₁ z) ^ 2)) +
            Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), (ψ₁ z) ^ 2))) ≤ C₁ ∧
          (∀ θ : ℝ,
            Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), ‖gradVec (χ₁θ θ) z‖ ^ 2)) +
            Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), ‖gradVec (ψ₁θ θ) z‖ ^ 2)) +
            (L₁ : ℝ)⁻¹ * (Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), (χ₁θ θ z) ^ 2)) +
              Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), (ψ₁θ θ z) ^ 2))) ≤ C₁) ∧
          (∀ θ : ℝ,
            Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), ‖gradVec (fun z => deriv (fun s => χ₁θ s z) θ) z‖ ^ 2)) +
            Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), ‖gradVec (fun z => deriv (fun s => ψ₁θ s z) θ) z‖ ^ 2)) +
            (L₁ : ℝ)⁻¹ * (Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), (deriv (fun s => χ₁θ s z) θ) ^ 2)) +
              Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), (deriv (fun s => ψ₁θ s z) θ) ^ 2))) ≤ C₁ * η) ∧
          (∀ θ : ℝ,
            Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), ‖gradVec (fun z => χ₁θ θ z - χ₁ z) z‖ ^ 2)) +
            Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), ‖gradVec (fun z => ψ₁θ θ z - ψ₁ z) z‖ ^ 2)) +
            (L₁ : ℝ)⁻¹ * (Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), (χ₁θ θ z - χ₁ z) ^ 2)) +
              Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), (ψ₁θ θ z - ψ₁ z) ^ 2))) ≤ C₁ * η) ∧
          Real.sqrt ((volume (hexCell (L₂ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₂ : ℝ), ‖gradVec (fun z => χ₂ z - χ₁ z) z‖ ^ 2)) +
          (L₂ : ℝ)⁻¹ * Real.sqrt ((volume (hexCell (L₂ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₂ : ℝ), (χ₂ z - χ₁ z) ^ 2)) +
          Real.sqrt ((volume (hexCell (L₂ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₂ : ℝ), ‖gradVec (fun z => ψ₂ z - ψ₁ z) z‖ ^ 2)) +
          (L₂ : ℝ)⁻¹ * Real.sqrt ((volume (hexCell (L₂ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₂ : ℝ), (ψ₂ z - ψ₁ z) ^ 2)) ≤ C₁ * η := by
  obtain ⟨C_P, hCP_pos, hCP⟩ := poincare_hexCell
  obtain ⟨C_hom, _, hHomPert⟩ := hom_perturbation_D6 hPDE
  refine ⟨24 * (1 + C_P), by positivity, ?_⟩
  intro L₁ L₂ hL₁ hL₂ hdvd A₁ A₂ η hη_pos hη_le
    hA₁_s hA₁_p hA₁_D6 hA₁_sym hA₁_d
    hA₂_s hA₂_p hA₂_D6 hA₂_sym hA₂_d hdiff k
  have hL₁_pos : (0 : ℝ) < (L₁ : ℝ) := Nat.cast_pos.mpr hL₁
  have hL₂_pos : (0 : ℝ) < (L₂ : ℝ) := Nat.cast_pos.mpr hL₂
  set ek : Euc 2 := EuclideanSpace.single k (1 : ℝ)
  have hek_norm : ‖ek‖ = 1 := norm_single_one k
  -- Ellipticity and operator bounds for A₁, A₂, and B_θ := A₁ + η M(θ)
  have hA₁_ell_all := elliptic_of_opNorm_sub_one_le_quarter hA₁_sym (fun z ξ => by
    calc ‖(Matrix.toEuclideanLin (A₁ z - 1)) ξ‖
        ≤ matOpNorm (A₁ z - 1) * ‖ξ‖ := norm_toEuclideanLin_le _ _
      _ ≤ (1 / 8 : ℝ) * ‖ξ‖ := by gcongr; exact hA₁_d z
      _ ≤ (1 / 4 : ℝ) * ‖ξ‖ := by nlinarith [norm_nonneg ξ])
  have hA₂_ell_all := elliptic_of_opNorm_sub_one_le_quarter hA₂_sym (fun z ξ => by
    calc ‖(Matrix.toEuclideanLin (A₂ z - 1)) ξ‖
        ≤ matOpNorm (A₂ z - 1) * ‖ξ‖ := norm_toEuclideanLin_le _ _
      _ ≤ (1 / 8 : ℝ) * ‖ξ‖ := by gcongr; exact hA₂_d z
      _ ≤ (1 / 4 : ℝ) * ‖ξ‖ := by nlinarith [norm_nonneg ξ])
  have hBθ_s : ∀ θ : ℝ, IsSmoothMat (fun z => A₁ z + η • radialMat θ) := fun θ i j =>
    (hA₁_s i j).add contDiff_const
  have hBθ_p : ∀ θ : ℝ, IsHexPeriodic (L₁ : ℝ) (fun z => A₁ z + η • radialMat θ) := fun θ y n₁ n₂ => by
    simp [hA₁_p y n₁ n₂]
  have hBθ_ell_all : ∀ θ : ℝ,
      IsSymmElliptic (fun z => A₁ z + η • radialMat θ) (3 / 4) (5 / 4) ∧
      IsSymmElliptic (fun z => A₁ z + η • radialMat θ) (1 / 2) 2 ∧
      ∀ z ξ, ‖(Matrix.toEuclideanLin (A₁ z + η • radialMat θ)) ξ‖ ≤ (5 / 4 : ℝ) * ‖ξ‖ := by
    intro θ
    refine elliptic_of_opNorm_sub_one_le_quarter (fun z => by
      show (A₁ z + η • radialMat θ).transpose = A₁ z + η • radialMat θ
      rw [Matrix.transpose_add, Matrix.transpose_smul, hA₁_sym z, (radialMat_props θ).1])
      (fun z ξ => ?_)
    have hsplit : (Matrix.toEuclideanLin (A₁ z + η • radialMat θ - 1)) ξ =
        (Matrix.toEuclideanLin (A₁ z - 1)) ξ + η • (Matrix.toEuclideanLin (radialMat θ)) ξ := by
      have : A₁ z + η • radialMat θ - 1 = (A₁ z - 1) + η • radialMat θ := by abel
      rw [this, toEuclideanLin_add_apply, toEuclideanLin_smul_apply]
    rw [hsplit]
    calc ‖(Matrix.toEuclideanLin (A₁ z - 1)) ξ + η • (Matrix.toEuclideanLin (radialMat θ)) ξ‖
        ≤ ‖(Matrix.toEuclideanLin (A₁ z - 1)) ξ‖ + ‖η • (Matrix.toEuclideanLin (radialMat θ)) ξ‖ :=
          norm_add_le _ _
      _ = ‖(Matrix.toEuclideanLin (A₁ z - 1)) ξ‖ + |η| * ‖(Matrix.toEuclideanLin (radialMat θ)) ξ‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ matOpNorm (A₁ z - 1) * ‖ξ‖ + η * (matOpNorm (radialMat θ) * ‖ξ‖) := by
          rw [abs_of_pos hη_pos]
          gcongr
          · exact norm_toEuclideanLin_le _ _
          · exact norm_toEuclideanLin_le _ _
      _ ≤ (1 / 8 : ℝ) * ‖ξ‖ + (1 / 8 : ℝ) * (1 * ‖ξ‖) := by
          have h1 : matOpNorm (A₁ z - 1) * ‖ξ‖ ≤ (1 / 8 : ℝ) * ‖ξ‖ :=
            mul_le_mul_of_nonneg_right (hA₁_d z) (norm_nonneg ξ)
          have h2 : matOpNorm (radialMat θ) * ‖ξ‖ ≤ 1 * ‖ξ‖ :=
            mul_le_mul_of_nonneg_right (radialMat_props θ).2.2 (norm_nonneg ξ)
          have h3 : η * (matOpNorm (radialMat θ) * ‖ξ‖) ≤ (1 / 8 : ℝ) * (1 * ‖ξ‖) := by
            have := mul_le_mul_of_nonneg_left h2 (le_of_lt hη_pos)
            nlinarith [norm_nonneg ξ]
          linarith
      _ = (1 / 4 : ℝ) * ‖ξ‖ := by ring
  -- Homogenized matrices a₁ I, a₂ I, and smooth 2π-periodic Abar(θ)
  obtain ⟨a₁, c₁, _, _, hHom₁, _, hAbar_all⟩ :=
    hHomPert (L₁ : ℝ) hL₁_pos A₁ hA₁_s hA₁_p hA₁_D6 hA₁_sym (1 / 8) (by norm_num) le_rfl hA₁_d
  obtain ⟨hAbar_s, _, hAbar_per, _, _⟩ := hAbar_all η (by rw [abs_of_pos hη_pos]; exact hη_le)
  obtain ⟨a₂, _, _, _, hHom₂, _, _⟩ :=
    hHomPert (L₂ : ℝ) hL₂_pos A₂ hA₂_s hA₂_p hA₂_D6 hA₂_sym (1 / 8) (by norm_num) le_rfl hA₂_d
  set Abar : ℝ → Mat 2 := fun θ => homMatrix hPDE (L₁ : ℝ) (fun w => A₁ w + η • radialMat θ)
  obtain ⟨χ₁, ψ₁, hχ₁_s, hχ₁_p, hχ₁_m, hχ₁_eq, hψ₁_s, hψ₁_p, hψ₁_m, hψ₁_eq⟩ :=
    corrector_build_single hPDE hL₁_pos hA₁_s hA₁_p hA₁_ell_all.2.1 hHom₁ k
  obtain ⟨χ₂, ψ₂, hχ₂_s, hχ₂_p, hχ₂_m, hχ₂_eq, hψ₂_s, hψ₂_p, hψ₂_m, hψ₂_eq⟩ :=
    corrector_build_single hPDE hL₂_pos hA₂_s hA₂_p hA₂_ell_all.2.1 hHom₂ k
  obtain ⟨χ₁θ, ψ₁θ, hχ₁θ_pair_s, hψ₁θ_pair_s, hχ₁θ_z_s, hχ₁θ_p, hχ₁θ_m,
    hψ₁θ_z_s, hψ₁θ_p, hψ₁θ_m, hχ₁θ_2pi, hψ₁θ_2pi, hχ₁θ_eq, hψ₁θ_eq, hgrad_χ₁θ_pair_s⟩ :=
    corrector_build_theta hPDE hL₁_pos hη_pos hη_le hA₁_s hA₁_p hA₁_sym hA₁_d
      hBθ_s hBθ_p hBθ_ell_all rfl hAbar_s hAbar_per k
  -- Bound 1: uniform energy bound for (χ₁, ψ₁)
  have hbunif1 := corrector_bound_unif hCP_pos hCP hL₁_pos hA₁_s hA₁_p hA₁_ell_all k (a₁ • ek)
    hχ₁_s hχ₁_p hχ₁_m hψ₁_s hψ₁_p hψ₁_m hχ₁_eq hψ₁_eq
  -- Bound 2: uniform energy bound for (χ₁θ θ, ψ₁θ θ)
  have hbunif2 : ∀ θ : ℝ,
      Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ *
        (∫ z in hexCell (L₁ : ℝ), ‖ek + gradVec (χ₁θ θ) z‖ ^ 2)) ≤ 3 ∧
      Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), ‖gradVec (χ₁θ θ) z‖ ^ 2)) +
      Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), ‖gradVec (ψ₁θ θ) z‖ ^ 2)) +
      (L₁ : ℝ)⁻¹ * (Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), (χ₁θ θ z) ^ 2)) +
        Real.sqrt ((volume (hexCell (L₁ : ℝ))).toReal⁻¹ * (∫ z in hexCell (L₁ : ℝ), (ψ₁θ θ z) ^ 2))) ≤
        24 * (1 + C_P) := fun θ =>
    corrector_bound_unif hCP_pos hCP hL₁_pos (hBθ_s θ) (hBθ_p θ) (hBθ_ell_all θ) k
      ((Matrix.toEuclideanLin (Abar θ)) ek)
      (hχ₁θ_z_s θ) (hχ₁θ_p θ) (hχ₁θ_m θ) (hψ₁θ_z_s θ) (hψ₁θ_p θ) (hψ₁θ_m θ) (hχ₁θ_eq θ) (hψ₁θ_eq θ)
  -- Bound 3: O(η) bound for θ-derivatives (∂_θ χ₁θ, ∂_θ ψ₁θ)
  have hbound3 := corrector_bound_deriv hCP_pos hCP hL₁_pos hη_pos hA₁_s hA₁_p k hAbar_s
    hχ₁θ_pair_s hψ₁θ_pair_s hχ₁θ_p hψ₁θ_p hχ₁θ_m hψ₁θ_m hBθ_s hBθ_p hBθ_ell_all
    hχ₁θ_eq hψ₁θ_eq hgrad_χ₁θ_pair_s (fun θ => (hbunif2 θ).1)
  -- Bound 4: O(η) bound for differences (χ₁θ θ - χ₁, ψ₁θ θ - ψ₁)
  have hbound4 := corrector_bound_theta_diff hCP_pos hCP hL₁_pos hη_pos hA₁_s k
    hχ₁_s hχ₁_p hχ₁_m hψ₁_s hψ₁_p hψ₁_m hχ₁_eq hψ₁_eq
    hχ₁θ_z_s hχ₁θ_p hχ₁θ_m hψ₁θ_z_s hψ₁θ_p hψ₁θ_m
    hBθ_s hBθ_p hBθ_ell_all hχ₁θ_eq hψ₁θ_eq hbunif1.1
  -- Bound 5: O(η) incremental split (χ₂ - χ₁, ψ₂ - ψ₁) on Y_{L₂}
  have hbound5 := corrector_bound_scale_diff hCP_pos hCP hL₁_pos hL₂_pos hL₂ hdvd hη_pos
    hA₁_s hA₁_p hA₂_s hA₂_p hA₂_ell_all hdiff k
    hχ₁_s hχ₁_p hχ₁_m hψ₁_s hψ₁_p hψ₁_m hχ₁_eq hψ₁_eq
    hχ₂_s hχ₂_p hχ₂_m hψ₂_s hψ₂_p hψ₂_m hχ₂_eq hψ₂_eq hbunif1.1
  exact ⟨χ₁, ψ₁, χ₂, ψ₂, χ₁θ, ψ₁θ, a₁, a₂,
    hHom₁, hHom₂,
    hχ₁_s, hχ₁_p, hχ₁_m, hψ₁_s, hψ₁_p, hψ₁_m, hψ₁_eq,
    hχ₂_s, hχ₂_p, hχ₂_m, hψ₂_s, hψ₂_p, hψ₂_m, hψ₂_eq,
    hχ₁θ_pair_s, hψ₁θ_pair_s,
    fun θ => ⟨hχ₁θ_p θ, hψ₁θ_p θ, hχ₁θ_2pi θ, hψ₁θ_2pi θ, hψ₁θ_eq θ⟩,
    hbunif1.2, fun θ => (hbunif2 θ).2, hbound3, hbound4, hbound5⟩

end AlmostPeriodicLipschitzFailure
