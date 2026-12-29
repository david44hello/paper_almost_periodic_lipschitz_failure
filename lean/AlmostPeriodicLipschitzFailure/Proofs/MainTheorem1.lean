module
-- Copyright (C) the author 2026--now. See LICENSE.

public import AlmostPeriodicLipschitzFailure.Defs.Basic
public import AlmostPeriodicLipschitzFailure.Proofs.Dyadic
public import AlmostPeriodicLipschitzFailure.Proofs.HexMedia
public import AlmostPeriodicLipschitzFailure.Proofs.IBPAndPoincare
public import AlmostPeriodicLipschitzFailure.Proofs.MaxPrinciple
public import AlmostPeriodicLipschitzFailure.Proofs.GluedProfile
public import AlmostPeriodicLipschitzFailure.Proofs.DirectSumLift

@[expose] public section

open scoped ContDiff RealInnerProductSpace
open Filter MeasureTheory Set Topology

namespace AlmostPeriodicLipschitzFailure

/-!
# Section 5: Proof of Theorem 1.1
-/

/-! ### Private helper lemmas for linear algebra, gradients, volumes, and `L²` estimates -/

private def coordLin {d : ℕ} (i : Fin d) : Euc d →ₗ[ℝ] ℝ where
  toFun y := y i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma continuous_coord {d : ℕ} (i : Fin d) :
    Continuous (fun y : Euc d => y i) :=
  (coordLin i).toContinuousLinearMap.continuous

private lemma contDiff_coord {d : ℕ} (i : Fin d) :
    ContDiff ℝ ∞ (fun y : Euc d => y i) :=
  (coordLin i).toContinuousLinearMap.contDiff

private lemma toEuclideanLin_apply_coord {d : ℕ} (M : Mat d) (ξ : Euc d) (i : Fin d) :
    (Matrix.toEuclideanLin M ξ) i = ∑ j : Fin d, M i j * ξ j := by
  change Matrix.mulVec M ξ.ofLp i = ∑ j : Fin d, M i j * ξ j
  simp [Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_one {d : ℕ} (ξ : Euc d) :
    Matrix.toEuclideanLin (1 : Mat d) ξ = ξ := by
  ext i
  rw [toEuclideanLin_apply_coord]
  simp [Matrix.one_apply]

private lemma inner_toEuclideanLin_self {d : ℕ} (M : Mat d) (ξ : Euc d) :
    inner ℝ ((Matrix.toEuclideanLin M) ξ) ξ = quadForm M ξ := by
  rw [quadForm, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_coord, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma norm_toEuclideanLin_le {d : ℕ} {M : Mat d} {C : ℝ}
    (hM : matOpNorm (M - 1) ≤ C) (ξ : Euc d) :
    ‖Matrix.toEuclideanLin M ξ‖ ≤ (C + 1) * ‖ξ‖ := by
  have h1 : Matrix.toEuclideanLin M ξ = Matrix.toEuclideanLin (M - 1) ξ + ξ := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one, sub_add_cancel]
  have hop : ‖Matrix.toEuclideanLin (M - 1) ξ‖ ≤ matOpNorm (M - 1) * ‖ξ‖ :=
    ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin (M - 1)).toContinuousLinearMap ξ
  have htri : ‖Matrix.toEuclideanLin (M - 1) ξ + ξ‖ ≤
      ‖Matrix.toEuclideanLin (M - 1) ξ‖ + ‖ξ‖ := norm_add_le _ _
  rw [h1]
  nlinarith [norm_nonneg ξ]

private lemma isSymmElliptic_mono {d : ℕ} {A : Euc d → Mat d} {lam₁ lam₂ Lam₁ Lam₂ : ℝ}
    (h : IsSymmElliptic A lam₁ Lam₁) (hlam : lam₂ ≤ lam₁) (hLam : Lam₁ ≤ Lam₂) :
    IsSymmElliptic A lam₂ Lam₂ := by
  refine ⟨h.1, fun y ξ => ⟨?_, ?_⟩⟩
  · exact le_trans (mul_le_mul_of_nonneg_right hlam (sq_nonneg _)) (h.2 y ξ).1
  · exact le_trans (h.2 y ξ).2 (mul_le_mul_of_nonneg_right hLam (sq_nonneg _))

private lemma aestronglyMeasurable_inner {μ : Measure (Euc 2)} {f g : Euc 2 → Euc 2}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun y => inner ℝ (f y) (g y)) μ := by
  have hEq : (fun y => inner ℝ (f y) (g y)) =
      fun y => ∑ i : Fin 2, (g y i) * (f y i) := by
    funext y
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [hEq]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
    ((continuous_coord i).comp_aestronglyMeasurable hg).mul
      ((continuous_coord i).comp_aestronglyMeasurable hf)

private lemma aestronglyMeasurable_toEuclideanLin {μ : Measure (Euc 2)}
    {A : Euc 2 → Mat 2} (hA : IsSmoothMat A) {G : Euc 2 → Euc 2}
    (hG : AEStronglyMeasurable G μ) :
    AEStronglyMeasurable (fun y => Matrix.toEuclideanLin (A y) (G y)) μ := by
  have hEq : (fun y => Matrix.toEuclideanLin (A y) (G y)) =
      fun y => ∑ i : Fin 2, (∑ j : Fin 2, A y i j * G y j) •
        EuclideanSpace.single i (1 : ℝ) := by
    funext y
    ext k
    rw [toEuclideanLin_apply_coord]
    fin_cases k <;> simp [Fin.sum_univ_two]
  rw [hEq]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_
  have hsc : AEStronglyMeasurable (fun y => ∑ j : Fin 2, A y i j * G y j) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
      ((hA i j).continuous.aestronglyMeasurable).mul
        ((continuous_coord j).comp_aestronglyMeasurable hG)
  exact hsc.smul_const (EuclideanSpace.single i (1 : ℝ))

private lemma norm_sq_euc2 (y : Euc 2) : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma gradVec_add {f g : Euc 2 → ℝ} {y : Euc 2}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    gradVec (fun z => f z + g z) y = gradVec f y + gradVec g y := by
  have hfg : HasFDerivAt (fun z => f z + g z) (fderiv ℝ f y + fderiv ℝ g y) y :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  ext i
  change fderiv ℝ (fun z => f z + g z) y (EuclideanSpace.single i (1 : ℝ)) =
    fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ)) +
    fderiv ℝ g y (EuclideanSpace.single i (1 : ℝ))
  rw [hfg.fderiv]; rfl

private lemma gradVec_sub {f g : Euc 2 → ℝ} {y : Euc 2}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    gradVec (fun z => f z - g z) y = gradVec f y - gradVec g y := by
  have hfg : HasFDerivAt (fun z => f z - g z) (fderiv ℝ f y - fderiv ℝ g y) y :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  ext i
  change fderiv ℝ (fun z => f z - g z) y (EuclideanSpace.single i (1 : ℝ)) =
    fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ)) -
    fderiv ℝ g y (EuclideanSpace.single i (1 : ℝ))
  rw [hfg.fderiv]; rfl

private lemma gradVec_neg (f : Euc 2 → ℝ) (y : Euc 2) :
    gradVec (fun z => -(f z)) y = -(gradVec f y) := by
  ext i
  change fderiv ℝ (-f) y (EuclideanSpace.single i (1 : ℝ)) =
    -(fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ)))
  rw [fderiv_neg]; rfl

private lemma gradVec_mul {f g : Euc 2 → ℝ} {y : Euc 2}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    gradVec (fun z => f z * g z) y = g y • gradVec f y + f y • gradVec g y := by
  have hfg : HasFDerivAt (fun z => f z * g z)
      (f y • fderiv ℝ g y + g y • fderiv ℝ f y) y :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  ext i
  change fderiv ℝ (fun z => f z * g z) y (EuclideanSpace.single i (1 : ℝ)) =
    g y * fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ)) +
    f y * fderiv ℝ g y (EuclideanSpace.single i (1 : ℝ))
  rw [hfg.fderiv]
  change f y * fderiv ℝ g y (EuclideanSpace.single i (1 : ℝ)) +
      g y * fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ)) = _
  ring

private lemma gradVec_comp_real {h : ℝ → ℝ} {g : Euc 2 → ℝ} {y : Euc 2}
    (hh : DifferentiableAt ℝ h (g y)) (hg : DifferentiableAt ℝ g y) :
    gradVec (fun z => h (g z)) y = deriv h (g y) • gradVec g y := by
  ext i
  change fderiv ℝ (fun z => h (g z)) y (EuclideanSpace.single i (1 : ℝ)) =
    deriv h (g y) * fderiv ℝ g y (EuclideanSpace.single i (1 : ℝ))
  have hcomp : HasFDerivAt (fun z => h (g z))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv h (g y))).comp
        (fderiv ℝ g y)) y :=
    hh.hasDerivAt.hasFDerivAt.comp y hg.hasFDerivAt
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  change (fderiv ℝ g y) (EuclideanSpace.single i (1 : ℝ)) * deriv h (g y) = _
  ring

private lemma gradVec_const_mul (c : ℝ) {g : Euc 2 → ℝ} {y : Euc 2}
    (hg : DifferentiableAt ℝ g y) :
    gradVec (fun z => c * g z) y = c • gradVec g y := by
  have h := gradVec_mul (differentiableAt_const c) hg
  rw [h]
  ext i
  simp [gradVec, fderiv_const]

private lemma gradVec_const_sub (c : ℝ) {g : Euc 2 → ℝ} {y : Euc 2}
    (hg : DifferentiableAt ℝ g y) :
    gradVec (fun z => c - g z) y = -(gradVec g y) := by
  have h := gradVec_sub (differentiableAt_const c) hg
  rw [h]
  ext i
  simp [gradVec, fderiv_const]

private lemma gradVec_eq_of_eventuallyEq {f g : Euc 2 → ℝ} {y : Euc 2}
    (h : f =ᶠ[𝓝 y] g) : gradVec f y = gradVec g y := by
  ext i
  change fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ)) =
    fderiv ℝ g y (EuclideanSpace.single i (1 : ℝ))
  rw [h.fderiv_eq]

private lemma gradVec_eq_zero_of_not_mem_tsupport {φ : Euc 2 → ℝ} {y : Euc 2}
    (hy : y ∉ tsupport φ) : gradVec φ y = 0 := by
  have hev : φ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨(tsupport φ)ᶜ, ?_, ?_⟩
    · exact (isClosed_tsupport φ).isOpen_compl.mem_nhds hy
    · intro z hz
      exact Function.notMem_support.mp fun hsup => hz (subset_tsupport φ hsup)
  rw [gradVec_eq_of_eventuallyEq hev]
  ext i
  change fderiv ℝ (fun _ : Euc 2 => (0 : ℝ)) y (EuclideanSpace.single i (1 : ℝ)) = 0
  simp [fderiv_const]

private lemma gradVec_coord (k : Fin 2) (y : Euc 2) :
    gradVec (fun z : Euc 2 => z k) y = EuclideanSpace.single k (1 : ℝ) := by
  have hc : HasFDerivAt (fun z : Euc 2 => z k) (coordLin k).toContinuousLinearMap y :=
    (coordLin k).toContinuousLinearMap.hasFDerivAt
  ext i
  change fderiv ℝ (fun z : Euc 2 => z k) y (EuclideanSpace.single i (1 : ℝ)) =
    EuclideanSpace.single k (1 : ℝ) i
  rw [hc.fderiv]
  change EuclideanSpace.single i (1 : ℝ) k = EuclideanSpace.single k (1 : ℝ) i
  fin_cases k <;> fin_cases i <;> simp

private lemma gradVec_linear_x0 (c : ℝ) (y : Euc 2) :
    gradVec (fun z : Euc 2 => c * z 0) y = c • EuclideanSpace.single 0 (1 : ℝ) := by
  have hd : DifferentiableAt ℝ (fun z : Euc 2 => z 0) y :=
    (coordLin (0 : Fin 2)).toContinuousLinearMap.differentiableAt
  rw [gradVec_const_mul c hd, gradVec_coord 0 y]

private lemma gradVec_norm_sq (y : Euc 2) :
    gradVec (fun z : Euc 2 => ‖z‖ ^ 2) y = (2 : ℝ) • y := by
  have hd0 : DifferentiableAt ℝ (fun z : Euc 2 => z 0) y :=
    (coordLin (0 : Fin 2)).toContinuousLinearMap.differentiableAt
  have hd1 : DifferentiableAt ℝ (fun z : Euc 2 => z 1) y :=
    (coordLin (1 : Fin 2)).toContinuousLinearMap.differentiableAt
  have hd00 : DifferentiableAt ℝ (fun z : Euc 2 => z 0 * z 0) y := hd0.mul hd0
  have hd11 : DifferentiableAt ℝ (fun z : Euc 2 => z 1 * z 1) y := hd1.mul hd1
  have hfn : (fun z : Euc 2 => ‖z‖ ^ 2) = fun z => z 0 * z 0 + z 1 * z 1 := by
    funext z; rw [norm_sq_euc2, sq, sq]
  rw [hfn, gradVec_add hd00 hd11, gradVec_mul hd0 hd0, gradVec_mul hd1 hd1,
    gradVec_coord 0 y, gradVec_coord 1 y]
  ext i
  fin_cases i <;> simp <;> ring

/-! ### 2D ball and annulus volumes -/

private lemma volume_ball_toReal {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball (0 : Euc 2) r)).toReal =
      r ^ 2 * (volume (Metric.ball (0 : Euc 2) 1)).toReal := by
  rw [Measure.addHaar_ball (volume : Measure (Euc 2)) (0 : Euc 2) hr.le, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r)]

private lemma volume_ball_toReal_pos {r : ℝ} (hr : 0 < r) :
    0 < (volume (Metric.ball (0 : Euc 2) r)).toReal :=
  ENNReal.toReal_pos (Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr hr))
    measure_ball_lt_top.ne

private lemma volume_closedBall_eq_volume_ball {r : ℝ} (hr : 0 < r) :
    volume (Metric.closedBall (0 : Euc 2) r) = volume (Metric.ball (0 : Euc 2) r) := by
  apply le_antisymm _ (measure_mono Metric.ball_subset_closedBall)
  have hle : ∀ n : ℕ, volume (Metric.closedBall (0 : Euc 2) r) ≤
      ENNReal.ofReal ((r * (1 + ((n : ℝ) + 1)⁻¹)) ^ 2) * volume (Metric.ball (0 : Euc 2) 1) := by
    intro n
    have hrn : 0 < r * (1 + ((n : ℝ) + 1)⁻¹) := by positivity
    have hsub : Metric.closedBall (0 : Euc 2) r ⊆
        Metric.ball (0 : Euc 2) (r * (1 + ((n : ℝ) + 1)⁻¹)) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      rw [Metric.mem_ball, dist_zero_right]
      have hpos : 0 < r * ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    calc volume (Metric.closedBall (0 : Euc 2) r)
        ≤ volume (Metric.ball (0 : Euc 2) (r * (1 + ((n : ℝ) + 1)⁻¹))) := measure_mono hsub
      _ = ENNReal.ofReal ((r * (1 + ((n : ℝ) + 1)⁻¹)) ^ 2) * volume (Metric.ball (0 : Euc 2) 1) := by
          rw [Measure.addHaar_ball (volume : Measure (Euc 2)) (0 : Euc 2) hrn.le,
            finrank_euclideanSpace_fin]
  have h1 : Tendsto (fun n : ℕ => (r * (1 + ((n : ℝ) + 1)⁻¹)) ^ 2) atTop (𝓝 (r ^ 2)) := by
    have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hr' : Tendsto (fun n : ℕ => r * (1 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add h0)
    exact hr'.pow 2
  have htend : Tendsto (fun n : ℕ =>
      ENNReal.ofReal ((r * (1 + ((n : ℝ) + 1)⁻¹)) ^ 2) * volume (Metric.ball (0 : Euc 2) 1))
      atTop (𝓝 (ENNReal.ofReal (r ^ 2) * volume (Metric.ball (0 : Euc 2) 1))) :=
    ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto (r ^ 2)).comp h1)
      (Or.inr measure_ball_lt_top.ne)
  rw [Measure.addHaar_ball (volume : Measure (Euc 2)) (0 : Euc 2) hr.le, finrank_euclideanSpace_fin]
  exact ge_of_tendsto' htend hle

private lemma volume_sphere_eq_zero {r : ℝ} (hr : 0 < r) :
    volume (Metric.sphere (0 : Euc 2) r) = 0 := by
  have hset : Metric.sphere (0 : Euc 2) r =
      Metric.closedBall (0 : Euc 2) r \ Metric.ball (0 : Euc 2) r := by
    ext y
    simp only [Metric.mem_sphere, mem_diff, Metric.mem_closedBall, Metric.mem_ball,
      dist_zero_right, not_lt]
    constructor
    · intro h; exact ⟨h.le, h.ge⟩
    · intro ⟨h1, h2⟩; exact le_antisymm h1 h2
  rw [hset, measure_diff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
    measure_ball_lt_top.ne, volume_closedBall_eq_volume_ball hr, tsub_self]

private lemma volume_closedAnnulus_two {ρ : ℝ} (hρ : 0 < ρ) :
    (volume (closedAnnulus ρ (2 * ρ))).toReal =
      3 * (volume (Metric.ball (0 : Euc 2) ρ)).toReal := by
  have hset : closedAnnulus ρ (2 * ρ) =
      Metric.closedBall (0 : Euc 2) (2 * ρ) \ Metric.ball (0 : Euc 2) ρ := by
    ext y
    simp only [closedAnnulus, mem_setOf_eq, mem_diff, Metric.mem_closedBall,
      Metric.mem_ball, dist_zero_right, not_lt]
    tauto
  have hsub : Metric.ball (0 : Euc 2) ρ ⊆ Metric.closedBall (0 : Euc 2) (2 * ρ) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  rw [hset, measure_diff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    volume_closedBall_eq_volume_ball (by linarith : 0 < 2 * ρ),
    ENNReal.toReal_sub_of_le (measure_mono (Metric.ball_subset_ball (by linarith)))
      measure_ball_lt_top.ne,
    volume_ball_toReal (by linarith : 0 < 2 * ρ), volume_ball_toReal hρ]
  ring

private lemma measurableSet_closedAnnulus (r₁ r₂ : ℝ) :
    MeasurableSet (closedAnnulus r₁ r₂) := by
  have hset : closedAnnulus r₁ r₂ =
      Metric.closedBall (0 : Euc 2) r₂ \ Metric.ball (0 : Euc 2) r₁ := by
    ext y
    simp only [closedAnnulus, mem_setOf_eq, mem_diff, Metric.mem_closedBall,
      Metric.mem_ball, dist_zero_right, not_lt]
    tauto
  rw [hset]
  exact measurableSet_closedBall.diff measurableSet_ball

/-! ### Elementary `L²` Cauchy–Schwarz and Minkowski inequalities -/

private lemma abs_integral_inner_le_sqrt_mul_sqrt
    {s : Set (Euc 2)} {f g : Euc 2 → Euc 2}
    (hf : IntegrableOn (fun y => ‖f y‖ ^ 2) s volume)
    (hg : IntegrableOn (fun y => ‖g y‖ ^ 2) s volume) :
    |∫ y in s, inner ℝ (f y) (g y)| ≤
      Real.sqrt (∫ y in s, ‖f y‖ ^ 2) * Real.sqrt (∫ y in s, ‖g y‖ ^ 2) := by
  set I := ∫ y in s, inner ℝ (f y) (g y)
  set A := ∫ y in s, ‖f y‖ ^ 2
  set B := ∫ y in s, ‖g y‖ ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  by_cases hfg : IntegrableOn (fun y => inner ℝ (f y) (g y)) s volume
  · have hYoung : ∀ t : ℝ, 0 < t → |I| ≤ (t / 2) * A + (1 / (2 * t)) * B := by
      intro t ht
      have hrhs_int : IntegrableOn
          (fun y => (t / 2) * ‖f y‖ ^ 2 + (1 / (2 * t)) * ‖g y‖ ^ 2) s volume :=
        (hf.const_mul (t / 2)).add (hg.const_mul (1 / (2 * t)))
      have hpt : ∀ y : Euc 2, |inner ℝ (f y) (g y)| ≤
          (t / 2) * ‖f y‖ ^ 2 + (1 / (2 * t)) * ‖g y‖ ^ 2 := by
        intro y
        have hcs : |inner ℝ (f y) (g y)| ≤ ‖f y‖ * ‖g y‖ := abs_real_inner_le_norm (f y) (g y)
        have hsq : 0 ≤ (t * ‖f y‖ - ‖g y‖) ^ 2 := sq_nonneg _
        have h2 : ‖f y‖ * ‖g y‖ ≤ (t / 2) * ‖f y‖ ^ 2 + (1 / (2 * t)) * ‖g y‖ ^ 2 := by
          have : 2 * t * (‖f y‖ * ‖g y‖) ≤ t ^ 2 * ‖f y‖ ^ 2 + ‖g y‖ ^ 2 := by nlinarith
          have h2t : 0 < 2 * t := by positivity
          rw [← mul_le_mul_iff_right₀ h2t]
          have hEq : ((t / 2) * ‖f y‖ ^ 2 + (1 / (2 * t)) * ‖g y‖ ^ 2) * (2 * t) =
              t ^ 2 * ‖f y‖ ^ 2 + ‖g y‖ ^ 2 := by
            field_simp
          linarith
        exact le_trans hcs h2
      have hval : ∫ y in s, ((t / 2) * ‖f y‖ ^ 2 + (1 / (2 * t)) * ‖g y‖ ^ 2) =
          (t / 2) * A + (1 / (2 * t)) * B := by
        rw [integral_add (hf.const_mul _) (hg.const_mul _),
          integral_const_mul, integral_const_mul]
      rw [abs_le]
      constructor
      · have hneg : -I = ∫ y in s, -(inner ℝ (f y) (g y)) := by rw [integral_neg]
        have h1 : -I ≤ (t / 2) * A + (1 / (2 * t)) * B := by
          rw [hneg, ← hval]
          exact integral_mono hfg.neg hrhs_int fun y => le_trans (neg_le_abs _) (hpt y)
        linarith
      · rw [← hval]
        exact integral_mono hfg hrhs_int fun y => le_trans (le_abs_self _) (hpt y)
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · rw [← hA0, Real.sqrt_zero, zero_mul]
      by_contra hpos
      push_neg at hpos
      have ht : 0 < (B + 1) / |I| := by positivity
      have hbd := hYoung ((B + 1) / |I|) ht
      rw [← hA0, mul_zero, zero_add] at hbd
      have hlt : 1 / (2 * ((B + 1) / |I|)) * B < |I| := by
        have hIne : |I| ≠ 0 := hpos.ne'
        have hB1 : B + 1 ≠ 0 := by linarith
        have h2B1 : 0 < 2 * (B + 1) := by linarith
        have : 1 / (2 * ((B + 1) / |I|)) * B = B * |I| / (2 * (B + 1)) := by
          field_simp [hIne, hB1]
        rw [this, div_lt_iff₀ h2B1]
        nlinarith [hB, hpos]
      linarith
    · rcases eq_or_lt_of_le hB with hB0 | hBpos
      · rw [← hB0, Real.sqrt_zero, mul_zero]
        by_contra hpos
        push_neg at hpos
        have ht : 0 < |I| / (A + 1) := by positivity
        have hbd := hYoung (|I| / (A + 1)) ht
        rw [← hB0, mul_zero, add_zero] at hbd
        have hlt : |I| / (A + 1) / 2 * A < |I| := by
          have h2A1 : 0 < 2 * (A + 1) := by linarith
          have hA1 : A + 1 ≠ 0 := by linarith
          have : |I| / (A + 1) / 2 * A = A * |I| / (2 * (A + 1)) := by
            field_simp [hA1]
          rw [this, div_lt_iff₀ h2A1]
          nlinarith [hA, hpos]
        linarith
      · have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hApos
        have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
        have ht : 0 < Real.sqrt B / Real.sqrt A := div_pos hsB hsA
        have hbd := hYoung (Real.sqrt B / Real.sqrt A) ht
        have hEq : (Real.sqrt B / Real.sqrt A / 2) * A +
            (1 / (2 * (Real.sqrt B / Real.sqrt A))) * B = Real.sqrt A * Real.sqrt B := by
          field_simp [hsA.ne', hsB.ne']
          rw [Real.sq_sqrt hA, Real.sq_sqrt hB]
          ring
        linarith
  · have hI0 : I = 0 := integral_undef hfg
    rw [hI0, abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private lemma integrableOn_inner_of_sq
    {s : Set (Euc 2)} {f g : Euc 2 → Euc 2}
    (hf_m : AEStronglyMeasurable f (volume.restrict s))
    (hg_m : AEStronglyMeasurable g (volume.restrict s))
    (hf : IntegrableOn (fun y => ‖f y‖ ^ 2) s volume)
    (hg : IntegrableOn (fun y => ‖g y‖ ^ 2) s volume) :
    IntegrableOn (fun y => inner ℝ (f y) (g y)) s volume := by
  refine ((hf.add hg).const_mul (1 / 2 : ℝ)).mono' (aestronglyMeasurable_inner hf_m hg_m) ?_
  filter_upwards with y
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have hcs := abs_real_inner_le_norm (f y) (g y)
  nlinarith [sq_nonneg (‖f y‖ - ‖g y‖)]

private lemma integrableOn_norm_add_sq
    {s : Set (Euc 2)} {f g : Euc 2 → Euc 2}
    (hf_m : AEStronglyMeasurable f (volume.restrict s))
    (hg_m : AEStronglyMeasurable g (volume.restrict s))
    (hf : IntegrableOn (fun y => ‖f y‖ ^ 2) s volume)
    (hg : IntegrableOn (fun y => ‖g y‖ ^ 2) s volume) :
    IntegrableOn (fun y => ‖f y + g y‖ ^ 2) s volume := by
  refine ((hf.add hg).const_mul (2 : ℝ)).mono'
    ((continuous_norm.comp_aestronglyMeasurable (hf_m.add hg_m)).pow 2) ?_
  filter_upwards with y
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f y + g y‖)]
  have htri : ‖f y + g y‖ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
  nlinarith [sq_nonneg (‖f y‖ - ‖g y‖), norm_nonneg (f y + g y)]

private lemma integrableOn_norm_sub_sq
    {s : Set (Euc 2)} {f g : Euc 2 → Euc 2}
    (hf_m : AEStronglyMeasurable f (volume.restrict s))
    (hg_m : AEStronglyMeasurable g (volume.restrict s))
    (hf : IntegrableOn (fun y => ‖f y‖ ^ 2) s volume)
    (hg : IntegrableOn (fun y => ‖g y‖ ^ 2) s volume) :
    IntegrableOn (fun y => ‖f y - g y‖ ^ 2) s volume := by
  have hg_neg : IntegrableOn (fun y => ‖-g y‖ ^ 2) s volume := by
    simpa [norm_neg] using hg
  simpa [sub_eq_add_neg] using integrableOn_norm_add_sq hf_m hg_m.neg hf hg_neg

private lemma sqrt_integral_add_le
    {s : Set (Euc 2)} {f g : Euc 2 → Euc 2}
    (hf_m : AEStronglyMeasurable f (volume.restrict s))
    (hg_m : AEStronglyMeasurable g (volume.restrict s))
    (hf : IntegrableOn (fun y => ‖f y‖ ^ 2) s volume)
    (hg : IntegrableOn (fun y => ‖g y‖ ^ 2) s volume) :
    Real.sqrt (∫ y in s, ‖f y + g y‖ ^ 2) ≤
      Real.sqrt (∫ y in s, ‖f y‖ ^ 2) + Real.sqrt (∫ y in s, ‖g y‖ ^ 2) := by
  have hfg := integrableOn_inner_of_sq hf_m hg_m hf hg
  have hA : 0 ≤ ∫ y in s, ‖f y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ ∫ y in s, ‖g y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hexp : (∫ y in s, ‖f y + g y‖ ^ 2) =
      (∫ y in s, ‖f y‖ ^ 2) + 2 * (∫ y in s, inner ℝ (f y) (g y)) + (∫ y in s, ‖g y‖ ^ 2) := by
    have hpt : (fun y => ‖f y + g y‖ ^ 2) =
        fun y => ‖f y‖ ^ 2 + 2 * inner ℝ (f y) (g y) + ‖g y‖ ^ 2 := by
      funext y
      rw [norm_add_sq_real]
    have hfg2 : IntegrableOn (fun y => 2 * inner ℝ (f y) (g y)) s volume := hfg.const_mul 2
    have h12 : IntegrableOn (fun y => ‖f y‖ ^ 2 + 2 * inner ℝ (f y) (g y)) s volume :=
      hf.add hfg2
    rw [hpt, integral_add h12 hg, integral_add hf hfg2, integral_const_mul]
  have hcs := le_trans (le_abs_self _) (abs_integral_inner_le_sqrt_mul_sqrt hf hg)
  have hle : ∫ y in s, ‖f y + g y‖ ^ 2 ≤
      (Real.sqrt (∫ y in s, ‖f y‖ ^ 2) + Real.sqrt (∫ y in s, ‖g y‖ ^ 2)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
    linarith
  calc Real.sqrt (∫ y in s, ‖f y + g y‖ ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∫ y in s, ‖f y‖ ^ 2) + Real.sqrt (∫ y in s, ‖g y‖ ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt (∫ y in s, ‖f y‖ ^ 2) + Real.sqrt (∫ y in s, ‖g y‖ ^ 2) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma sqrt_integral_finset_sum_le
    {ι : Type*} [DecidableEq ι] {s : Set (Euc 2)} (t : Finset ι) (f : ι → Euc 2 → Euc 2)
    (hf_m : ∀ i ∈ t, AEStronglyMeasurable (f i) (volume.restrict s))
    (hf : ∀ i ∈ t, IntegrableOn (fun y => ‖f i y‖ ^ 2) s volume) :
    AEStronglyMeasurable (fun y => ∑ i ∈ t, f i y) (volume.restrict s) ∧
    IntegrableOn (fun y => ‖∑ i ∈ t, f i y‖ ^ 2) s volume ∧
    Real.sqrt (∫ y in s, ‖∑ i ∈ t, f i y‖ ^ 2) ≤
      ∑ i ∈ t, Real.sqrt (∫ y in s, ‖f i y‖ ^ 2) := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨aestronglyMeasurable_const, ?_, ?_⟩
    · simp [integrableOn_zero]
    · simp
  | insert a t ha ih =>
    have hfm_a := hf_m a (Finset.mem_insert_self a t)
    have hf_a := hf a (Finset.mem_insert_self a t)
    obtain ⟨hm_t, hi_t, hle_t⟩ := ih
      (fun i hi => hf_m i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    refine ⟨hfm_a.add hm_t, integrableOn_norm_add_sq hfm_a hm_t hf_a hi_t, ?_⟩
    exact le_trans (sqrt_integral_add_le hfm_a hm_t hf_a hi_t) (add_le_add le_rfl hle_t)

/-! ### Smoothness, MVT, and `IsH10Grad` closure & energy bounds -/

private lemma uniqueDiffOn_closedBall_euc2 {R : ℝ} (hR : 0 < R) :
    UniqueDiffOn ℝ (Metric.closedBall (0 : Euc 2) R) :=
  uniqueDiffOn_convex (convex_closedBall (0 : Euc 2) R)
    ⟨0, interior_mono Metric.ball_subset_closedBall
      (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self hR)⟩

private lemma continuousOn_fderivWithin_grad {R : ℝ} (hR : 0 < R) {f : Euc 2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Metric.closedBall (0 : Euc 2) R)) :
    ∃ M : ℝ, 0 ≤ M ∧
      ContinuousOn (gradVec f) (Metric.ball (0 : Euc 2) R) ∧
      (∀ y ∈ Metric.ball (0 : Euc 2) R, ‖gradVec f y‖ ≤ M) ∧
      IntegrableOn (fun y => ‖gradVec f y‖ ^ 2) (Metric.ball (0 : Euc 2) R) volume := by
  have hcont_fd : ContinuousOn (fderivWithin ℝ f (Metric.closedBall (0 : Euc 2) R))
      (Metric.closedBall (0 : Euc 2) R) :=
    hf.continuousOn_fderivWithin (uniqueDiffOn_closedBall_euc2 hR) (by simp)
  let g : Euc 2 → Euc 2 := fun y =>
    (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i =>
      fderivWithin ℝ f (Metric.closedBall (0 : Euc 2) R) y (EuclideanSpace.single i (1 : ℝ))
  have hg_cont : ContinuousOn g (Metric.closedBall (0 : Euc 2) R) := by
    have hEq : g = fun y =>
        (fderivWithin ℝ f (Metric.closedBall (0 : Euc 2) R) y (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (fderivWithin ℝ f (Metric.closedBall (0 : Euc 2) R) y (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext y; ext k
      fin_cases k <;> simp [g]
    rw [hEq]
    have hev : ∀ i : Fin 2, ContinuousOn (fun y =>
        fderivWithin ℝ f (Metric.closedBall (0 : Euc 2) R) y (EuclideanSpace.single i (1 : ℝ)))
        (Metric.closedBall (0 : Euc 2) R) := fun i =>
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous).comp_continuousOn
        hcont_fd
    exact ((hev 0).smul continuousOn_const).add ((hev 1).smul continuousOn_const)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Euc 2) R).exists_bound_of_continuousOn hg_cont
  have hEqOn : EqOn (gradVec f) g (Metric.ball (0 : Euc 2) R) := by
    intro y hy
    have hmem : Metric.closedBall (0 : Euc 2) R ∈ 𝓝 y :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy) Metric.ball_subset_closedBall
    ext i
    change fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ)) =
      fderivWithin ℝ f (Metric.closedBall (0 : Euc 2) R) y (EuclideanSpace.single i (1 : ℝ))
    rw [fderivWithin_of_mem_nhds hmem]
  have hgrad_cont : ContinuousOn (gradVec f) (Metric.ball (0 : Euc 2) R) :=
    (hg_cont.mono Metric.ball_subset_closedBall).congr hEqOn
  refine ⟨max C 0, le_max_right _ _, hgrad_cont, ?_, ?_⟩
  · intro y hy
    rw [hEqOn hy]
    exact le_trans (hC y (Metric.ball_subset_closedBall hy)) (le_max_left _ _)
  · refine (integrableOn_const (C := (max C 0) ^ 2) (hs := measure_ball_lt_top.ne)).mono'
      (((continuous_norm.comp_continuousOn hgrad_cont).pow 2).aestronglyMeasurable
        measurableSet_ball) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : ‖gradVec f y‖ ≤ max C 0 := by
      rw [hEqOn hy]
      exact le_trans (hC y (Metric.ball_subset_closedBall hy)) (le_max_left _ _)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma exists_deriv_zeta0_bound :
    ∃ C_ζ : ℝ, 0 ≤ C_ζ ∧ ∀ t : ℝ, |deriv zeta0 t| ≤ C_ζ := by
  obtain ⟨hζ_s, _, hζ_0, hζ_1⟩ := zeta0_props
  have hcont : Continuous (deriv zeta0) := hζ_s.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Set.Icc (1 : ℝ) 2))
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  by_cases h1 : t < 1
  · have hev : zeta0 =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds h1] with s hs
      exact hζ_0 s (le_of_lt hs)
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _
  · by_cases h2 : 2 < t
    · have hev : zeta0 =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds h2] with s hs
        exact hζ_1 s (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact le_max_right _ _
    · push_neg at h1 h2
      have hbd := hC t ⟨h1, h2⟩
      rw [Real.norm_eq_abs] at hbd
      exact le_trans hbd (le_max_left _ _)

private lemma isH10Grad_of_smooth_zero_bdry {R : ℝ} (hR : 0 < R)
    {e : Euc 2 → ℝ} (he_c : ContDiffOn ℝ ∞ e (Metric.closedBall (0 : Euc 2) R))
    (he_bdry : ∀ y ∈ Metric.sphere (0 : Euc 2) R, e y = 0) :
    IsH10Grad R (gradVec e) := by
  obtain ⟨M_e, hMe_nn, hgrad_cont, hgrad_bd, hgrad_int⟩ := continuousOn_fderivWithin_grad hR he_c
  have hfd_cont : ContinuousOn (fderivWithin ℝ e (Metric.closedBall (0 : Euc 2) R))
      (Metric.closedBall (0 : Euc 2) R) :=
    he_c.continuousOn_fderivWithin (uniqueDiffOn_closedBall_euc2 hR) (by simp)
  obtain ⟨M_fd0, hMfd0⟩ := (isCompact_closedBall (0 : Euc 2) R).exists_bound_of_continuousOn hfd_cont
  set M_fd := max M_fd0 0
  have hMfd_nn : 0 ≤ M_fd := le_max_right _ _
  have hMfd_bd : ∀ z ∈ Metric.closedBall (0 : Euc 2) R,
      ‖fderivWithin ℝ e (Metric.closedBall (0 : Euc 2) R) z‖ ≤ M_fd :=
    fun z hz => le_trans (hMfd0 z hz) (le_max_left _ _)
  obtain ⟨C_ζ, hCζ_nn, hCζ_bd⟩ := exists_deriv_zeta0_bound
  obtain ⟨hζ_s, hζ_range, hζ_0, hζ_1⟩ := zeta0_props
  let δ_k : ℕ → ℝ := fun k => R ^ 2 / (4 * ((k : ℝ) + 2))
  let χ : ℕ → Euc 2 → ℝ := fun k y => zeta0 ((R ^ 2 - ‖y‖ ^ 2) / δ_k k)
  let v : ℕ → Euc 2 → ℝ := fun k y => χ k y * e y
  have hδ_pos : ∀ k : ℕ, 0 < δ_k k := fun k => by positivity
  have h2δ_lt : ∀ k : ℕ, 2 * δ_k k < R ^ 2 := by
    intro k
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h4 : (8 : ℝ) ≤ 4 * ((k : ℝ) + 2) := by linarith
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
    have h2δ : 2 * δ_k k = R ^ 2 / (2 * ((k : ℝ) + 2)) := by
      change 2 * (R ^ 2 / (4 * ((k : ℝ) + 2))) = R ^ 2 / (2 * ((k : ℝ) + 2))
      have hkpos : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hkpos]
      ring
    rw [h2δ, div_lt_iff₀ (by positivity)]
    nlinarith
  have hχ_smooth : ∀ k : ℕ, ContDiff ℝ ∞ (χ k) := by
    intro k
    have hnsq : ContDiff ℝ ∞ (fun y : Euc 2 => ‖y‖ ^ 2) := by
      simp_rw [norm_sq_euc2]
      exact ((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)
    exact hζ_s.comp ((contDiff_const.sub hnsq).div_const (δ_k k))
  have hv_props : ∀ k : ℕ, ContDiff ℝ ∞ (v k) ∧ HasCompactSupport (v k) ∧
      tsupport (v k) ⊆ Metric.ball (0 : Euc 2) R := by
    intro k
    set r_cut := Real.sqrt (R ^ 2 - δ_k k)
    have hrcut_pos : 0 < R ^ 2 - δ_k k := by linarith [h2δ_lt k, hδ_pos k]
    have hrcut_lt : r_cut < R := by
      rw [Real.sqrt_lt' hR]
      linarith [hδ_pos k]
    have hχ_zero : ∀ y : Euc 2, y ∉ Metric.closedBall (0 : Euc 2) r_cut → χ k y = 0 := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      have hsq : R ^ 2 - δ_k k < ‖y‖ ^ 2 := by
        have h1 : r_cut ^ 2 < ‖y‖ ^ 2 :=
          pow_lt_pow_left₀ hy (Real.sqrt_nonneg _) (by norm_num)
        rwa [Real.sq_sqrt hrcut_pos.le] at h1
      apply hζ_0
      rw [div_le_one (hδ_pos k)]
      linarith
    have hsupp_sub : Function.support (v k) ⊆ Metric.closedBall (0 : Euc 2) r_cut := by
      intro y hy
      by_contra hnot
      exact hy (by simp [v, hχ_zero y hnot])
    have htsupp_sub : tsupport (v k) ⊆ Metric.closedBall (0 : Euc 2) r_cut :=
      closure_minimal hsupp_sub Metric.isClosed_closedBall
    have hcb_sub : Metric.closedBall (0 : Euc 2) r_cut ⊆ Metric.ball (0 : Euc 2) R :=
      Metric.closedBall_subset_ball hrcut_lt
    refine ⟨?_, ?_, htsupp_sub.trans hcb_sub⟩
    · rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y ∈ Metric.ball (0 : Euc 2) R
      · have hmem : Metric.closedBall (0 : Euc 2) R ∈ 𝓝 y :=
          Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy) Metric.ball_subset_closedBall
        exact (hχ_smooth k).contDiffAt.mul (he_c.contDiffAt hmem)
      · have hy_out : y ∈ (Metric.closedBall (0 : Euc 2) r_cut)ᶜ :=
          fun hmem => hy (hcb_sub hmem)
        have hev : v k =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
          filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy_out] with z hz
          simp [v, hχ_zero z hz]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Euc 2) r_cut)
        (isClosed_tsupport _) htsupp_sub
  refine ⟨hgrad_cont.aestronglyMeasurable measurableSet_ball, hgrad_int, v, hv_props, ?_⟩
  set K : ℝ := M_e + 4 * M_fd * C_ζ
  have hK_nn : 0 ≤ K := by positivity
  set V₁ := (volume (Metric.ball (0 : Euc 2) 1)).toReal
  have hV₁_pos : 0 < V₁ := volume_ball_toReal_pos zero_lt_one
  have hbd : ∀ k : ℕ, ∫ y in Metric.ball (0 : Euc 2) R, ‖gradVec (v k) y - gradVec e y‖ ^ 2 ≤
      K ^ 2 * (2 * δ_k k * V₁) := by
    intro k
    set r_k := Real.sqrt (R ^ 2 - 2 * δ_k k)
    have hrk_sq_pos : 0 < R ^ 2 - 2 * δ_k k := by linarith [h2δ_lt k]
    have hrk_pos : 0 < r_k := Real.sqrt_pos.mpr hrk_sq_pos
    have hrk_lt : r_k < R := by
      rw [Real.sqrt_lt' hR]
      linarith [hδ_pos k]
    set S_k := Metric.ball (0 : Euc 2) R \ Metric.ball (0 : Euc 2) r_k
    have hSk_meas : MeasurableSet S_k := measurableSet_ball.diff measurableSet_ball
    have hvk_grad_cont : ContinuousOn (gradVec (v k)) (Metric.ball (0 : Euc 2) R) := by
      obtain ⟨_, _, hc, _, _⟩ := continuousOn_fderivWithin_grad hR (hv_props k).1.contDiffOn
      exact hc
    have hvk_grad_int : IntegrableOn (fun y => ‖gradVec (v k) y‖ ^ 2)
        (Metric.ball (0 : Euc 2) R) volume := by
      obtain ⟨_, _, _, _, hi⟩ := continuousOn_fderivWithin_grad hR (hv_props k).1.contDiffOn
      exact hi
    have hdiff_int : IntegrableOn (fun y => ‖gradVec (v k) y - gradVec e y‖ ^ 2)
        (Metric.ball (0 : Euc 2) R) volume :=
      integrableOn_norm_sub_sq
        (hvk_grad_cont.aestronglyMeasurable measurableSet_ball)
        (hgrad_cont.aestronglyMeasurable measurableSet_ball)
        hvk_grad_int hgrad_int
    have hind_int : IntegrableOn (S_k.indicator (fun _ : Euc 2 => K ^ 2))
        (Metric.ball (0 : Euc 2) R) volume :=
      (integrableOn_const (C := K ^ 2) (hs := measure_ball_lt_top.ne)).indicator hSk_meas
    have hpt : ∀ y ∈ Metric.ball (0 : Euc 2) R,
        ‖gradVec (v k) y - gradVec e y‖ ^ 2 ≤ S_k.indicator (fun _ => K ^ 2) y := by
      intro y hy
      by_cases hy_in : y ∈ Metric.ball (0 : Euc 2) r_k
      · have hnot : y ∉ S_k := fun h => h.2 hy_in
        rw [Set.indicator_of_notMem hnot]
        have hev : v k =ᶠ[𝓝 y] e := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hy_in] with z hz
          rw [Metric.mem_ball, dist_zero_right] at hz
          have hsq : ‖z‖ ^ 2 < R ^ 2 - 2 * δ_k k := by
            have h1 : ‖z‖ ^ 2 < r_k ^ 2 :=
              pow_lt_pow_left₀ hz (norm_nonneg _) (by norm_num)
            rwa [Real.sq_sqrt hrk_sq_pos.le] at h1
          have hχ1 : χ k z = 1 := by
            apply hζ_1
            rw [le_div_iff₀ (hδ_pos k)]
            linarith
          simp [v, hχ1]
        rw [gradVec_eq_of_eventuallyEq hev, sub_self, norm_zero, zero_pow (by norm_num)]
      · have hy_S : y ∈ S_k := ⟨hy, hy_in⟩
        rw [Set.indicator_of_mem hy_S]
        have hy_lt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
        have hy_ge : r_k ≤ ‖y‖ := by
          simpa [Metric.mem_ball, dist_zero_right, not_lt] using hy_in
        have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hrk_pos hy_ge
        have hmem_nhds : Metric.closedBall (0 : Euc 2) R ∈ 𝓝 y :=
          Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy) Metric.ball_subset_closedBall
        have he_diff : DifferentiableAt ℝ e y :=
          (he_c.differentiableOn (by simp) y (Metric.ball_subset_closedBall hy)).differentiableAt
            hmem_nhds
        have hχ_diff : DifferentiableAt ℝ (χ k) y :=
          (hχ_smooth k).differentiable (by simp) y
        have hv_grad : gradVec (v k) y - gradVec e y =
            (χ k y - 1) • gradVec e y + e y • gradVec (χ k) y := by
          have := gradVec_mul hχ_diff he_diff
          simp only [v]
          rw [this, sub_smul, one_smul]
          abel
        have hnsq_diff : DifferentiableAt ℝ (fun z : Euc 2 => ‖z‖ ^ 2) y := by
          have hnsq : ContDiff ℝ ∞ (fun z : Euc 2 => ‖z‖ ^ 2) := by
            simp_rw [norm_sq_euc2]
            exact ((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)
          exact hnsq.differentiable (by simp) y
        have hsub_diff : DifferentiableAt ℝ (fun z : Euc 2 => R ^ 2 - ‖z‖ ^ 2) y :=
          (differentiableAt_const (R ^ 2)).sub hnsq_diff
        have harg_eq : (fun z : Euc 2 => (R ^ 2 - ‖z‖ ^ 2) / δ_k k) =
            fun z => (δ_k k)⁻¹ * (R ^ 2 - ‖z‖ ^ 2) := by
          funext z; ring
        have harg_diff : DifferentiableAt ℝ (fun z : Euc 2 => (R ^ 2 - ‖z‖ ^ 2) / δ_k k) y := by
          rw [harg_eq]
          exact hsub_diff.const_mul (δ_k k)⁻¹
        have hχ_grad : gradVec (χ k) y =
            deriv zeta0 ((R ^ 2 - ‖y‖ ^ 2) / δ_k k) •
              ((δ_k k)⁻¹ • (-(2 : ℝ) • y)) := by
          have h1 := gradVec_comp_real (hζ_s.differentiable (by simp) _) harg_diff
          have h2 : gradVec (fun z : Euc 2 => (R ^ 2 - ‖z‖ ^ 2) / δ_k k) y =
              (δ_k k)⁻¹ • (-(2 : ℝ) • y) := by
            rw [harg_eq, gradVec_const_mul _ hsub_diff,
              gradVec_const_sub _ hnsq_diff, gradVec_norm_sq, neg_smul]
          simpa [χ, h2] using h1
        have hχ_grad_bd : ‖gradVec (χ k) y‖ ≤ C_ζ * (2 * R / δ_k k) := by
          rw [hχ_grad, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hδ_pos k)), abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h1 := hCζ_bd ((R ^ 2 - ‖y‖ ^ 2) / δ_k k)
          have h2 : 0 ≤ (δ_k k)⁻¹ * (2 * ‖y‖) := by positivity
          calc |deriv zeta0 ((R ^ 2 - ‖y‖ ^ 2) / δ_k k)| * ((δ_k k)⁻¹ * (2 * ‖y‖))
              ≤ C_ζ * ((δ_k k)⁻¹ * (2 * ‖y‖)) := mul_le_mul_of_nonneg_right h1 h2
            _ ≤ C_ζ * ((δ_k k)⁻¹ * (2 * R)) := by gcongr
            _ = C_ζ * (2 * R / δ_k k) := by ring
        have he_bd : |e y| ≤ M_fd * (2 * δ_k k / R) := by
          let y_b : Euc 2 := (R / ‖y‖) • y
          have hyb_sph : y_b ∈ Metric.sphere (0 : Euc 2) R := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos hR hy_pos), div_mul_cancel₀ _ hy_pos.ne']
          have hyb_cb : y_b ∈ Metric.closedBall (0 : Euc 2) R :=
            Metric.sphere_subset_closedBall hyb_sph
          have hmvt : ‖e y - e y_b‖ ≤ M_fd * ‖y - y_b‖ :=
            (convex_closedBall (0 : Euc 2) R).norm_image_sub_le_of_norm_fderivWithin_le
              (he_c.differentiableOn (by simp)) hMfd_bd hyb_cb (Metric.ball_subset_closedBall hy)
          rw [he_bdry y_b hyb_sph, sub_zero, Real.norm_eq_abs] at hmvt
          have hdist : ‖y - y_b‖ = R - ‖y‖ := by
            have hEq : y - y_b = (1 - R / ‖y‖) • y := by
              simp only [y_b, sub_smul, one_smul]
            rw [hEq, norm_smul, Real.norm_eq_abs]
            have hneg : 1 - R / ‖y‖ ≤ 0 := by
              rw [sub_nonpos, one_le_div hy_pos]
              exact hy_lt.le
            rw [abs_of_nonpos hneg]
            field_simp [hy_pos.ne']
            ring
          have hRsub : R - ‖y‖ ≤ 2 * δ_k k / R := by
            have hsq_ge : R ^ 2 - 2 * δ_k k ≤ ‖y‖ ^ 2 := by
              have h1 : r_k ^ 2 ≤ ‖y‖ ^ 2 :=
                pow_le_pow_left₀ hrk_pos.le hy_ge 2
              rwa [Real.sq_sqrt hrk_sq_pos.le] at h1
            have hsum_ge : R ≤ R + ‖y‖ := by linarith
            rw [le_div_iff₀ hR]
            nlinarith
          calc |e y| ≤ M_fd * (R - ‖y‖) := by rwa [hdist] at hmvt
            _ ≤ M_fd * (2 * δ_k k / R) := mul_le_mul_of_nonneg_left hRsub hMfd_nn
        have hnorm_le : ‖gradVec (v k) y - gradVec e y‖ ≤ K := by
          rw [hv_grad]
          have hχ_sub : |χ k y - 1| ≤ 1 := by
            obtain ⟨h0, h1⟩ := hζ_range ((R ^ 2 - ‖y‖ ^ 2) / δ_k k)
            rw [abs_le]; constructor <;> linarith
          calc ‖(χ k y - 1) • gradVec e y + e y • gradVec (χ k) y‖
              ≤ ‖(χ k y - 1) • gradVec e y‖ + ‖e y • gradVec (χ k) y‖ := norm_add_le _ _
            _ = |χ k y - 1| * ‖gradVec e y‖ + |e y| * ‖gradVec (χ k) y‖ := by
                simp only [norm_smul, Real.norm_eq_abs]
            _ ≤ 1 * M_e + (M_fd * (2 * δ_k k / R)) * (C_ζ * (2 * R / δ_k k)) := by
                gcongr
                exact hgrad_bd y hy
            _ = K := by
                have hRne : R ≠ 0 := hR.ne'
                have hδne : δ_k k ≠ 0 := (hδ_pos k).ne'
                simp only [K]
                field_simp
                ring
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hvol_Sk : (volume S_k).toReal = 2 * δ_k k * V₁ := by
      have hsub : Metric.ball (0 : Euc 2) r_k ⊆ Metric.ball (0 : Euc 2) R :=
        Metric.ball_subset_ball hrk_lt.le
      rw [measure_diff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
        ENNReal.toReal_sub_of_le (measure_mono hsub) measure_ball_lt_top.ne,
        volume_ball_toReal hR, volume_ball_toReal hrk_pos, Real.sq_sqrt hrk_sq_pos.le]
      simp only [V₁]; ring
    have hind_val : ∫ y in Metric.ball (0 : Euc 2) R, S_k.indicator (fun _ : Euc 2 => K ^ 2) y =
        K ^ 2 * (2 * δ_k k * V₁) := by
      rw [integral_indicator hSk_meas, Measure.restrict_restrict hSk_meas,
        inter_eq_self_of_subset_left diff_subset, setIntegral_const, smul_eq_mul, Measure.real_def,
        hvol_Sk, mul_comm]
    rw [← hind_val]
    exact setIntegral_mono_on hdiff_int hind_int measurableSet_ball hpt
  refine squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) hbd ?_
  have hδ_zero : Tendsto δ_k atTop (𝓝 0) := by
    have hden : Tendsto (fun k : ℕ => 4 * ((k : ℝ) + 2)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop hden
  simpa using (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hδ_zero).mul tendsto_const_nhds))

private lemma isH10Grad_aestronglyMeasurable
    {R : ℝ} (_hR : 0 < R) {G : Euc 2 → Euc 2} (hG : IsH10Grad R G) :
    AEStronglyMeasurable G (volume.restrict (Metric.ball (0 : Euc 2) R)) :=
  hG.1

private lemma isH10Grad_zero {R : ℝ} : IsH10Grad R (fun _ => (0 : Euc 2)) := by
  refine ⟨aestronglyMeasurable_const, by simp [integrableOn_zero], fun _ _ => 0, fun _ => ?_, ?_⟩
  · refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
    simp [tsupport_zero]
  · have h0 : ∀ k : ℕ, (∫ y in Metric.ball (0 : Euc 2) R,
        ‖gradVec (fun _ : Euc 2 => (0 : ℝ)) y - (0 : Euc 2)‖ ^ 2) = 0 := by
      intro k
      have hg : ∀ y, gradVec (fun _ : Euc 2 => (0 : ℝ)) y = 0 := by
        intro y; ext i
        change fderiv ℝ (fun _ : Euc 2 => (0 : ℝ)) y (EuclideanSpace.single i (1 : ℝ)) = 0
        rw [fderiv_const_apply]; rfl
      refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
      rw [hg y, sub_self, norm_zero, zero_pow (by norm_num)]
    have hfun : (fun k : ℕ => ∫ y in Metric.ball (0 : Euc 2) R,
        ‖gradVec (fun _ : Euc 2 => (0 : ℝ)) y - (0 : Euc 2)‖ ^ 2) = fun _ => 0 :=
      funext h0
    rw [hfun]
    exact tendsto_const_nhds

private lemma isH10Grad_add {R : ℝ} (hR : 0 < R) {G₁ G₂ : Euc 2 → Euc 2}
    (h1 : IsH10Grad R G₁) (h2 : IsH10Grad R G₂) :
    IsH10Grad R (fun y => G₁ y + G₂ y) := by
  obtain ⟨hm1, hi1, v₁, hv₁, ht1⟩ := h1
  obtain ⟨hm2, hi2, v₂, hv₂, ht2⟩ := h2
  refine ⟨hm1.add hm2, integrableOn_norm_add_sq hm1 hm2 hi1 hi2, fun k y => v₁ k y + v₂ k y, fun k => ?_, ?_⟩
  · refine ⟨(hv₁ k).1.add (hv₂ k).1, (hv₁ k).2.1.add (hv₂ k).2.1, ?_⟩
    exact (tsupport_add _ _).trans (union_subset (hv₁ k).2.2 (hv₂ k).2.2)
  · refine squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_)
      (by simpa using (ht1.const_mul 2).add (ht2.const_mul 2))
    have hgrad1_m : AEStronglyMeasurable (gradVec (v₁ k)) (volume.restrict (Metric.ball 0 R)) := by
      obtain ⟨_, _, hc, _, _⟩ := continuousOn_fderivWithin_grad hR (hv₁ k).1.contDiffOn
      exact hc.aestronglyMeasurable measurableSet_ball
    have hgrad2_m : AEStronglyMeasurable (gradVec (v₂ k)) (volume.restrict (Metric.ball 0 R)) := by
      obtain ⟨_, _, hc, _, _⟩ := continuousOn_fderivWithin_grad hR (hv₂ k).1.contDiffOn
      exact hc.aestronglyMeasurable measurableSet_ball
    have hgrad1_i : IntegrableOn (fun y => ‖gradVec (v₁ k) y‖ ^ 2) (Metric.ball 0 R) volume := by
      obtain ⟨_, _, _, _, hi⟩ := continuousOn_fderivWithin_grad hR (hv₁ k).1.contDiffOn
      exact hi
    have hgrad2_i : IntegrableOn (fun y => ‖gradVec (v₂ k) y‖ ^ 2) (Metric.ball 0 R) volume := by
      obtain ⟨_, _, _, _, hi⟩ := continuousOn_fderivWithin_grad hR (hv₂ k).1.contDiffOn
      exact hi
    have hd1 := integrableOn_norm_sub_sq hgrad1_m hm1 hgrad1_i hi1
    have hd2 := integrableOn_norm_sub_sq hgrad2_m hm2 hgrad2_i hi2
    have hEq : (fun y => gradVec (fun z => v₁ k z + v₂ k z) y - (G₁ y + G₂ y)) =
        fun y => (gradVec (v₁ k) y - G₁ y) + (gradVec (v₂ k) y - G₂ y) := by
      funext y
      rw [gradVec_add ((hv₁ k).1.differentiable (by simp) y) ((hv₂ k).1.differentiable (by simp) y)]
      abel
    have hdl : IntegrableOn (fun y => ‖gradVec (fun z => v₁ k z + v₂ k z) y - (G₁ y + G₂ y)‖ ^ 2)
        (Metric.ball 0 R) volume := by
      have h1 := integrableOn_norm_add_sq (hgrad1_m.sub hm1) (hgrad2_m.sub hm2) hd1 hd2
      refine h1.congr_fun (fun y _ => ?_) measurableSet_ball
      dsimp only [Pi.sub_apply]
      rw [← congrFun hEq y]
    have hrhs : ∫ y in Metric.ball (0 : Euc 2) R,
        (2 * ‖gradVec (v₁ k) y - G₁ y‖ ^ 2 + 2 * ‖gradVec (v₂ k) y - G₂ y‖ ^ 2) =
        2 * (∫ y in Metric.ball (0 : Euc 2) R, ‖gradVec (v₁ k) y - G₁ y‖ ^ 2) +
        2 * (∫ y in Metric.ball (0 : Euc 2) R, ‖gradVec (v₂ k) y - G₂ y‖ ^ 2) := by
      rw [integral_add (hd1.const_mul 2) (hd2.const_mul 2), integral_const_mul, integral_const_mul]
    rw [← hrhs]
    refine integral_mono hdl ((hd1.const_mul 2).add (hd2.const_mul 2)) fun y => ?_
    rw [show gradVec (fun z => v₁ k z + v₂ k z) y - (G₁ y + G₂ y) =
        (gradVec (v₁ k) y - G₁ y) + (gradVec (v₂ k) y - G₂ y) from congrFun hEq y]
    have htri := norm_add_le (gradVec (v₁ k) y - G₁ y) (gradVec (v₂ k) y - G₂ y)
    nlinarith [sq_nonneg (‖gradVec (v₁ k) y - G₁ y‖ - ‖gradVec (v₂ k) y - G₂ y‖),
      norm_nonneg ((gradVec (v₁ k) y - G₁ y) + (gradVec (v₂ k) y - G₂ y))]

private lemma isH10Grad_neg {R : ℝ} {G : Euc 2 → Euc 2} (hG : IsH10Grad R G) :
    IsH10Grad R (fun y => -G y) := by
  obtain ⟨hm, hi, v, hv, ht⟩ := hG
  refine ⟨hm.neg, by simpa [norm_neg] using hi, fun k y => -(v k y), fun k => ?_, ?_⟩
  · refine ⟨(hv k).1.neg, (hv k).2.1.neg, ?_⟩
    exact (tsupport_neg (v k)).le.trans (hv k).2.2
  · have hfn : (fun k => ∫ y in Metric.ball (0 : Euc 2) R,
        ‖gradVec (fun z => -(v k z)) y - -(G y)‖ ^ 2) =
        fun k => ∫ y in Metric.ball (0 : Euc 2) R, ‖gradVec (v k) y - G y‖ ^ 2 := by
      funext k
      refine setIntegral_congr_fun measurableSet_ball fun y _ => ?_
      rw [gradVec_neg, neg_sub_neg, norm_sub_rev]
    rw [hfn]
    exact ht

private lemma isH10Grad_sub {R : ℝ} (hR : 0 < R) {G₁ G₂ : Euc 2 → Euc 2}
    (h1 : IsH10Grad R G₁) (h2 : IsH10Grad R G₂) :
    IsH10Grad R (fun y => G₁ y - G₂ y) := by
  simpa [sub_eq_add_neg] using isH10Grad_add hR h1 (isH10Grad_neg h2)

private lemma isH10Grad_finset_sum {ι : Type*} [DecidableEq ι] {R : ℝ} (hR : 0 < R)
    (t : Finset ι) (G : ι → Euc 2 → Euc 2) (hG : ∀ i ∈ t, IsH10Grad R (G i)) :
    IsH10Grad R (fun y => ∑ i ∈ t, G i y) := by
  induction t using Finset.induction_on with
  | empty => simpa using isH10Grad_zero (R := R)
  | insert a t ha ih =>
    have hEq : (fun y => ∑ i ∈ insert a t, G i y) = fun y => G a y + ∑ i ∈ t, G i y := by
      funext y; exact Finset.sum_insert ha
    rw [hEq]
    exact isH10Grad_add hR (hG a (Finset.mem_insert_self a t))
      (ih fun i hi => hG i (Finset.mem_insert_of_mem hi))

private lemma energy_bound_of_weak_div_forcing
    {R : ℝ} (hR : 0 < R) {A : Euc 2 → Mat 2}
    (hA_s : IsSmoothMat A) (hA_op : ∀ y, matOpNorm (A y - 1) ≤ 1)
    (hA_ell : IsSymmElliptic A (3 / 4) (5 / 4))
    {F G : Euc 2 → Euc 2}
    (hF_int : IntegrableOn (fun y => ‖F y‖ ^ 2) (Metric.ball (0 : Euc 2) R) volume)
    (hG_h10 : IsH10Grad R G)
    (hweak : ∀ φ : Euc 2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : Euc 2) R →
      (∫ y in Metric.ball (0 : Euc 2) R,
        inner ℝ ((Matrix.toEuclideanLin (A y)) (G y)) (gradVec φ y)) =
        -(∫ y in Metric.ball (0 : Euc 2) R, inner ℝ (F y) (gradVec φ y))) :
    (∫ y in Metric.ball (0 : Euc 2) R, ‖G y‖ ^ 2) ≤
      (16 / 9 : ℝ) * (∫ y in Metric.ball (0 : Euc 2) R, ‖F y‖ ^ 2) := by
  obtain ⟨hG_m, hG_int, v, hv, hv_tendsto⟩ := hG_h10
  set B := Metric.ball (0 : Euc 2) R
  have hAG_m : AEStronglyMeasurable (fun y => Matrix.toEuclideanLin (A y) (G y))
      (volume.restrict B) := aestronglyMeasurable_toEuclideanLin hA_s hG_m
  have hAG_pt : ∀ y, ‖Matrix.toEuclideanLin (A y) (G y)‖ ≤ 2 * ‖G y‖ := fun y => by
    have := norm_toEuclideanLin_le (hA_op y) (G y)
    linarith
  have hAG_sq_int : IntegrableOn (fun y => ‖Matrix.toEuclideanLin (A y) (G y)‖ ^ 2) B volume := by
    refine (hG_int.const_mul 4).mono' ((continuous_norm.comp_aestronglyMeasurable hAG_m).pow 2) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := hAG_pt y
    nlinarith [norm_nonneg (Matrix.toEuclideanLin (A y) (G y)), norm_nonneg (G y)]
  have hAGG_int : IntegrableOn (fun y => inner ℝ (Matrix.toEuclideanLin (A y) (G y)) (G y))
      B volume := integrableOn_inner_of_sq hAG_m hG_m hAG_sq_int hG_int
  set I_G := ∫ y in B, ‖G y‖ ^ 2
  set I_F := ∫ y in B, ‖F y‖ ^ 2
  set E_G := ∫ y in B, inner ℝ (Matrix.toEuclideanLin (A y) (G y)) (G y)
  have hIG_nn : 0 ≤ I_G := integral_nonneg fun _ => sq_nonneg _
  have hIF_nn : 0 ≤ I_F := integral_nonneg fun _ => sq_nonneg _
  have hAG_int_le : ∫ y in B, ‖Matrix.toEuclideanLin (A y) (G y)‖ ^ 2 ≤ 4 * I_G := by
    rw [← integral_const_mul]
    refine integral_mono hAG_sq_int (hG_int.const_mul 4) fun y => ?_
    have h1 := hAG_pt y
    nlinarith [norm_nonneg (Matrix.toEuclideanLin (A y) (G y)), norm_nonneg (G y)]
  have hcoerc : (3 / 4 : ℝ) * I_G ≤ E_G := by
    rw [← integral_const_mul]
    refine integral_mono (hG_int.const_mul (3 / 4)) hAGG_int fun y => ?_
    rw [inner_toEuclideanLin_self]
    exact (hA_ell.2 y (G y)).1
  have hE_le_k : ∀ k : ℕ, E_G ≤
      Real.sqrt I_F * Real.sqrt I_G +
      (Real.sqrt I_F + 2 * Real.sqrt I_G) *
        Real.sqrt (∫ y in B, ‖gradVec (v k) y - G y‖ ^ 2) := by
    intro k
    obtain ⟨_, _, hvk_cont, _, hvk_int⟩ := continuousOn_fderivWithin_grad hR (hv k).1.contDiffOn
    have hvk_m : AEStronglyMeasurable (gradVec (v k)) (volume.restrict B) :=
      hvk_cont.aestronglyMeasurable measurableSet_ball
    have hAGvk_int := integrableOn_inner_of_sq hAG_m hvk_m hAG_sq_int hvk_int
    have hdiff_int := integrableOn_norm_sub_sq hvk_m hG_m hvk_int hG_int
    have hdiff_int' : IntegrableOn (fun y => ‖G y - gradVec (v k) y‖ ^ 2) B volume := by
      simpa only [norm_sub_rev] using hdiff_int
    have hAGdiff_int := integrableOn_inner_of_sq hAG_m (hG_m.sub hvk_m) hAG_sq_int hdiff_int'
    have hsplit : E_G = (∫ y in B, inner ℝ (Matrix.toEuclideanLin (A y) (G y)) (gradVec (v k) y)) +
        (∫ y in B, inner ℝ (Matrix.toEuclideanLin (A y) (G y)) (G y - gradVec (v k) y)) := by
      have hAGdiff_int' : IntegrableOn (fun y => inner ℝ (Matrix.toEuclideanLin (A y) (G y))
          (G y - gradVec (v k) y)) B volume := hAGdiff_int
      dsimp only [E_G]
      rw [← integral_add hAGvk_int hAGdiff_int']
      congr 1; funext y
      rw [← inner_add_right, add_sub_cancel]
    rw [hsplit, hweak (v k) (hv k).1 (hv k).2.1 (hv k).2.2]
    have hterm1 : -(∫ y in B, inner ℝ (F y) (gradVec (v k) y)) ≤
        Real.sqrt I_F * Real.sqrt (∫ y in B, ‖gradVec (v k) y‖ ^ 2) :=
      le_trans (neg_le_abs _) (abs_integral_inner_le_sqrt_mul_sqrt hF_int hvk_int)
    have hmink : Real.sqrt (∫ y in B, ‖gradVec (v k) y‖ ^ 2) ≤
        Real.sqrt I_G + Real.sqrt (∫ y in B, ‖gradVec (v k) y - G y‖ ^ 2) := by
      have hle := sqrt_integral_add_le hG_m (hvk_m.sub hG_m) hG_int hdiff_int
      dsimp only [Pi.sub_apply] at hle
      have hEq : (∫ y in B, ‖G y + (gradVec (v k) y - G y)‖ ^ 2) =
          ∫ y in B, ‖gradVec (v k) y‖ ^ 2 := by
        congr 1; funext y; rw [add_sub_cancel]
      rwa [hEq] at hle
    have hterm2 : ∫ y in B, inner ℝ (Matrix.toEuclideanLin (A y) (G y)) (G y - gradVec (v k) y) ≤
        (2 * Real.sqrt I_G) * Real.sqrt (∫ y in B, ‖gradVec (v k) y - G y‖ ^ 2) := by
      have hcs := le_trans (le_abs_self _) (abs_integral_inner_le_sqrt_mul_sqrt hAG_sq_int hdiff_int')
      have hrev : ∫ y in B, ‖G y - gradVec (v k) y‖ ^ 2 =
          ∫ y in B, ‖gradVec (v k) y - G y‖ ^ 2 := by
        congr 1; funext y; rw [norm_sub_rev]
      rw [hrev] at hcs
      have hsqrt_le : Real.sqrt (∫ y in B, ‖Matrix.toEuclideanLin (A y) (G y)‖ ^ 2) ≤
          2 * Real.sqrt I_G := by
        calc Real.sqrt (∫ y in B, ‖Matrix.toEuclideanLin (A y) (G y)‖ ^ 2)
            ≤ Real.sqrt (4 * I_G) := Real.sqrt_le_sqrt hAG_int_le
          _ = Real.sqrt (2 ^ 2 * I_G) := by norm_num
          _ = 2 * Real.sqrt I_G := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      exact le_trans hcs (mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _))
    have h1' : -(∫ y in B, inner ℝ (F y) (gradVec (v k) y)) ≤
        Real.sqrt I_F * (Real.sqrt I_G + Real.sqrt (∫ y in B, ‖gradVec (v k) y - G y‖ ^ 2)) :=
      le_trans hterm1 (mul_le_mul_of_nonneg_left hmink (Real.sqrt_nonneg _))
    linarith
  have htend_rhs : Tendsto (fun k : ℕ =>
      Real.sqrt I_F * Real.sqrt I_G +
      (Real.sqrt I_F + 2 * Real.sqrt I_G) *
        Real.sqrt (∫ y in B, ‖gradVec (v k) y - G y‖ ^ 2))
      atTop (𝓝 (Real.sqrt I_F * Real.sqrt I_G)) := by
    have hs : Tendsto (fun k : ℕ => Real.sqrt (∫ y in B, ‖gradVec (v k) y - G y‖ ^ 2))
        atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hv_tendsto
      rw [Real.sqrt_zero] at h
      exact h
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hs)
  have hE_le : E_G ≤ Real.sqrt I_F * Real.sqrt I_G := ge_of_tendsto' htend_rhs hE_le_k
  have hmain : (3 / 4 : ℝ) * I_G ≤ Real.sqrt I_F * Real.sqrt I_G := le_trans hcoerc hE_le
  by_cases hIG0 : Real.sqrt I_G = 0
  · have : I_G = 0 := by rw [← Real.sq_sqrt hIG_nn, hIG0]; norm_num
    rw [this]; positivity
  · have hsG_pos : 0 < Real.sqrt I_G := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hIG0)
    have hlin : (3 / 4 : ℝ) * Real.sqrt I_G ≤ Real.sqrt I_F := by
      have : (3 / 4 : ℝ) * (Real.sqrt I_G * Real.sqrt I_G) ≤ Real.sqrt I_F * Real.sqrt I_G := by
        rwa [Real.mul_self_sqrt hIG_nn]
      nlinarith
    have hsq : ((3 / 4 : ℝ) * Real.sqrt I_G) ^ 2 ≤ (Real.sqrt I_F) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlin 2
    rw [mul_pow, Real.sq_sqrt hIG_nn, Real.sq_sqrt hIF_nn] at hsq
    linarith

private lemma ballL2GradAvg_le_ratio_mul {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {u : Euc 2 → ℝ}
    (hu_int : IntegrableOn (fun y => ‖gradVec u y‖ ^ 2) (Metric.ball (0 : Euc 2) R) volume) :
    ballL2GradAvg r u ≤ (R / r) * ballL2GradAvg R u := by
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have hV₁ : 0 < (volume (Metric.ball (0 : Euc 2) 1)).toReal := volume_ball_toReal_pos zero_lt_one
  have hint_mono : ∫ y in Metric.ball (0 : Euc 2) r, ‖gradVec u y‖ ^ 2 ≤
      ∫ y in Metric.ball (0 : Euc 2) R, ‖gradVec u y‖ ^ 2 :=
    setIntegral_mono_set hu_int (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (Metric.ball_subset_ball hrR))
  have hle : (volume (Metric.ball (0 : Euc 2) r)).toReal⁻¹ *
      (∫ y in Metric.ball (0 : Euc 2) r, ‖gradVec u y‖ ^ 2) ≤
      (R / r) ^ 2 * ((volume (Metric.ball (0 : Euc 2) R)).toReal⁻¹ *
        (∫ y in Metric.ball (0 : Euc 2) R, ‖gradVec u y‖ ^ 2)) := by
    have hvol_eq : (volume (Metric.ball (0 : Euc 2) r)).toReal⁻¹ =
        (R / r) ^ 2 * (volume (Metric.ball (0 : Euc 2) R)).toReal⁻¹ := by
      rw [volume_ball_toReal hr, volume_ball_toReal hR]
      have hrne : r ≠ 0 := hr.ne'
      have hRne : R ≠ 0 := hR.ne'
      have hVne : (volume (Metric.ball (0 : Euc 2) 1)).toReal ≠ 0 := hV₁.ne'
      field_simp
    calc (volume (Metric.ball (0 : Euc 2) r)).toReal⁻¹ *
          (∫ y in Metric.ball (0 : Euc 2) r, ‖gradVec u y‖ ^ 2)
        ≤ (volume (Metric.ball (0 : Euc 2) r)).toReal⁻¹ *
          (∫ y in Metric.ball (0 : Euc 2) R, ‖gradVec u y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr ENNReal.toReal_nonneg)
      _ = (R / r) ^ 2 * ((volume (Metric.ball (0 : Euc 2) R)).toReal⁻¹ *
          (∫ y in Metric.ball (0 : Euc 2) R, ‖gradVec u y‖ ^ 2)) := by
            rw [hvol_eq, mul_assoc]
  unfold ballL2GradAvg
  calc Real.sqrt ((volume (Metric.ball (0 : Euc 2) r)).toReal⁻¹ *
        (∫ y in Metric.ball (0 : Euc 2) r, ‖gradVec u y‖ ^ 2))
      ≤ Real.sqrt ((R / r) ^ 2 * ((volume (Metric.ball (0 : Euc 2) R)).toReal⁻¹ *
          (∫ y in Metric.ball (0 : Euc 2) R, ‖gradVec u y‖ ^ 2))) := Real.sqrt_le_sqrt hle
    _ = (R / r) * Real.sqrt ((volume (Metric.ball (0 : Euc 2) R)).toReal⁻¹ *
          (∫ y in Metric.ball (0 : Euc 2) R, ‖gradVec u y‖ ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hR.le hr.le)]

private lemma ballL2GradAvg_outer_bound {R γ : ℝ} (hR : 0 < R) (hγ : 0 < γ)
    {A : Euc 2 → Mat 2} (hA_s : IsSmoothMat A) (hA_ell34 : IsSymmElliptic A (3 / 4) (5 / 4))
    (hA_ell12 : IsSymmElliptic A (1 / 2) 2)
    {u : Euc 2 → ℝ} (hu_c : ContDiffOn ℝ ∞ u (Metric.closedBall (0 : Euc 2) R))
    (hu_sol : IsClassicalEllipticSol A (Metric.ball (0 : Euc 2) R) u)
    (hu_bdry : ∀ y ∈ Metric.sphere (0 : Euc 2) R, u y = γ * y 0) :
    ballL2GradAvg R u ≤ 2 * γ := by
  let v : Euc 2 → ℝ := fun y => γ * y 0
  have hv_c : ContDiffOn ℝ ∞ v (Metric.closedBall (0 : Euc 2) R) :=
    (contDiff_const.mul (contDiff_coord (0 : Fin 2))).contDiffOn
  have hemin := dirichlet_ball_energy_min hR hA_s hA_ell12 hu_c hv_c hu_sol hu_bdry
  obtain ⟨_, _, hu_gcont, _, hu_gint⟩ := continuousOn_fderivWithin_grad hR hu_c
  have hqu_int : IntegrableOn (fun y => quadForm (A y) (gradVec u y))
      (Metric.ball (0 : Euc 2) R) volume := by
    have hEq : (fun y => quadForm (A y) (gradVec u y)) =
        fun y => inner ℝ (Matrix.toEuclideanLin (A y) (gradVec u y)) (gradVec u y) := by
      funext y; exact (inner_toEuclideanLin_self _ _).symm
    rw [hEq]
    have hm : AEStronglyMeasurable (gradVec u) (volume.restrict (Metric.ball (0 : Euc 2) R)) :=
      hu_gcont.aestronglyMeasurable measurableSet_ball
    refine (hu_gint.const_mul (5 / 4 : ℝ)).mono'
      (aestronglyMeasurable_inner (aestronglyMeasurable_toEuclideanLin hA_s hm) hm) ?_
    filter_upwards with y
    rw [inner_toEuclideanLin_self, Real.norm_eq_abs, abs_of_nonneg]
    · exact (hA_ell34.2 y (gradVec u y)).2
    · exact le_trans (by positivity) (hA_ell34.2 y (gradVec u y)).1
  have hgv_norm : ∀ y : Euc 2, ‖gradVec v y‖ ^ 2 = γ ^ 2 := by
    intro y
    rw [gradVec_linear_x0, norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
    have hns : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    rw [hns, mul_one]
  have hqv_int : IntegrableOn (fun y => quadForm (A y) (gradVec v y))
      (Metric.ball (0 : Euc 2) R) volume := by
    have hgv_cont : Continuous (gradVec v) := by
      have hEq : gradVec v = fun _ => γ • EuclideanSpace.single 0 (1 : ℝ) := by
        funext y; exact gradVec_linear_x0 γ y
      rw [hEq]; exact continuous_const
    have hEq : (fun y => quadForm (A y) (gradVec v y)) =
        fun y => inner ℝ (Matrix.toEuclideanLin (A y) (gradVec v y)) (gradVec v y) := by
      funext y; exact (inner_toEuclideanLin_self _ _).symm
    rw [hEq]
    refine (integrableOn_const (C := (5 / 4 : ℝ) * γ ^ 2) (hs := measure_ball_lt_top.ne)).mono'
      (aestronglyMeasurable_inner
        (aestronglyMeasurable_toEuclideanLin hA_s hgv_cont.aestronglyMeasurable)
        hgv_cont.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [inner_toEuclideanLin_self, Real.norm_eq_abs, abs_of_nonneg]
    · simpa [hgv_norm y] using (hA_ell34.2 y (gradVec v y)).2
    · exact le_trans (by positivity) (hA_ell34.2 y (gradVec v y)).1
  have hlow : (3 / 4 : ℝ) * (∫ y in Metric.ball (0 : Euc 2) R, ‖gradVec u y‖ ^ 2) ≤
      ∫ y in Metric.ball (0 : Euc 2) R, quadForm (A y) (gradVec u y) := by
    rw [← integral_const_mul]
    exact integral_mono (hu_gint.const_mul (3 / 4)) hqu_int fun y => (hA_ell34.2 y (gradVec u y)).1
  have hhigh : ∫ y in Metric.ball (0 : Euc 2) R, quadForm (A y) (gradVec v y) ≤
      (volume (Metric.ball (0 : Euc 2) R)).toReal * ((5 / 4 : ℝ) * γ ^ 2) := by
    have hconst : ∫ y in Metric.ball (0 : Euc 2) R, ((5 / 4 : ℝ) * γ ^ 2) =
        (volume (Metric.ball (0 : Euc 2) R)).toReal * ((5 / 4 : ℝ) * γ ^ 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    rw [← hconst]
    refine integral_mono hqv_int
      (integrableOn_const (hs := measure_ball_lt_top.ne)) fun y => ?_
    simpa [hgv_norm y] using (hA_ell34.2 y (gradVec v y)).2
  have hvol_pos := volume_ball_toReal_pos hR
  have havg_sq : (volume (Metric.ball (0 : Euc 2) R)).toReal⁻¹ *
      (∫ y in Metric.ball (0 : Euc 2) R, ‖gradVec u y‖ ^ 2) ≤ (2 * γ) ^ 2 := by
    have h1 : ∫ y in Metric.ball (0 : Euc 2) R, ‖gradVec u y‖ ^ 2 ≤
        (volume (Metric.ball (0 : Euc 2) R)).toReal * (4 * γ ^ 2) := by
      have : (3 / 4 : ℝ) * (∫ y in Metric.ball (0 : Euc 2) R, ‖gradVec u y‖ ^ 2) ≤
          (volume (Metric.ball (0 : Euc 2) R)).toReal * ((5 / 4 : ℝ) * γ ^ 2) :=
        le_trans hlow (le_trans hemin hhigh)
      nlinarith [sq_nonneg γ]
    rw [inv_mul_le_iff₀ hvol_pos]
    nlinarith
  unfold ballL2GradAvg
  calc Real.sqrt ((volume (Metric.ball (0 : Euc 2) R)).toReal⁻¹ *
        (∫ y in Metric.ball (0 : Euc 2) R, ‖gradVec u y‖ ^ 2))
      ≤ Real.sqrt ((2 * γ) ^ 2) := Real.sqrt_le_sqrt havg_sq
    _ = 2 * γ := Real.sqrt_sq (by positivity)

/-! ### Main 2D Theorem 1.1 Proof -/

set_option maxHeartbeats 400000 in
/-- **Theorem 1.1 in dimension `d = 2`** (Section 5, Step 1: dyadic-annulus contradiction
transfer with zero volume-ratio loss, violator selection, automatic `R_n / r_n > n`). -/
theorem theorem_1_1_2d
    (hPDE : ClassicalEllipticPDE)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {w : ℝ → ℝ}
    (hw_pos : ∀ R : ℝ, 1 ≤ R → 0 < w R)
    (hw_anti : AntitoneOn w (Set.Ici 1))
    (hw_zero : Tendsto w atTop (𝓝 0))
    (hw_nonDini : (∫⁻ R in Set.Ici (1 : ℝ), ENNReal.ofReal (w R / R)) = ⊤) :
    ∃ A₂ : Euc 2 → Mat 2,
      IsSmoothMat A₂ ∧
      IsSymmElliptic A₂ (1 - δ) (1 + δ) ∧
      IsCmLimitPeriodic A₂ ∧
      (∀ R : ℝ, 1 ≤ R → bohrModulus A₂ R ≤ w R) ∧
      ∃ (r R : ℕ → ℝ) (u : ℕ → Euc 2 → ℝ),
        (∀ n : ℕ, 1 ≤ r n ∧ r n < R n) ∧
        Tendsto R atTop atTop ∧
        Tendsto (fun n => r n / R n) atTop (𝓝 0) ∧
        (∀ n : ℕ, IsClassicalEllipticSol A₂ (Metric.ball (0 : Euc 2) (R n)) (u n)) ∧
        (∀ n : ℕ, 0 < ballL2GradAvg (R n) (u n)) ∧
        Tendsto (fun n => ballL2GradAvg (r n) (u n) / ballL2GradAvg (R n) (u n)) atTop atTop := by
  -- Step 1: Construct `A₂` from `glued_profile_residual` and `exists_dyadicScales`.
  obtain ⟨η_star, C₃, hη_star_pos, _, hC₃_pos, hGlued⟩ := glued_profile_residual hPDE
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / η_star)
  have h2K₀ : (2 : ℝ) ^ (-(K₀ : ℤ)) ≤ η_star := by
    have hnat : (K₀ : ℝ) < (2 : ℝ) ^ K₀ := by
      exact_mod_cast Nat.lt_two_pow_self (n := K₀)
    have hgt : 1 / η_star < (2 : ℝ) ^ K₀ := lt_trans hK₀ hnat
    rw [zpow_neg, zpow_natCast, inv_le_comm₀ (by positivity) hη_star_pos]
    linarith [one_div η_star]
  obtain ⟨S⟩ := exists_dyadicScales hw_pos hw_anti hw_zero hw_nonDini K₀
  let c₀ : ℝ := min (1 / 4 : ℝ) (δ / 4)
  let η : ℕ → ℝ := fun j => c₀ * (2 : ℝ) ^ (-(S.k j : ℤ))
  let Lr : ℕ → ℝ := fun j => (S.L j : ℝ)
  let A₂ : Euc 2 → Mat 2 := limitPeriodicField η S.r_j Lr
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by linarith)
  have hc₀_le : c₀ ≤ 1 / 4 := min_le_left _ _
  have hη1 : η 1 ≤ η_star := by
    have hk1 : K₀ ≤ S.k 1 :=
      le_trans (le_trans (le_max_right 20 K₀) S.hk_init_ge) (S.hk_gt 1 le_rfl).le
    have hpow : (2 : ℝ) ^ (-(S.k 1 : ℤ)) ≤ (2 : ℝ) ^ (-(K₀ : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    calc η 1 = c₀ * (2 : ℝ) ^ (-(S.k 1 : ℤ)) := rfl
      _ ≤ 1 * η_star := mul_le_mul (by linarith) (le_trans hpow h2K₀) (by positivity) (by norm_num)
      _ = η_star := one_mul _
  obtain ⟨_, hA₂_smooth, hA₂_lp, _, hA₂_op, hA₂_ell, hA₂_bohr, _, _⟩ :=
    dyadic_limitPeriodic_props hw_anti S hδ0 hδ1
  have hA₂_ell34 : IsSymmElliptic A₂ (3 / 4) (5 / 4) :=
    isSymmElliptic_mono hA₂_ell (by linarith) (by linarith)
  have hA₂_ell12 : IsSymmElliptic A₂ (1 / 2) 2 :=
    isSymmElliptic_mono hA₂_ell (by linarith) (by linarith)
  have hA₂_op1 : ∀ y : Euc 2, matOpNorm (A₂ y - 1) ≤ 1 :=
    fun y => le_trans (hA₂_op y) (by linarith)
  -- Step 2: Key contradiction claim for every `C_star ≥ 1`.
  have hViolator : ∀ C_star : ℝ, 1 ≤ C_star →
      ∃ (r R : ℝ) (u : Euc 2 → ℝ),
        1 ≤ r ∧ r ≤ R ∧
        IsClassicalEllipticSol A₂ (Metric.ball (0 : Euc 2) R) u ∧
        IntegrableOn (fun y => ‖gradVec u y‖ ^ 2) (Metric.ball (0 : Euc 2) R) volume ∧
        C_star * ballL2GradAvg R u < ballL2GradAvg r u := by
    intro C_star hC_star
    by_contra hNo
    push_neg at hNo
    -- Choose `j₀ ≥ 1` so the tail of `η + eps_j` is tiny.
    let ftail : ℕ → ℝ := fun j => if 1 ≤ j then η j + S.eps_j j else 0
    have hftail_nn : ∀ j : ℕ, 0 ≤ ftail j := by
      intro j
      dsimp only [ftail, DyadicScales.eps_j]
      split_ifs
      · exact add_nonneg (mul_nonneg hc₀_pos.le (zpow_nonneg (by norm_num) _)) (Real.sqrt_nonneg _)
      · exact le_rfl
    have hftail_sum : Summable ftail := by
      have hη_sum : Summable (fun j : ℕ => if 1 ≤ j then η j else 0) := by
        have := S.summable_two_pow_neg_k.mul_left c₀
        refine this.congr fun j => ?_
        split_ifs <;> simp [η]
      refine (hη_sum.add S.summable_eps).congr fun j => ?_
      dsimp only [ftail]
      split_ifs <;> first | ring | simp | omega
    have hsum_tend := hftail_sum.hasSum.tendsto_sum_nat
    set T := ∑' j : ℕ, ftail j
    set ε₀ : ℝ := 1 / (32 * C_star * C₃)
    have hε₀_pos : 0 < ε₀ := by positivity
    have hev_j0 := (Metric.tendsto_atTop.mp hsum_tend) ε₀ hε₀_pos
    obtain ⟨j₀', hj₀'⟩ := hev_j0
    set j₀ := max j₀' 1
    have hj₀ : 1 ≤ j₀ := le_max_right _ _
    have htail_bound : ∀ J : ℕ, j₀ ≤ J →
        ∑ j ∈ Finset.Icc j₀ J, (η j + S.eps_j j) ≤ ε₀ := by
      intro J hJ
      have hdist := hj₀' j₀ (le_max_left _ _)
      rw [Real.dist_eq, abs_lt] at hdist
      have hdisj : Disjoint (Finset.range j₀) (Finset.Icc j₀ J) :=
        Finset.disjoint_left.mpr fun j h1 h2 => by
          simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
      have hunion : Finset.range j₀ ∪ Finset.Icc j₀ J = Finset.range (J + 1) := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
      have htot : (∑ j ∈ Finset.range j₀, ftail j) + (∑ j ∈ Finset.Icc j₀ J, ftail j) ≤ T := by
        rw [← Finset.sum_union hdisj, hunion]
        exact hftail_sum.sum_le_tsum (Finset.range (J + 1)) fun j _ => hftail_nn j
      have hEq : ∑ j ∈ Finset.Icc j₀ J, (η j + S.eps_j j) = ∑ j ∈ Finset.Icc j₀ J, ftail j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have h1j : 1 ≤ j := le_trans hj₀ (Finset.mem_Icc.mp hj).1
        simp [ftail, h1j]
      rw [hEq]
      linarith
    -- Choose `J ≥ j₀` so `exp((1/2) ∑_{j=j₀}^J η j log(R_plus j / R_minus j))` is large.
    set B_big : ℝ := max (32 * C_star * C₃) (16 * C_star)
    have hB_pos : 0 < B_big := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    set P_pre : ℝ := ∑ j ∈ Finset.Icc 1 (j₀ - 1),
      (2 : ℝ) ^ (-(S.k j : ℤ)) * Real.log (S.R_plus j / S.R_minus j)
    obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp S.h_div_series
      (P_pre + 2 * (Real.log B_big + 1) / c₀))
    set J := max j₀ J₁
    have hJ : j₀ ≤ J := le_max_left _ _
    have hdiv_J : B_big < Real.exp ((1 / 2 : ℝ) *
        ∑ j ∈ Finset.Icc j₀ J, η j * Real.log (S.R_plus j / S.R_minus j)) := by
      have hge := hJ₁ J (le_max_right _ _)
      have hEq1 : (∑ j ∈ Finset.Icc 1 J,
          (2 : ℝ) ^ (-(S.k j : ℤ)) *
            Real.log (((S.L j : ℝ) / 8) / Real.sqrt ((S.L (j - 1) : ℝ) * (S.L j : ℝ)))) =
          ∑ j ∈ Finset.Icc 1 J,
            (2 : ℝ) ^ (-(S.k j : ℤ)) * Real.log (S.R_plus j / S.R_minus j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [S.R_minus_eq_sqrt j (Finset.mem_Icc.mp hj).1]
        rfl
      rw [hEq1] at hge
      have hdisj : Disjoint (Finset.Icc 1 (j₀ - 1)) (Finset.Icc j₀ J) :=
        Finset.disjoint_left.mpr fun j h1 h2 => by
          simp only [Finset.mem_Icc] at h1 h2; omega
      have hunion : Finset.Icc 1 (j₀ - 1) ∪ Finset.Icc j₀ J = Finset.Icc 1 J := by
        ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      rw [← hunion, Finset.sum_union hdisj] at hge
      have hsum_ge : 2 * (Real.log B_big + 1) / c₀ ≤
          ∑ j ∈ Finset.Icc j₀ J,
            (2 : ℝ) ^ (-(S.k j : ℤ)) * Real.log (S.R_plus j / S.R_minus j) := by
        linarith
      have hη_sum : ∑ j ∈ Finset.Icc j₀ J, η j * Real.log (S.R_plus j / S.R_minus j) =
          c₀ * ∑ j ∈ Finset.Icc j₀ J,
            (2 : ℝ) ^ (-(S.k j : ℤ)) * Real.log (S.R_plus j / S.R_minus j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [η]; ring
      have hexp_arg : Real.log B_big < (1 / 2 : ℝ) *
          ∑ j ∈ Finset.Icc j₀ J, η j * Real.log (S.R_plus j / S.R_minus j) := by
        rw [hη_sum]
        have hmul := mul_le_mul_of_nonneg_left hsum_ge hc₀_pos.le
        have hsimp : c₀ * (2 * (Real.log B_big + 1) / c₀) = 2 * (Real.log B_big + 1) := by
          field_simp [hc₀_pos.ne']
        linarith
      calc B_big = Real.exp (Real.log B_big) := (Real.exp_log hB_pos).symm
        _ < Real.exp ((1 / 2 : ℝ) *
            ∑ j ∈ Finset.Icc j₀ J, η j * Real.log (S.R_plus j / S.R_minus j)) :=
          Real.exp_lt_exp.mpr hexp_arg
    -- Apply `glued_profile_residual` to `(j₀, J)`.
    obtain ⟨γ_top, w_tilde, N, ρ, F, hγ_pos, hγ_exp, hw_c, hw_bdry, hw_core,
        hρ_bounds, hF_meas, hF_int, hF_supp, hF_weak, hF_sum⟩ :=
      hGlued hw_anti S hδ0 hδ1 hη1 j₀ J hj₀ hJ
    have hγ_inv : B_big < 1 / γ_top := lt_of_lt_of_le hdiv_J hγ_exp
    have hγ_small1 : 4 * C_star * C₃ * γ_top ≤ 1 / 8 := by
      have h1 : 32 * C_star * C₃ < 1 / γ_top := lt_of_le_of_lt (le_max_left _ _) hγ_inv
      rw [lt_div_iff₀ hγ_pos] at h1
      linarith
    have hγ_small2 : 16 * C_star * γ_top < 1 := by
      have h1 : 16 * C_star < 1 / γ_top := lt_of_le_of_lt (le_max_right _ _) hγ_inv
      rwa [lt_div_iff₀ hγ_pos] at h1
    set r₀ : ℝ := S.r_j j₀ * Lr j₀
    set R_out : ℝ := 2 * S.R_plus J
    have hr₀_ge1 : 1 ≤ r₀ := by
      have hbd := (S.eps_and_rL_bounds j₀ hj₀).2
      have hk20 : 20 ≤ S.k j₀ := by
        have h1 : 20 ≤ S.k_init := le_trans (le_max_left 20 K₀) S.hk_init_ge
        have h2 : S.k_init < S.k j₀ := S.hk_gt j₀ hj₀
        omega
      have hexp_arg : (3 : ℝ) ≤ (S.k j₀ : ℝ) / 2 - 1 := by
        have : (20 : ℝ) ≤ (S.k j₀ : ℝ) := by exact_mod_cast hk20
        linarith
      have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ ((S.k j₀ : ℝ) / 2 - 1) := by
        have h1 : (2 : ℝ) ^ (3 : ℝ) ≤ (2 : ℝ) ^ ((S.k j₀ : ℝ) / 2 - 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_arg
        have h2 : (2 : ℝ) ^ (3 : ℝ) = 8 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        linarith
      have hexp8 : (9 : ℝ) ≤ Real.exp ((2 : ℝ) ^ ((S.k j₀ : ℝ) / 2 - 1)) := by
        have h1 := Real.add_one_le_exp ((2 : ℝ) ^ ((S.k j₀ : ℝ) / 2 - 1))
        linarith
      calc (1 : ℝ) ≤ (1 / 4 : ℝ) * 9 := by norm_num
        _ ≤ (1 / 4 : ℝ) * Real.exp ((2 : ℝ) ^ ((S.k j₀ : ℝ) / 2 - 1)) := by linarith
        _ ≤ r₀ := hbd
    have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one hr₀_ge1
    have hr₀_le_Rout : r₀ ≤ R_out := by
      have hmono : ∀ n : ℕ, j₀ ≤ n → S.r_j j₀ * Lr j₀ ≤ S.r_j n * Lr n := by
        intro n hn
        induction n with
        | zero => omega
        | succ k ih =>
          rcases eq_or_lt_of_le hn with hEq | hlt
          · rw [hEq]
          · have hjk : j₀ ≤ k := by omega
            have hk1 : 1 ≤ k := le_trans hj₀ hjk
            obtain ⟨_, h2, h3, h4, h5, h6, h7, h8, h9⟩ := S.nesting k hk1
            have hstep : S.r_j k * Lr k ≤ S.r_j (k + 1) * Lr (k + 1) := by
              simp only [Lr]; linarith
            exact le_trans (ih hjk) hstep
      have hJ1 : 1 ≤ J := le_trans hj₀ hJ
      obtain ⟨_, h2, h3, h4, h5, h6, _, _, _⟩ := S.nesting J hJ1
      have hlast : S.r_j J * Lr J ≤ 2 * S.R_plus J := by simp only [Lr]; linarith
      exact le_trans (hmono J hJ) hlast
    have hRout_pos : 0 < R_out := lt_of_lt_of_le hr₀_pos hr₀_le_Rout
    -- Obtain the exact Dirichlet solution `u_J` on `B_{R_out}`.
    obtain ⟨u_J, hu_c, hu_sol, hu_bdry⟩ :=
      hPDE.dirichlet_ball_exists R_out hRout_pos A₂ hA₂_smooth hA₂_ell12 γ_top
    obtain ⟨_, _, hu_gcont, _, hu_gint⟩ := continuousOn_fderivWithin_grad hRout_pos hu_c
    obtain ⟨_, _, hw_gcont, _, hw_gint⟩ := continuousOn_fderivWithin_grad hRout_pos hw_c
    have hu_weak : IsWeakEllipticSol A₂ (Metric.ball (0 : Euc 2) R_out) u_J := by
      refine classical_to_weak_elliptic_sol hRout_pos hA₂_smooth hu_sol ?_
      have hu2_int : IntegrableOn (fun y => (u_J y) ^ 2) (Metric.ball (0 : Euc 2) R_out) volume :=
        ((hu_c.continuousOn.pow 2).integrableOn_compact
          (isCompact_closedBall (0 : Euc 2) R_out)).mono_set Metric.ball_subset_closedBall
      exact hu2_int.add hu_gint
    -- Define error `e_J = u_J - w_tilde`.
    let e_J : Euc 2 → ℝ := fun y => u_J y - w_tilde y
    have he_c : ContDiffOn ℝ ∞ e_J (Metric.closedBall (0 : Euc 2) R_out) := hu_c.sub hw_c
    have he_bdry : ∀ y ∈ Metric.sphere (0 : Euc 2) R_out, e_J y = 0 := by
      intro y hy; simp [e_J, hu_bdry y hy, hw_bdry y hy]
    have he_h10 : IsH10Grad R_out (gradVec e_J) :=
      isH10Grad_of_smooth_zero_bdry hRout_pos he_c he_bdry
    have he_grad_eq : ∀ y ∈ Metric.ball (0 : Euc 2) R_out,
        gradVec e_J y = gradVec u_J y - gradVec w_tilde y := by
      intro y hy
      have hmem : Metric.closedBall (0 : Euc 2) R_out ∈ 𝓝 y :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy) Metric.ball_subset_closedBall
      exact gradVec_sub
        ((hu_c.differentiableOn (by simp) y (Metric.ball_subset_closedBall hy)).differentiableAt hmem)
        ((hw_c.differentiableOn (by simp) y (Metric.ball_subset_closedBall hy)).differentiableAt hmem)
    have he_weak : ∀ φ : Euc 2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball (0 : Euc 2) R_out →
        (∫ y in Metric.ball (0 : Euc 2) R_out,
          inner ℝ (fluxVec A₂ e_J y) (gradVec φ y)) =
          -(∑ m : Fin N, ∫ y in closedAnnulus (ρ m) (2 * ρ m),
            inner ℝ (F m y) (gradVec φ y)) := by
      intro φ hφ_s hφ_c hφ_t
      obtain ⟨_, _, hφ_gcont, _, hφ_gint⟩ := continuousOn_fderivWithin_grad hRout_pos hφ_s.contDiffOn
      have hφ_gm : AEStronglyMeasurable (gradVec φ)
          (volume.restrict (Metric.ball (0 : Euc 2) R_out)) :=
        hφ_gcont.aestronglyMeasurable measurableSet_ball
      have hfu_m : AEStronglyMeasurable (fluxVec A₂ u_J)
          (volume.restrict (Metric.ball (0 : Euc 2) R_out)) :=
        aestronglyMeasurable_toEuclideanLin hA₂_smooth
          (hu_gcont.aestronglyMeasurable measurableSet_ball)
      have hfw_m : AEStronglyMeasurable (fluxVec A₂ w_tilde)
          (volume.restrict (Metric.ball (0 : Euc 2) R_out)) :=
        aestronglyMeasurable_toEuclideanLin hA₂_smooth
          (hw_gcont.aestronglyMeasurable measurableSet_ball)
      have hfu_sq : IntegrableOn (fun y => ‖fluxVec A₂ u_J y‖ ^ 2)
          (Metric.ball (0 : Euc 2) R_out) volume := by
        refine (hu_gint.const_mul 4).mono' ((continuous_norm.comp_aestronglyMeasurable hfu_m).pow 2) ?_
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp only [fluxVec]
        have h1 := norm_toEuclideanLin_le (hA₂_op1 y) (gradVec u_J y)
        nlinarith [norm_nonneg (Matrix.toEuclideanLin (A₂ y) (gradVec u_J y)),
          norm_nonneg (gradVec u_J y)]
      have hfw_sq : IntegrableOn (fun y => ‖fluxVec A₂ w_tilde y‖ ^ 2)
          (Metric.ball (0 : Euc 2) R_out) volume := by
        refine (hw_gint.const_mul 4).mono' ((continuous_norm.comp_aestronglyMeasurable hfw_m).pow 2) ?_
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp only [fluxVec]
        have h1 := norm_toEuclideanLin_le (hA₂_op1 y) (gradVec w_tilde y)
        nlinarith [norm_nonneg (Matrix.toEuclideanLin (A₂ y) (gradVec w_tilde y)),
          norm_nonneg (gradVec w_tilde y)]
      have hEq : ∫ y in Metric.ball (0 : Euc 2) R_out, inner ℝ (fluxVec A₂ e_J y) (gradVec φ y) =
          ∫ y in Metric.ball (0 : Euc 2) R_out,
            (inner ℝ (fluxVec A₂ u_J y) (gradVec φ y) -
              inner ℝ (fluxVec A₂ w_tilde y) (gradVec φ y)) := by
        refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
        simp only [fluxVec, he_grad_eq y hy, map_sub, inner_sub_left]
      rw [hEq, integral_sub
        (integrableOn_inner_of_sq hfu_m hφ_gm hfu_sq hφ_gint)
        (integrableOn_inner_of_sq hfw_m hφ_gm hfw_sq hφ_gint),
        hu_weak.2 φ hφ_s hφ_c hφ_t, zero_sub, hF_weak φ hφ_s hφ_c hφ_t]
    -- Extend `F m` integrals from `D_m = closedAnnulus (ρ m) (2 * ρ m)` to `B_{R_out}`.
    have hFm_ball_int : ∀ m : Fin N,
        IntegrableOn (fun y => ‖F m y‖ ^ 2) (Metric.ball (0 : Euc 2) R_out) volume := by
      intro m
      set D_m := closedAnnulus (ρ m) (2 * ρ m)
      have hsplit : Metric.ball (0 : Euc 2) R_out =
          (Metric.ball (0 : Euc 2) R_out ∩ D_m) ∪ (Metric.ball (0 : Euc 2) R_out \ D_m) := by
        ext y; simp only [mem_union, mem_inter_iff, mem_diff]; tauto
      rw [hsplit]
      refine IntegrableOn.union ((hF_int m).mono_set inter_subset_right) ?_
      have h0 : IntegrableOn (fun _ : Euc 2 => (0 : ℝ)) (Metric.ball (0 : Euc 2) R_out \ D_m) volume :=
        integrableOn_zero
      refine h0.congr_fun (fun y hy => ?_) (measurableSet_ball.diff (measurableSet_closedAnnulus _ _))
      simp [hF_supp m y hy.2]
    have hFm_null_diff : ∀ m : Fin N,
        volume (closedAnnulus (ρ m) (2 * ρ m) \ Metric.ball (0 : Euc 2) R_out) = 0 := by
      intro m
      have hsub : closedAnnulus (ρ m) (2 * ρ m) \ Metric.ball (0 : Euc 2) R_out ⊆
          Metric.sphere (0 : Euc 2) R_out := by
        intro y ⟨hyD, hyB⟩
        rw [Metric.mem_sphere, dist_zero_right]
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hyB
        exact le_antisymm (le_trans hyD.2 (hρ_bounds m).2) hyB
      exact measure_mono_null hsub (volume_sphere_eq_zero hRout_pos)
    have hFm_int_eq : ∀ (m : Fin N) (g : Euc 2 → ℝ),
        (∀ y, y ∉ closedAnnulus (ρ m) (2 * ρ m) → g y = 0) →
        (∫ y in Metric.ball (0 : Euc 2) R_out, g y) =
          ∫ y in closedAnnulus (ρ m) (2 * ρ m), g y := by
      intro m g hg0
      set D_m := closedAnnulus (ρ m) (2 * ρ m)
      have hDm_meas := measurableSet_closedAnnulus (ρ m) (2 * ρ m)
      have h1 : (∫ y in Metric.ball (0 : Euc 2) R_out, g y) =
          ∫ y in Metric.ball (0 : Euc 2) R_out ∩ D_m, g y := by
        rw [← integral_indicator measurableSet_ball, ← integral_indicator (measurableSet_ball.inter hDm_meas)]
        congr 1; funext y
        by_cases hB : y ∈ Metric.ball (0 : Euc 2) R_out
        · by_cases hD : y ∈ D_m
          · rw [Set.indicator_of_mem hB,
              Set.indicator_of_mem (show y ∈ Metric.ball (0 : Euc 2) R_out ∩ D_m from ⟨hB, hD⟩)]
          · rw [Set.indicator_of_mem hB,
              Set.indicator_of_notMem (show y ∉ Metric.ball (0 : Euc 2) R_out ∩ D_m from fun h => hD h.2),
              hg0 y hD]
        · rw [Set.indicator_of_notMem hB,
            Set.indicator_of_notMem (show y ∉ Metric.ball (0 : Euc 2) R_out ∩ D_m from fun h => hB h.1)]
      have h2 : volume.restrict (Metric.ball (0 : Euc 2) R_out ∩ D_m) = volume.restrict D_m := by
        refine Measure.restrict_congr_set ?_
        rw [ae_eq_set]
        refine ⟨by simp [diff_eq_empty.mpr inter_subset_right], ?_⟩
        have hdiff : D_m \ (Metric.ball (0 : Euc 2) R_out ∩ D_m) = D_m \ Metric.ball (0 : Euc 2) R_out := by
          ext y; simp only [mem_diff, mem_inter_iff]; tauto
        rw [hdiff]
        exact hFm_null_diff m
      rw [h1, h2]
    have hFm_ball_meas : ∀ m : Fin N,
        AEStronglyMeasurable (F m) (volume.restrict (Metric.ball (0 : Euc 2) R_out)) := by
      intro m
      set D_m := closedAnnulus (ρ m) (2 * ρ m)
      have hDm_meas := measurableSet_closedAnnulus (ρ m) (2 * ρ m)
      have h_eq : F m = D_m.indicator (F m) := by
        funext y
        by_cases hy : y ∈ D_m
        · simp [hy]
        · simp [hy, hF_supp m y hy]
      rw [h_eq]
      exact ((aestronglyMeasurable_indicator_iff hDm_meas).mpr (hF_meas m)).mono_measure
        Measure.restrict_le_self
    -- Solve `-div(A₂ G m) = div(F m)` for each `m : Fin N`.
    choose G hG_h10 hG_weak using fun m : Fin N =>
      hPDE.dirichlet_weak_div_forcing R_out hRout_pos A₂ (3 / 4) (5 / 4)
        (by norm_num) (by norm_num) hA₂_smooth hA₂_ell34 (F m) (hFm_ball_meas m) (hFm_ball_int m)
    -- Obtain `e_comp m` classical `A₂`-harmonic on `B_{ρ m}` agreeing a.e. with `G m`.
    have he_comp_ex : ∀ m : Fin N,
        ∃ u : Euc 2 → ℝ, IsClassicalEllipticSol A₂ (Metric.ball (0 : Euc 2) (ρ m)) u ∧
          ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : Euc 2) (ρ m))), gradVec u y = G m y := by
      intro m
      have hρ_pos : 0 < ρ m := lt_of_lt_of_le hr₀_pos (hρ_bounds m).1
      have hρ_le : ρ m ≤ R_out := by linarith [(hρ_bounds m).2]
      refine hPDE.elliptic_interior_reg R_out (ρ m) hρ_pos hρ_le A₂ (3 / 4) (5 / 4)
        (by norm_num) (by norm_num) hA₂_smooth hA₂_ell34 (G m) (hG_h10 m) ?_
      intro φ hφ_s hφ_c hφ_t
      have hφ_tR : tsupport φ ⊆ Metric.ball (0 : Euc 2) R_out :=
        hφ_t.trans (Metric.ball_subset_ball hρ_le)
      have h1 : (∫ y in Metric.ball (0 : Euc 2) (ρ m),
          inner ℝ (Matrix.toEuclideanLin (A₂ y) (G m y)) (gradVec φ y)) =
          ∫ y in Metric.ball (0 : Euc 2) R_out,
            inner ℝ (Matrix.toEuclideanLin (A₂ y) (G m y)) (gradVec φ y) := by
        rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
        congr 1; funext y
        by_cases hy : y ∈ Metric.ball (0 : Euc 2) (ρ m)
        · simp only [Set.indicator_of_mem hy, Set.indicator_of_mem (Metric.ball_subset_ball hρ_le hy)]
        · have hnot : y ∉ tsupport φ := fun h => hy (hφ_t h)
          by_cases hR : y ∈ Metric.ball (0 : Euc 2) R_out
          · simp [Set.indicator_of_notMem hy, Set.indicator_of_mem hR,
              gradVec_eq_zero_of_not_mem_tsupport hnot]
          · simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hR]
      rw [h1, hG_weak m φ hφ_s hφ_c hφ_tR]
      have hzero : ∫ y in Metric.ball (0 : Euc 2) R_out, inner ℝ (F m y) (gradVec φ y) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
        by_cases hy : y ∈ Metric.ball (0 : Euc 2) (ρ m)
        · have hnotD : y ∉ closedAnnulus (ρ m) (2 * ρ m) := by
            rw [Metric.mem_ball, dist_zero_right] at hy
            intro hD; linarith [hD.1]
          simp [hF_supp m y hnotD]
        · have hnot : y ∉ tsupport φ := fun h => hy (hφ_t h)
          simp [gradVec_eq_zero_of_not_mem_tsupport hnot]
      rw [hzero, neg_zero]
    choose e_comp he_comp_sol he_comp_ae using he_comp_ex
    -- Prove linearity `gradVec e_J =ᵐ ∑ m, G m` on `B_{R_out}` via `energy_bound_of_weak_div_forcing`.
    let H : Euc 2 → Euc 2 := fun y => gradVec e_J y - ∑ m : Fin N, G m y
    have hH_h10 : IsH10Grad R_out H :=
      isH10Grad_sub hRout_pos he_h10
        (isH10Grad_finset_sum hRout_pos Finset.univ G fun m _ => hG_h10 m)
    have hH_weak : ∀ φ : Euc 2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball (0 : Euc 2) R_out →
        (∫ y in Metric.ball (0 : Euc 2) R_out,
          inner ℝ (Matrix.toEuclideanLin (A₂ y) (H y)) (gradVec φ y)) =
          -(∫ y in Metric.ball (0 : Euc 2) R_out, inner ℝ ((0 : Euc 2)) (gradVec φ y)) := by
      intro φ hφ_s hφ_c hφ_t
      simp only [inner_zero_left, integral_zero, neg_zero]
      obtain ⟨_, _, hφ_gcont, _, hφ_gint⟩ := continuousOn_fderivWithin_grad hRout_pos hφ_s.contDiffOn
      have hφ_gm : AEStronglyMeasurable (gradVec φ)
          (volume.restrict (Metric.ball (0 : Euc 2) R_out)) :=
        hφ_gcont.aestronglyMeasurable measurableSet_ball
      have hGm_int : ∀ m : Fin N, IntegrableOn
          (fun y => inner ℝ (Matrix.toEuclideanLin (A₂ y) (G m y)) (gradVec φ y))
          (Metric.ball (0 : Euc 2) R_out) volume := by
        intro m
        have hgm := isH10Grad_aestronglyMeasurable hRout_pos (hG_h10 m)
        have hAGm := aestronglyMeasurable_toEuclideanLin hA₂_smooth hgm
        have hAGsq : IntegrableOn (fun y => ‖Matrix.toEuclideanLin (A₂ y) (G m y)‖ ^ 2)
            (Metric.ball (0 : Euc 2) R_out) volume := by
          refine ((hG_h10 m).2.1.const_mul 4).mono'
            ((continuous_norm.comp_aestronglyMeasurable hAGm).pow 2) ?_
          filter_upwards with y
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 := norm_toEuclideanLin_le (hA₂_op1 y) (G m y)
          nlinarith [norm_nonneg (Matrix.toEuclideanLin (A₂ y) (G m y)), norm_nonneg (G m y)]
        exact integrableOn_inner_of_sq hAGm hφ_gm hAGsq hφ_gint
      have he_int : IntegrableOn
          (fun y => inner ℝ (fluxVec A₂ e_J y) (gradVec φ y))
          (Metric.ball (0 : Euc 2) R_out) volume := by
        obtain ⟨_, _, he_gcont, _, he_gint⟩ := continuousOn_fderivWithin_grad hRout_pos he_c
        have hfe_m : AEStronglyMeasurable (fluxVec A₂ e_J)
            (volume.restrict (Metric.ball (0 : Euc 2) R_out)) :=
          aestronglyMeasurable_toEuclideanLin hA₂_smooth
            (he_gcont.aestronglyMeasurable measurableSet_ball)
        have hfe_sq : IntegrableOn (fun y => ‖fluxVec A₂ e_J y‖ ^ 2)
            (Metric.ball (0 : Euc 2) R_out) volume := by
          refine (he_gint.const_mul 4).mono'
            ((continuous_norm.comp_aestronglyMeasurable hfe_m).pow 2) ?_
          filter_upwards with y
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          dsimp only [fluxVec]
          have h1 := norm_toEuclideanLin_le (hA₂_op1 y) (gradVec e_J y)
          nlinarith [norm_nonneg (Matrix.toEuclideanLin (A₂ y) (gradVec e_J y)),
            norm_nonneg (gradVec e_J y)]
        exact integrableOn_inner_of_sq hfe_m hφ_gm hfe_sq hφ_gint
      have hGm_sum_int : IntegrableOn
          (fun y => ∑ m : Fin N, inner ℝ (Matrix.toEuclideanLin (A₂ y) (G m y)) (gradVec φ y))
          (Metric.ball (0 : Euc 2) R_out) volume := by
        have hgen : ∀ s : Finset (Fin N), IntegrableOn
            (fun y => ∑ m ∈ s, inner ℝ (Matrix.toEuclideanLin (A₂ y) (G m y)) (gradVec φ y))
            (Metric.ball (0 : Euc 2) R_out) volume := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using (integrableOn_zero : IntegrableOn (fun _ : Euc 2 => (0 : ℝ)) _ volume)
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hGm_int a).add ih
        exact hgen Finset.univ
      have hGm_sum_val : (∫ y in Metric.ball (0 : Euc 2) R_out,
          ∑ m : Fin N, inner ℝ (Matrix.toEuclideanLin (A₂ y) (G m y)) (gradVec φ y)) =
          ∑ m : Fin N, ∫ y in Metric.ball (0 : Euc 2) R_out,
            inner ℝ (Matrix.toEuclideanLin (A₂ y) (G m y)) (gradVec φ y) := by
        have hgen : ∀ s : Finset (Fin N),
            IntegrableOn
              (fun y => ∑ m ∈ s, inner ℝ (Matrix.toEuclideanLin (A₂ y) (G m y)) (gradVec φ y))
              (Metric.ball (0 : Euc 2) R_out) volume ∧
            (∫ y in Metric.ball (0 : Euc 2) R_out,
              ∑ m ∈ s, inner ℝ (Matrix.toEuclideanLin (A₂ y) (G m y)) (gradVec φ y)) =
              ∑ m ∈ s, ∫ y in Metric.ball (0 : Euc 2) R_out,
                inner ℝ (Matrix.toEuclideanLin (A₂ y) (G m y)) (gradVec φ y) := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            exact ⟨by simpa using (integrableOn_zero : IntegrableOn (fun _ : Euc 2 => (0 : ℝ)) _ volume),
              by simp⟩
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact ⟨(hGm_int a).add ih.1, by rw [integral_add (hGm_int a) ih.1, ih.2]⟩
        exact (hgen Finset.univ).2
      have hEq : (fun y => inner ℝ (Matrix.toEuclideanLin (A₂ y) (H y)) (gradVec φ y)) =
          fun y => inner ℝ (fluxVec A₂ e_J y) (gradVec φ y) -
            ∑ m : Fin N, inner ℝ (Matrix.toEuclideanLin (A₂ y) (G m y)) (gradVec φ y) := by
        funext y
        simp only [H, fluxVec, map_sub, map_sum, inner_sub_left, sum_inner]
      rw [hEq, integral_sub he_int hGm_sum_int, hGm_sum_val, he_weak φ hφ_s hφ_c hφ_t]
      have hsum_eq : ∑ m : Fin N,
          (∫ y in Metric.ball (0 : Euc 2) R_out,
            inner ℝ (Matrix.toEuclideanLin (A₂ y) (G m y)) (gradVec φ y)) =
          -(∑ m : Fin N, ∫ y in closedAnnulus (ρ m) (2 * ρ m),
            inner ℝ (F m y) (gradVec φ y)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hG_weak m φ hφ_s hφ_c hφ_t,
          hFm_int_eq m (fun y => inner ℝ (F m y) (gradVec φ y)) fun y hy => by
            simp [hF_supp m y hy]]
      rw [hsum_eq, sub_self]
    have hH_zero_int : (∫ y in Metric.ball (0 : Euc 2) R_out, ‖H y‖ ^ 2) = 0 := by
      have hle := energy_bound_of_weak_div_forcing hRout_pos hA₂_smooth hA₂_op1 hA₂_ell34
        (by simp [integrableOn_zero] : IntegrableOn (fun _ => ‖(0 : Euc 2)‖ ^ 2)
          (Metric.ball (0 : Euc 2) R_out) volume)
        hH_h10 hH_weak
      simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), integral_zero, mul_zero] at hle
      exact le_antisymm hle (integral_nonneg fun _ => sq_nonneg _)
    have hH_ae : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : Euc 2) R_out)),
        gradVec e_J y = ∑ m : Fin N, G m y := by
      have hsq0 : (fun y => ‖H y‖ ^ 2) =ᵐ[volume.restrict (Metric.ball (0 : Euc 2) R_out)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
          hH_h10.2.1).mp hH_zero_int
      filter_upwards [hsq0] with y hy
      have hHy : H y = 0 := by
        have : ‖H y‖ = 0 := by nlinarith [norm_nonneg (H y), show ‖H y‖ ^ 2 = 0 from hy]
        exact norm_eq_zero.mp this
      exact sub_eq_zero.mp hHy
    -- Transfer each component from `B_{ρ m}` to `B_{r₀}` using `hNo`.
    have hGm_r0_bd : ∀ m : Fin N,
        Real.sqrt ((volume (Metric.ball (0 : Euc 2) r₀)).toReal⁻¹ *
          (∫ y in Metric.ball (0 : Euc 2) r₀, ‖G m y‖ ^ 2)) ≤
        4 * C_star * Real.sqrt ((volume (closedAnnulus (ρ m) (2 * ρ m))).toReal⁻¹ *
          (∫ y in closedAnnulus (ρ m) (2 * ρ m), ‖F m y‖ ^ 2)) := by
      intro m
      have hρ_pos : 0 < ρ m := lt_of_lt_of_le hr₀_pos (hρ_bounds m).1
      have hρ_le : ρ m ≤ R_out := by linarith [(hρ_bounds m).2]
      have hEb := energy_bound_of_weak_div_forcing hRout_pos hA₂_smooth hA₂_op1 hA₂_ell34
        (hFm_ball_int m) (hG_h10 m) (hG_weak m)
      rw [hFm_int_eq m (fun y => ‖F m y‖ ^ 2) fun y hy => by simp [hF_supp m y hy]] at hEb
      have hec_eq_ρ : ∫ y in Metric.ball (0 : Euc 2) (ρ m), ‖gradVec (e_comp m) y‖ ^ 2 =
          ∫ y in Metric.ball (0 : Euc 2) (ρ m), ‖G m y‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [he_comp_ae m] with y hy
        rw [hy]
      have hec_int_ρ : IntegrableOn (fun y => ‖gradVec (e_comp m) y‖ ^ 2)
          (Metric.ball (0 : Euc 2) (ρ m)) volume := by
        refine ((hG_h10 m).2.1.mono_set (Metric.ball_subset_ball hρ_le)).congr ?_
        filter_upwards [he_comp_ae m] with y hy
        rw [hy]
      have hρ_mono : ∫ y in Metric.ball (0 : Euc 2) (ρ m), ‖G m y‖ ^ 2 ≤
          ∫ y in Metric.ball (0 : Euc 2) R_out, ‖G m y‖ ^ 2 :=
        setIntegral_mono_set (hG_h10 m).2.1 (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall (Metric.ball_subset_ball hρ_le))
      have havg_ρ : ballL2GradAvg (ρ m) (e_comp m) ≤
          4 * Real.sqrt ((volume (closedAnnulus (ρ m) (2 * ρ m))).toReal⁻¹ *
            (∫ y in closedAnnulus (ρ m) (2 * ρ m), ‖F m y‖ ^ 2)) := by
        have hvol_eq : (volume (Metric.ball (0 : Euc 2) (ρ m))).toReal⁻¹ =
            3 * (volume (closedAnnulus (ρ m) (2 * ρ m))).toReal⁻¹ := by
          rw [volume_closedAnnulus_two hρ_pos]
          have hpos := volume_ball_toReal_pos hρ_pos
          field_simp [hpos.ne']
        have hsq : (volume (Metric.ball (0 : Euc 2) (ρ m))).toReal⁻¹ *
            (∫ y in Metric.ball (0 : Euc 2) (ρ m), ‖gradVec (e_comp m) y‖ ^ 2) ≤
            16 * ((volume (closedAnnulus (ρ m) (2 * ρ m))).toReal⁻¹ *
              (∫ y in closedAnnulus (ρ m) (2 * ρ m), ‖F m y‖ ^ 2)) := by
          rw [hec_eq_ρ, hvol_eq]
          have h1 : ∫ y in Metric.ball (0 : Euc 2) (ρ m), ‖G m y‖ ^ 2 ≤
              (16 / 9 : ℝ) * (∫ y in closedAnnulus (ρ m) (2 * ρ m), ‖F m y‖ ^ 2) :=
            le_trans hρ_mono hEb
          have hinv_nn : 0 ≤ (volume (closedAnnulus (ρ m) (2 * ρ m))).toReal⁻¹ :=
            inv_nonneg.mpr ENNReal.toReal_nonneg
          have hint_nn : 0 ≤ ∫ y in closedAnnulus (ρ m) (2 * ρ m), ‖F m y‖ ^ 2 :=
            integral_nonneg fun _ => sq_nonneg _
          nlinarith
        unfold ballL2GradAvg
        calc Real.sqrt ((volume (Metric.ball (0 : Euc 2) (ρ m))).toReal⁻¹ *
              (∫ y in Metric.ball (0 : Euc 2) (ρ m), ‖gradVec (e_comp m) y‖ ^ 2))
            ≤ Real.sqrt (16 * ((volume (closedAnnulus (ρ m) (2 * ρ m))).toReal⁻¹ *
                (∫ y in closedAnnulus (ρ m) (2 * ρ m), ‖F m y‖ ^ 2))) := Real.sqrt_le_sqrt hsq
          _ = 4 * Real.sqrt ((volume (closedAnnulus (ρ m) (2 * ρ m))).toReal⁻¹ *
                (∫ y in closedAnnulus (ρ m) (2 * ρ m), ‖F m y‖ ^ 2)) := by
              rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
                Real.sqrt_sq (by norm_num)]
      have htrans := hNo r₀ (ρ m) (e_comp m) hr₀_ge1 (hρ_bounds m).1 (he_comp_sol m) hec_int_ρ
      have hec_eq_r0 : ballL2GradAvg r₀ (e_comp m) =
          Real.sqrt ((volume (Metric.ball (0 : Euc 2) r₀)).toReal⁻¹ *
            (∫ y in Metric.ball (0 : Euc 2) r₀, ‖G m y‖ ^ 2)) := by
        unfold ballL2GradAvg
        congr 2
        refine integral_congr_ae ?_
        have hae := ae_restrict_of_ae_restrict_of_subset
          (Metric.ball_subset_ball (hρ_bounds m).1) (he_comp_ae m)
        filter_upwards [hae] with y hy
        rw [hy]
      rw [← hec_eq_r0]
      calc ballL2GradAvg r₀ (e_comp m)
          ≤ C_star * ballL2GradAvg (ρ m) (e_comp m) := htrans
        _ ≤ C_star * (4 * Real.sqrt ((volume (closedAnnulus (ρ m) (2 * ρ m))).toReal⁻¹ *
              (∫ y in closedAnnulus (ρ m) (2 * ρ m), ‖F m y‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left havg_ρ (by linarith)
        _ = 4 * C_star * Real.sqrt ((volume (closedAnnulus (ρ m) (2 * ρ m))).toReal⁻¹ *
              (∫ y in closedAnnulus (ρ m) (2 * ρ m), ‖F m y‖ ^ 2)) := by ring
    -- Combine on `B_{r₀}` via Minkowski to get `ballL2GradAvg r₀ e_J ≤ 1 / 4`.
    have heJ_r0_bd : ballL2GradAvg r₀ e_J ≤ 1 / 4 := by
      have hH_ae_r0 := ae_restrict_of_ae_restrict_of_subset
        (Metric.ball_subset_ball hr₀_le_Rout) hH_ae
      have heJ_eq_sum : ∫ y in Metric.ball (0 : Euc 2) r₀, ‖gradVec e_J y‖ ^ 2 =
          ∫ y in Metric.ball (0 : Euc 2) r₀, ‖∑ m : Fin N, G m y‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hH_ae_r0] with y hy
        rw [hy]
      have hmink := (sqrt_integral_finset_sum_le (s := Metric.ball (0 : Euc 2) r₀)
        Finset.univ G
        (fun m _ => (isH10Grad_aestronglyMeasurable hRout_pos (hG_h10 m)).mono_measure
          (Measure.restrict_mono (Metric.ball_subset_ball hr₀_le_Rout) le_rfl))
        (fun m _ => (hG_h10 m).2.1.mono_set (Metric.ball_subset_ball hr₀_le_Rout))).2.2
      have hvol_r0_nn : 0 ≤ (volume (Metric.ball (0 : Euc 2) r₀)).toReal⁻¹ :=
        inv_nonneg.mpr ENNReal.toReal_nonneg
      have hstep1 : ballL2GradAvg r₀ e_J ≤
          ∑ m : Fin N, Real.sqrt ((volume (Metric.ball (0 : Euc 2) r₀)).toReal⁻¹ *
            (∫ y in Metric.ball (0 : Euc 2) r₀, ‖G m y‖ ^ 2)) := by
        unfold ballL2GradAvg
        rw [heJ_eq_sum, Real.sqrt_mul hvol_r0_nn]
        calc Real.sqrt (volume (Metric.ball (0 : Euc 2) r₀)).toReal⁻¹ *
              Real.sqrt (∫ y in Metric.ball (0 : Euc 2) r₀, ‖∑ m : Fin N, G m y‖ ^ 2)
            ≤ Real.sqrt (volume (Metric.ball (0 : Euc 2) r₀)).toReal⁻¹ *
              ∑ m : Fin N, Real.sqrt (∫ y in Metric.ball (0 : Euc 2) r₀, ‖G m y‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hmink (Real.sqrt_nonneg _)
          _ = ∑ m : Fin N, Real.sqrt ((volume (Metric.ball (0 : Euc 2) r₀)).toReal⁻¹ *
                (∫ y in Metric.ball (0 : Euc 2) r₀, ‖G m y‖ ^ 2)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ => (Real.sqrt_mul hvol_r0_nn _).symm
      have hstep2 : ∑ m : Fin N, Real.sqrt ((volume (Metric.ball (0 : Euc 2) r₀)).toReal⁻¹ *
            (∫ y in Metric.ball (0 : Euc 2) r₀, ‖G m y‖ ^ 2)) ≤
          4 * C_star * (C₃ * (∑ j ∈ Finset.Icc j₀ J, (η j + S.eps_j j)) + C₃ * γ_top) := by
        calc ∑ m : Fin N, Real.sqrt ((volume (Metric.ball (0 : Euc 2) r₀)).toReal⁻¹ *
              (∫ y in Metric.ball (0 : Euc 2) r₀, ‖G m y‖ ^ 2))
            ≤ ∑ m : Fin N, 4 * C_star *
              Real.sqrt ((volume (closedAnnulus (ρ m) (2 * ρ m))).toReal⁻¹ *
                (∫ y in closedAnnulus (ρ m) (2 * ρ m), ‖F m y‖ ^ 2)) :=
              Finset.sum_le_sum fun m _ => hGm_r0_bd m
          _ = 4 * C_star * ∑ m : Fin N,
              Real.sqrt ((volume (closedAnnulus (ρ m) (2 * ρ m))).toReal⁻¹ *
                (∫ y in closedAnnulus (ρ m) (2 * ρ m), ‖F m y‖ ^ 2)) := by
              rw [← Finset.mul_sum]
          _ ≤ 4 * C_star * (C₃ * (∑ j ∈ Finset.Icc j₀ J, (η j + S.eps_j j)) + C₃ * γ_top) :=
              mul_le_mul_of_nonneg_left hF_sum (by linarith)
      have htail_J : 4 * C_star * C₃ * (∑ j ∈ Finset.Icc j₀ J, (η j + S.eps_j j)) ≤ 1 / 8 := by
        have h1 := htail_bound J hJ
        have h2 : 4 * C_star * C₃ * ε₀ = 1 / 8 := by
          simp only [ε₀]
          have hCne : C_star ≠ 0 := by linarith
          have hC3ne : C₃ ≠ 0 := hC₃_pos.ne'
          field_simp
          ring
        have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * C_star * C₃)
        linarith
      linarith
    -- Reverse triangle inequality on `B_{r₀}`: `1 / 2 ≤ ballL2GradAvg r₀ u_J`.
    have huJ_r0_lb : (1 / 2 : ℝ) ≤ ballL2GradAvg r₀ u_J := by
      have htri : ballL2GradAvg r₀ w_tilde ≤ ballL2GradAvg r₀ u_J + ballL2GradAvg r₀ e_J := by
        obtain ⟨_, _, he_gcont, _, he_gint⟩ := continuousOn_fderivWithin_grad hRout_pos he_c
        have hsub_r0 : Metric.ball (0 : Euc 2) r₀ ⊆ Metric.ball (0 : Euc 2) R_out :=
          Metric.ball_subset_ball hr₀_le_Rout
        have hw_eq : ∫ y in Metric.ball (0 : Euc 2) r₀, ‖gradVec w_tilde y‖ ^ 2 =
            ∫ y in Metric.ball (0 : Euc 2) r₀, ‖gradVec u_J y + (-gradVec e_J y)‖ ^ 2 := by
          refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
          have h1 := he_grad_eq y (hsub_r0 hy)
          have h2 : gradVec w_tilde y = gradVec u_J y + (-gradVec e_J y) := by
            rw [h1]; abel
          rw [h2]
        have hmink := sqrt_integral_add_le
          ((hu_gcont.mono hsub_r0).aestronglyMeasurable measurableSet_ball)
          ((he_gcont.mono hsub_r0).aestronglyMeasurable measurableSet_ball).neg
          (hu_gint.mono_set hsub_r0)
          (by simpa [norm_neg] using he_gint.mono_set hsub_r0)
        have hneg_eq : ∫ y in Metric.ball (0 : Euc 2) r₀, ‖-gradVec e_J y‖ ^ 2 =
            ∫ y in Metric.ball (0 : Euc 2) r₀, ‖gradVec e_J y‖ ^ 2 := by
          congr 1; funext y; rw [norm_neg]
        dsimp only [Pi.neg_apply] at hmink
        rw [hneg_eq] at hmink
        have hvol_nn : 0 ≤ (volume (Metric.ball (0 : Euc 2) r₀)).toReal⁻¹ :=
          inv_nonneg.mpr ENNReal.toReal_nonneg
        unfold ballL2GradAvg
        rw [hw_eq, Real.sqrt_mul hvol_nn, Real.sqrt_mul hvol_nn, Real.sqrt_mul hvol_nn, ← mul_add]
        exact mul_le_mul_of_nonneg_left hmink (Real.sqrt_nonneg _)
      linarith only [hw_core, heJ_r0_bd, htri]
    -- Outer energy bound and contradiction!
    have huJ_outer : ballL2GradAvg R_out u_J ≤ 2 * γ_top :=
      ballL2GradAvg_outer_bound hRout_pos hγ_pos hA₂_smooth hA₂_ell34 hA₂_ell12 hu_c hu_sol hu_bdry
    have hcontra_uJ := hNo r₀ R_out u_J hr₀_ge1 hr₀_le_Rout hu_sol hu_gint
    have hfinal : (1 / 2 : ℝ) ≤ 2 * C_star * γ_top := by
      calc (1 / 2 : ℝ) ≤ ballL2GradAvg r₀ u_J := huJ_r0_lb
        _ ≤ C_star * ballL2GradAvg R_out u_J := hcontra_uJ
        _ ≤ C_star * (2 * γ_top) := mul_le_mul_of_nonneg_left huJ_outer (by linarith only [hC_star])
        _ = 2 * C_star * γ_top := by ring
    linarith only [hfinal, hγ_small2]
  -- Step 3: Extract blow-up sequences `(r n, R n, u n)` from `hViolator`.
  choose r R u hr1 hrR hu_sol hu_int hu_gt using
    fun n : ℕ => hViolator ((n : ℝ) + 4) (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n => lt_of_lt_of_le zero_lt_one (hr1 n)
  have havg_R_pos : ∀ n : ℕ, 0 < ballL2GradAvg (R n) (u n) := by
    intro n
    have hle := ballL2GradAvg_le_ratio_mul (hr_pos n) (hrR n) (hu_int n)
    have hpos_r : 0 < ballL2GradAvg (r n) (u n) :=
      lt_of_le_of_lt (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (hu_gt n)
    have hratio_pos : 0 < R n / r n := div_pos (lt_of_lt_of_le (hr_pos n) (hrR n)) (hr_pos n)
    by_contra hle0
    push_neg at hle0
    have h0 : ballL2GradAvg (R n) (u n) = 0 := le_antisymm hle0 (Real.sqrt_nonneg _)
    rw [h0, mul_zero] at hle
    linarith only [hle, hpos_r]
  have hRatio_gt : ∀ n : ℕ, (n : ℝ) + 4 < R n / r n := by
    intro n
    have hle := ballL2GradAvg_le_ratio_mul (hr_pos n) (hrR n) (hu_int n)
    have hlt : ((n : ℝ) + 4) * ballL2GradAvg (R n) (u n) <
        (R n / r n) * ballL2GradAvg (R n) (u n) := lt_of_lt_of_le (hu_gt n) hle
    exact lt_of_mul_lt_mul_right hlt (havg_R_pos n).le
  have hr_lt_R : ∀ n : ℕ, r n < R n := by
    intro n
    have h1 : (1 : ℝ) < R n / r n := by linarith only [hRatio_gt n, Nat.cast_nonneg (α := ℝ) n]
    rwa [one_lt_div (hr_pos n)] at h1
  have hR_gt : ∀ n : ℕ, (n : ℝ) + 4 < R n := by
    intro n
    have h1 : ((n : ℝ) + 4) * r n < R n := (lt_div_iff₀ (hr_pos n)).mp (hRatio_gt n)
    have h2 : (n : ℝ) + 4 ≤ ((n : ℝ) + 4) * r n :=
      le_mul_of_one_le_right (by positivity) (hr1 n)
    linarith only [h1, h2]
  have hlin_top : Tendsto (fun n : ℕ => (n : ℝ) + 4) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine ⟨A₂, hA₂_smooth, hA₂_ell, hA₂_lp, hA₂_bohr, r, R, u,
    fun n => ⟨hr1 n, hr_lt_R n⟩, ?_, ?_, hu_sol, havg_R_pos, ?_⟩
  · exact tendsto_atTop_mono (fun n => (hR_gt n).le) hlin_top
  · refine squeeze_zero (g := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 4))
      (fun n => div_nonneg (hr_pos n).le (lt_trans (hr_pos n) (hr_lt_R n)).le)
      (fun n => ?_) ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlin_top)
    have hRpos : 0 < R n := lt_trans (hr_pos n) (hr_lt_R n)
    have h1 : ((n : ℝ) + 4) * r n < R n := (lt_div_iff₀ (hr_pos n)).mp (hRatio_gt n)
    rw [div_le_div_iff₀ hRpos (by positivity)]
    linarith only [h1]
  · refine tendsto_atTop_mono (fun n => ?_) hlin_top
    exact ((lt_div_iff₀ (havg_R_pos n)).mpr (hu_gt n)).le

/-- **Complete proof of Theorem 1.1** in all dimensions `d ≥ 2`. -/
theorem theorem_1_1_proof
    (hPDE : ClassicalEllipticPDE)
    {d : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {w : ℝ → ℝ}
    (hw_pos : ∀ R : ℝ, 1 ≤ R → 0 < w R)
    (hw_anti : AntitoneOn w (Set.Ici 1))
    (hw_zero : Tendsto w atTop (𝓝 0))
    (hw_nonDini : (∫⁻ R in Set.Ici (1 : ℝ), ENNReal.ofReal (w R / R)) = ⊤) :
    ∃ A : Euc d → Mat d,
      IsSmoothMat A ∧
      IsSymmElliptic A (1 - δ) (1 + δ) ∧
      IsCmLimitPeriodic A ∧
      (∀ R : ℝ, 1 ≤ R → bohrModulus A R ≤ w R) ∧
      ∃ (r R : ℕ → ℝ) (u : ℕ → Euc d → ℝ),
        (∀ n : ℕ, 1 ≤ r n ∧ r n < R n) ∧
        Tendsto R atTop atTop ∧
        Tendsto (fun n => r n / R n) atTop (𝓝 0) ∧
        (∀ n : ℕ, IsClassicalEllipticSol A (Metric.ball (0 : Euc d) (R n)) (u n)) ∧
        (∀ n : ℕ, 0 < ballL2GradAvg (R n) (u n)) ∧
        Tendsto (fun n => ballL2GradAvg (r n) (u n) / ballL2GradAvg (R n) (u n)) atTop atTop ∧
        (∀ n : ℕ,
          let v := meanSubtractedRescaled (R n) (u n)
          IsClassicalEllipticSol (fun x => A (R n • x)) (Metric.ball (0 : Euc d) 1) v ∧
          0 < ballL2Norm 1 v ∧
          BddAbove (Set.range fun x : Metric.ball (0 : Euc d) (1 / 2) => ‖gradVec v x.1‖)) ∧
        Tendsto (fun n =>
          let v := meanSubtractedRescaled (R n) (u n)
          ballLinfGrad (1 / 2) v / ballL2Norm 1 v) atTop atTop := by
  obtain ⟨A₂, hA₂_s, hA₂_e, hA₂_lp, hA₂_bohr, r, R, u₂, hrR, hR_top, hrR_z, hu₂_sol, hu₂_pos, hu₂_bu⟩ :=
    theorem_1_1_2d hPDE hδ0 hδ1 hw_pos hw_anti hw_zero hw_nonDini
  obtain ⟨hA_s, hA_e, hA_lp, hA_bohr, r', R', u, hrR', hR'_top, hrR'_z, hu_sol, _, hu_pos, hu_bu, hv_props, hv_bu⟩ :=
    directSum_blowup_lift hd hδ0 hδ1 hA₂_s hA₂_e hrR hR_top hrR_z hu₂_sol hu₂_pos hu₂_bu
  exact ⟨directSumId hd A₂, hA_s, hA_e, hA_lp hA₂_lp,
    fun R₀ hR₀ => le_trans (hA_bohr R₀ hR₀) (hA₂_bohr R₀ hR₀),
    r', R', u, hrR', hR'_top, hrR'_z, hu_sol, hu_pos, hu_bu, hv_props, hv_bu⟩

end AlmostPeriodicLipschitzFailure
