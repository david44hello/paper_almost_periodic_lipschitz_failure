module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import AlmostPeriodicLipschitzFailure.Defs.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib

@[expose] public section

open scoped ContDiff RealInnerProductSpace
open Filter MeasureTheory Set Topology

namespace AlmostPeriodicLipschitzFailure

set_option maxHeartbeats 800000

private noncomputable def cellMap (L : ℝ) (p : ℝ × ℝ) : Euc 2 :=
  (L * p.1) • vHex1 + (L * p.2) • vHex2

private def unitInterval : Set ℝ := Ico 0 1

private lemma continuous_cellMap (L : ℝ) : Continuous (cellMap L) := by
  unfold cellMap
  fun_prop

private lemma cellMap_image (L : ℝ) :
    cellMap L '' (unitInterval ×ˢ unitInterval) = hexCell L := by
  ext x
  constructor
  · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exact ⟨s, hs, t, ht, rfl⟩
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩

private lemma cell_compact_superset (L : ℝ) :
    ∃ K : Set (Euc 2), IsCompact K ∧ hexCell L ⊆ K := by
  refine ⟨cellMap L '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
    (isCompact_Icc.prod isCompact_Icc).image (continuous_cellMap L), ?_⟩
  rw [← cellMap_image]
  exact image_mono (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)

private lemma cell_integrable {E : Type*} [NormedAddCommGroup E]
    {f : Euc 2 → E} (hf : Continuous f) (L : ℝ) :
    IntegrableOn f (hexCell L) volume := by
  obtain ⟨K, hK, hs⟩ := cell_compact_superset L
  exact (hf.continuousOn.integrableOn_compact hK).mono_set hs

private noncomputable def planePair (x : Euc 2) : ℝ × ℝ := (x 0, x 1)

private lemma plane_preserving :
    MeasurePreserving planePair volume (volume.prod volume) := by
  have hp : MeasurePreserving (fun x : Euc 2 => x.ofLp) volume volume := by
    first
    | exact PiLp.volume_preserving_ofLp
    | exact PiLp.volume_preserving_ofLp _
  exact (volume_preserving_finTwoArrow ℝ).comp hp

private lemma plane_det (A : Euc 2 →L[ℝ] Euc 2) :
    LinearMap.det A.toLinearMap =
      A (EuclideanSpace.single 0 (1 : ℝ)) 0 *
        A (EuclideanSpace.single 1 (1 : ℝ)) 1 -
      A (EuclideanSpace.single 1 (1 : ℝ)) 0 *
        A (EuclideanSpace.single 0 (1 : ℝ)) 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]

private lemma plane_substitution {S : Set (Euc 2)} (hS : MeasurableSet S)
    {T : Euc 2 → Euc 2} (hd : Differentiable ℝ T) (hi : InjOn T S)
    {J : Euc 2 → ℝ}
    (hJ : ∀ x ∈ S, |LinearMap.det (fderiv ℝ T x).toLinearMap| = J x)
    (f : Euc 2 → ℝ) :
    (∫ z in T '' S, f z) = ∫ x in S, J x * f (T x) := by
  have ht : ∀ x ∈ S, HasFDerivWithinAt T (fderiv ℝ T x) S x :=
    fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt
  have h : (∫ z in T '' S, f z) =
      ∫ x in S, |LinearMap.det (fderiv ℝ T x).toLinearMap| • f (T x) := by
    first
    | exact integral_image_eq_integral_abs_det_fderiv_smul volume hS ht hi f
    | exact integral_image_eq_integral_abs_det_fderiv_smul hS ht hi f
  rw [h]
  apply setIntegral_congr_fun hS
  intro x hx
  simp only [hJ x hx, smul_eq_mul]

private lemma plane_preimage_integral {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    (∫ x in planePair ⁻¹' P, f (planePair x)) =
      ∫ p in P, f p ∂(volume.prod volume) := by
  have hm : AEStronglyMeasurable (P.indicator f) (Measure.map planePair volume) :=
    (hf.measurable.indicator hP).aestronglyMeasurable
  have h := integral_map plane_preserving.measurable.aemeasurable hm
  rw [plane_preserving.map_eq, integral_indicator hP] at h
  rw [← integral_indicator (hP.preimage plane_preserving.measurable), h]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : planePair x ∈ P
    · simp [hx]
    · simp [hx]

private lemma cell_change_of_variables {L : ℝ} (hL : 0 < L) :
    MeasurableSet (hexCell L) ∧
    ∀ f : Euc 2 → ℝ, Continuous f →
      (∫ z in hexCell L, f z) =
        (Real.sqrt 3 / 2 * L ^ 2) *
          ∫ p in unitInterval ×ˢ unitInterval, f (cellMap L p)
            ∂(volume.prod volume) := by
  let P := unitInterval ×ˢ unitInterval
  let S := planePair ⁻¹' P
  let T : Euc 2 →L[ℝ] Euc 2 :=
    (L • (EuclideanSpace.proj 0 : Euc 2 →L[ℝ] ℝ)).smulRight vHex1 +
    (L • (EuclideanSpace.proj 1 : Euc 2 →L[ℝ] ℝ)).smulRight vHex2
  have hP : MeasurableSet P := measurableSet_Ico.prod measurableSet_Ico
  have hS : MeasurableSet S := hP.preimage plane_preserving.measurable
  have hT : ∀ x, T x = cellMap L (planePair x) := fun _ => rfl
  have hi : Function.Injective T := by
    intro x y h
    have h1 : x 1 = y 1 := by
      apply mul_left_cancel₀ hL.ne'
      apply mul_right_cancel₀ (show Real.sqrt 3 / 2 ≠ 0 by positivity)
      simpa [T, vHex1, vHex2, smul_eq_mul] using
        congrArg (fun z : Euc 2 => z 1) h
    have h0 : x 0 = y 0 := by
      apply mul_left_cancel₀ hL.ne'
      simpa [T, vHex1, vHex2, smul_eq_mul, h1] using
        congrArg (fun z : Euc 2 => z 0) h
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have him : T '' S = hexCell L := by
    rw [← cellMap_image]
    apply Set.Subset.antisymm
    · rintro z ⟨x, hx, rfl⟩
      exact ⟨planePair x, hx, (hT x).symm⟩
    · rintro z ⟨⟨s, t⟩, hp, rfl⟩
      let x := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![s, t]
      have hx : planePair x = (s, t) := by simp [planePair, x]
      refine ⟨x, ?_, ?_⟩
      · change planePair x ∈ P
        rw [hx]
        exact hp
      · rw [hT, hx]
  have hmeas : MeasurableSet (T '' S) := by
    have hlin : Function.Injective T.toLinearMap := hi
    have hbij : Function.Bijective T.toLinearMap :=
      ⟨hlin, LinearMap.injective_iff_surjective.mp hlin⟩
    let e := (LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv
    have he : T '' S = e.symm ⁻¹' S := by
      change e '' S = e.symm ⁻¹' S
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro hz
        exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
    rw [he]
    exact hS.preimage e.symm.continuous.measurable
  have hdet : |LinearMap.det T.toLinearMap| = Real.sqrt 3 / 2 * L ^ 2 := by
    rw [plane_det]
    have hp : 0 < Real.sqrt 3 / 2 * L ^ 2 := by positivity
    refine (congrArg (fun r : ℝ => |r|) ?_).trans (abs_of_pos hp)
    simp [T, vHex1, vHex2, Pi.single_apply, smul_eq_mul]
    <;> ring
  refine ⟨him ▸ hmeas, ?_⟩
  intro f hf
  have hJ : ∀ x ∈ S, |LinearMap.det (fderiv ℝ T x).toLinearMap| =
      Real.sqrt 3 / 2 * L ^ 2 := by
    intro x _
    rw [ContinuousLinearMap.fderiv]
    exact hdet
  rw [← him, plane_substitution hS T.differentiable hi.injOn hJ f,
    integral_const_mul]
  exact congrArg (fun r : ℝ => Real.sqrt 3 / 2 * L ^ 2 * r)
    (plane_preimage_integral hP (hf.comp (continuous_cellMap L)))

/-- Volume of `hexCell L` equals `(√3 / 2) * L²` (positive and finite for `L > 0`). -/
theorem volume_hexCell {L : ℝ} (hL : 0 < L) :
    (volume (hexCell L)).toReal = (Real.sqrt 3 / 2) * L ^ 2 := by
  have h := (cell_change_of_variables hL).2 (fun _ => 1) continuous_const
  simpa [setIntegral_const, Measure.real, unitInterval, Measure.prod_prod,
    Real.volume_Ico] using h

private lemma smooth_coord {d : ℕ} {F : Euc d → Euc d}
    (hF : ContDiff ℝ ∞ F) (i : Fin d) :
    ContDiff ℝ ∞ (fun x => F x i) := by
  exact (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff.comp hF

private lemma smoothOn_coord {d : ℕ} {S : Set (Euc d)} {F : Euc d → Euc d}
    (hF : ContDiffOn ℝ ∞ F S) (i : Fin d) :
    ContDiffOn ℝ ∞ (fun x => F x i) S := by
  exact (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff.comp_contDiffOn hF

private lemma continuous_grad {d : ℕ} {u : Euc d → ℝ}
    (hu : ContDiff ℝ ∞ u) : Continuous (gradVec u) := by
  have hd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
    (continuous_pi fun i => hd.clm_apply continuous_const)

private lemma inner_grad {d : ℕ} (u : Euc d → ℝ) (x v : Euc d) :
    inner ℝ v (gradVec u x) = fderiv ℝ u x v := by
  have hv : ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) = v := by
    ext j
    simp [Pi.single_apply]
  calc
    inner ℝ v (gradVec u x) =
        ∑ i : Fin d, v i * fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) := by
      simp [PiLp.inner_apply, gradVec, mul_comm]
    _ = fderiv ℝ u x v := by
      have h := congrArg (fderiv ℝ u x) hv
      simpa [map_sum, map_smul, smul_eq_mul] using h

private lemma integral_cancel {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ}
    (hi : Integrable (fun x => f x + g x) μ)
    (hz : (∫ x, f x + g x ∂μ) = 0) :
    (∫ x, f x ∂μ) = -(∫ x, g x ∂μ) := by
  have hi' : Integrable (f + g) μ := hi
  by_cases hf : Integrable f μ
  · have hg : Integrable g μ := by
      simpa only [add_sub_cancel_left] using hi'.sub hf
    rw [integral_add hf hg] at hz
    exact eq_neg_of_add_eq_zero_left hz
  · have hg : ¬ Integrable g μ := by
      intro hg
      apply hf
      simpa only [add_sub_cancel_right] using hi'.sub hg
    rw [integral_undef hf, integral_undef hg, neg_zero]

private lemma product_divergence {d : ℕ} {F : Euc d → Euc d}
    {φ : Euc d → ℝ} {x : Euc d}
    (hF : ∀ i, DifferentiableAt ℝ (fun y => F y i) x)
    (hφ : DifferentiableAt ℝ φ x) :
    (∑ i : Fin d, fderiv ℝ (fun y => F y i * φ y) x
      (EuclideanSpace.single i (1 : ℝ))) =
        divVec F x * φ x + inner ℝ (F x) (gradVec φ x) := by
  unfold divVec
  rw [Finset.sum_mul]
  simp only [PiLp.inner_apply, gradVec]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ ((fun y => F y i) * φ) x
    (EuclideanSpace.single i (1 : ℝ)) = _
  rw [fderiv_mul (hF i) hφ]
  simp [smul_eq_mul]
  <;> ring

private lemma divergence_integral {d : ℕ} {S : Set (Euc d)}
    (hS : MeasurableSet S)
    {F : Euc d → Euc d} {φ : Euc d → ℝ}
    (hF : ∀ x ∈ S, ∀ i, DifferentiableAt ℝ (fun y => F y i) x)
    (hφ : ∀ x ∈ S, DifferentiableAt ℝ φ x)
    (hcomp : ∀ i : Fin d,
      IntegrableOn (fun x => fderiv ℝ (fun y => F y i * φ y) x
        (EuclideanSpace.single i (1 : ℝ))) S volume ∧
      (∫ x in S, fderiv ℝ (fun y => F y i * φ y) x
        (EuclideanSpace.single i (1 : ℝ))) = 0) :
    IntegrableOn (fun x => divVec F x * φ x + inner ℝ (F x) (gradVec φ x))
      S volume ∧
    (∫ x in S, divVec F x * φ x + inner ℝ (F x) (gradVec φ x)) = 0 := by
  let D : Fin d → Euc d → ℝ := fun i x =>
    fderiv ℝ (fun y => F y i * φ y) x (EuclideanSpace.single i (1 : ℝ))
  have hi : ∀ i, Integrable (D i) (volume.restrict S) := fun i => (hcomp i).1
  have he : (fun x => ∑ i, D i x) =ᵐ[volume.restrict S]
      (fun x => divVec F x * φ x + inner ℝ (F x) (gradVec φ x)) := by
    filter_upwards [ae_restrict_mem hS] with x hx
    exact product_divergence (hF x hx) (hφ x hx)
  constructor
  · exact (integrable_finsetSum _ fun i _ => hi i).congr he
  · rw [← integral_congr_ae he, integral_finsetSum _ fun i _ => hi i]
    exact Finset.sum_eq_zero fun i _ => (hcomp i).2

private lemma unit_line_integral {f : ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ t : ℝ, HasDerivAt f (g t) t)
    (hg : Continuous g) (hp : f 1 = f 0) :
    (∫ t in unitInterval, g t) = 0 := by
  unfold unitInterval
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h t) (hg.intervalIntegrable _ _)]
  exact sub_eq_zero.mpr hp

private lemma cell_fubini {L : ℝ} (hL : 0 < L)
    {f : Euc 2 → ℝ} (hf : Continuous f) :
    (∫ z in hexCell L, f z) =
        (Real.sqrt 3 / 2 * L ^ 2) *
          (∫ s in unitInterval, ∫ t in unitInterval, f (cellMap L (s, t))) ∧
    (∫ z in hexCell L, f z) =
        (Real.sqrt 3 / 2 * L ^ 2) *
          (∫ t in unitInterval, ∫ s in unitInterval, f (cellMap L (s, t))) := by
  have hi : IntegrableOn (fun p => f (cellMap L p))
      (unitInterval ×ˢ unitInterval) (volume.prod volume) :=
    ((hf.comp (continuous_cellMap L)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))).mono_set
          (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
  have hi' : Integrable (fun p => f (cellMap L p))
      ((volume.restrict unitInterval).prod (volume.restrict unitInterval)) := by
    rw [Measure.prod_restrict]
    exact hi
  rw [(cell_change_of_variables hL).2 f hf, ← Measure.prod_restrict]
  constructor
  · rw [integral_prod _ hi']
  · rw [integral_prod_symm _ hi']

private lemma cell_direction_integral {L : ℝ} (hL : 0 < L)
    {f : Euc 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hp : IsHexPeriodic L f)
    (v : Euc 2) :
    (∫ z in hexCell L, fderiv ℝ f z v) = 0 := by
  have hd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hdv : ∀ w : Euc 2, Continuous (fun z => fderiv ℝ f z w) :=
    fun _ => hd.clm_apply continuous_const
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have h1 : (∫ z in hexCell L, fderiv ℝ f z (L • vHex1)) = 0 := by
    rw [(cell_fubini hL (hdv _)).2]
    have hz : ∀ t : ℝ,
        (∫ s in unitInterval, fderiv ℝ f (cellMap L (s, t)) (L • vHex1)) = 0 := by
      intro t
      apply unit_line_integral (f := fun s => f (cellMap L (s, t)))
      · intro s
        have hline : HasDerivAt (fun r : ℝ => cellMap L (r, t)) (L • vHex1) s := by
          simpa [cellMap] using
            ((((hasDerivAt_id' s).const_mul L).smul_const vHex1).add_const
              ((L * t) • vHex2))
        exact (hdiff _).hasFDerivAt.comp_hasDerivAt s hline
      · exact (hdv _).comp ((continuous_cellMap L).comp
          (continuous_id.prodMk continuous_const))
      · have h := hp (cellMap L (0, t)) 1 0
        simpa [cellMap, hexLatticeVec, add_comm] using h
    simp_rw [hz]
    simp
  have h2 : (∫ z in hexCell L, fderiv ℝ f z (L • vHex2)) = 0 := by
    rw [(cell_fubini hL (hdv _)).1]
    have hz : ∀ s : ℝ,
        (∫ t in unitInterval, fderiv ℝ f (cellMap L (s, t)) (L • vHex2)) = 0 := by
      intro s
      apply unit_line_integral (f := fun t => f (cellMap L (s, t)))
      · intro t
        have hline : HasDerivAt (fun r : ℝ => cellMap L (s, r)) (L • vHex2) t := by
          simpa [cellMap] using
            ((((hasDerivAt_id' t).const_mul L).smul_const vHex2).const_add
              ((L * s) • vHex1))
        exact (hdiff _).hasFDerivAt.comp_hasDerivAt t hline
      · exact (hdv _).comp ((continuous_cellMap L).comp
          (continuous_const.prodMk continuous_id))
      · have h := hp (cellMap L (s, 0)) 0 1
        simpa [cellMap, hexLatticeVec] using h
    simp_rw [hz]
    simp
  let a := (v 0 - v 1 / Real.sqrt 3) / L
  let b := (2 * v 1 / Real.sqrt 3) / L
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hv : v = a • (L • vHex1) + b • (L • vHex2) := by
    ext i
    fin_cases i <;> simp [a, b, vHex1, vHex2, smul_eq_mul] <;>
      field_simp <;> ring
  have hi1 := (cell_integrable (hdv (L • vHex1)) L).const_mul a
  have hi2 := (cell_integrable (hdv (L • vHex2)) L).const_mul b
  have he : (fun z => fderiv ℝ f z v) =
      (fun z => a * fderiv ℝ f z (L • vHex1) +
        b * fderiv ℝ f z (L • vHex2)) := by
    funext z
    calc
      _ = fderiv ℝ f z (a • (L • vHex1) + b • (L • vHex2)) :=
        congrArg (fderiv ℝ f z) hv
      _ = _ := by
        rw [map_add, map_smul, map_smul (fderiv ℝ f z) b,
          smul_eq_mul, smul_eq_mul]
  rw [he, integral_add hi1 hi2, integral_const_mul, integral_const_mul, h1, h2]
  ring

/-- **Integration by parts on the hexagonal cell `Y_L`** for smooth `L Λ_hex`-periodic fields. -/
theorem ibp_hexCell {L : ℝ} (hL : 0 < L)
    {F : Euc 2 → Euc 2} (hF_smooth : ContDiff ℝ ∞ F) (hF_per : IsHexPeriodic L F)
    {φ : Euc 2 → ℝ} (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_per : IsHexPeriodic L φ) :
    (∫ z in hexCell L, divVec F z * φ z) =
      -(∫ z in hexCell L, inner ℝ (F z) (gradVec φ z)) := by
  have hcomp : ∀ i : Fin 2,
      IntegrableOn (fun x => fderiv ℝ (fun y => F y i * φ y) x
        (EuclideanSpace.single i (1 : ℝ))) (hexCell L) volume ∧
      (∫ x in hexCell L, fderiv ℝ (fun y => F y i * φ y) x
        (EuclideanSpace.single i (1 : ℝ))) = 0 := by
    intro i
    have hf := (smooth_coord hF_smooth i).mul hφ_smooth
    have hp : IsHexPeriodic L (fun y => F y i * φ y) := by
      intro y n m
      simp only [hF_per y n m, hφ_per y n m]
    exact ⟨cell_integrable
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const) L,
      cell_direction_integral hL hf hp _⟩
  have h := divergence_integral (cell_change_of_variables hL).1
    (F := F) (φ := φ)
    (fun x _ i => (smooth_coord hF_smooth i).differentiable (by simp) x)
    (fun x _ => hφ_smooth.differentiable (by simp) x) hcomp
  exact integral_cancel h.1 h.2

/-- Zero average of the gradient of a smooth `L Λ_hex`-periodic scalar function on `Y_L`. -/
theorem integral_gradVec_hexCell_eq_zero {L : ℝ} (hL : 0 < L)
    {φ : Euc 2 → ℝ} (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_per : IsHexPeriodic L φ) :
    (∫ z in hexCell L, gradVec φ z) = 0 := by
  let v := ∫ z in hexCell L, gradVec φ z
  have h := ibp_hexCell hL (F := fun _ => v) contDiff_const
    (fun _ _ _ => rfl) hφ_smooth hφ_per
  have hzero : (∫ z in hexCell L, inner ℝ v (gradVec φ z)) = 0 := by
    simpa [divVec] using h.symm
  have hi := cell_integrable (continuous_grad hφ_smooth) L
  have he : inner ℝ v v = 0 := by
    have hc := (innerSL ℝ v).integral_comp_comm hi
    change (∫ z in hexCell L, inner ℝ v (gradVec φ z)) = inner ℝ v v at hc
    exact hc.symm.trans hzero
  exact inner_self_eq_zero.mp he

private lemma uniqueDiff_closed_ball {d : ℕ} {R : ℝ} (hR : 0 < R) :
    UniqueDiffOn ℝ (Metric.closedBall (0 : Euc d) R) := by
  apply uniqueDiffOn_convex (convex_closedBall (0 : Euc d) R)
  exact ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hR)⟩

private lemma ball_gradient_extension {d : ℕ} {R : ℝ} (hR : 0 < R)
    {u : Euc d → ℝ} (hu : ContDiffOn ℝ ∞ u (Metric.closedBall (0 : Euc d) R)) :
    ∃ G : Euc d → Euc d, ContinuousOn G (Metric.closedBall (0 : Euc d) R) ∧
      EqOn G (gradVec u) (Metric.ball (0 : Euc d) R) := by
  let K := Metric.closedBall (0 : Euc d) R
  let D := fderivWithin ℝ u K
  have hD : ContinuousOn D K :=
    hu.continuousOn_fderivWithin (uniqueDiff_closed_ball hR) (by simp)
  let G : Euc d → Euc d := fun x =>
    (EuclideanSpace.equiv (Fin d) ℝ).symm
      (fun i => D x (EuclideanSpace.single i (1 : ℝ)))
  refine ⟨G, ?_, ?_⟩
  · exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i => hD.clm_apply continuousOn_const)
  · intro x hx
    have hk : K ∈ 𝓝 x :=
      mem_of_superset (Metric.isOpen_ball.mem_nhds hx) Metric.ball_subset_closedBall
    have he : D x = fderiv ℝ u x := fderivWithin_of_mem_nhds hk
    simp only [G, he, gradVec]

private lemma ball_grad_integrable {d : ℕ} {R : ℝ} (hR : 0 < R)
    {u : Euc d → ℝ} (hu : ContDiffOn ℝ ∞ u (Metric.closedBall (0 : Euc d) R)) :
    IntegrableOn (fun x => ‖gradVec u x‖ ^ 2) (Metric.ball (0 : Euc d) R) volume := by
  obtain ⟨G, hG, he⟩ := ball_gradient_extension hR hu
  have hi : IntegrableOn (fun x => ‖G x‖ ^ 2)
      (Metric.ball (0 : Euc d) R) volume :=
    ((hG.norm.pow 2).integrableOn_compact
      (isCompact_closedBall (0 : Euc d) R)).mono_set Metric.ball_subset_closedBall
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  simp only [he hx]

private lemma ball_differentiable {d : ℕ} {R : ℝ}
    {u : Euc d → ℝ} (hu : ContDiffOn ℝ ∞ u (Metric.closedBall (0 : Euc d) R))
    {x : Euc d} (hx : x ∈ Metric.ball (0 : Euc d) R) :
    DifferentiableAt ℝ u x := by
  exact (hu.differentiableOn (by simp) x (Metric.ball_subset_closedBall hx)).differentiableAt
    (mem_of_superset (Metric.isOpen_ball.mem_nhds hx) Metric.ball_subset_closedBall)

private lemma zero_extension_bound {d : ℕ} {R : ℝ} (hR : 0 < R)
    {f : Euc d → ℝ} (hf : ContDiffOn ℝ ∞ f (Metric.closedBall (0 : Euc d) R))
    (hz : ∀ x ∈ Metric.sphere (0 : Euc d) R, f x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x y : Euc d,
        ‖(Metric.ball (0 : Euc d) R).indicator f x -
          (Metric.ball (0 : Euc d) R).indicator f y‖ ≤ C * ‖x - y‖ := by
  let K := Metric.closedBall (0 : Euc d) R
  let B := Metric.ball (0 : Euc d) R
  have hd : ContinuousOn (fderivWithin ℝ f K) K :=
    hf.continuousOn_fderivWithin (uniqueDiff_closed_ball hR) (by simp)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc d) R).exists_bound_of_continuousOn hd
  let C := max M 0
  have hC : 0 ≤ C := le_max_right _ _
  have hbound : ∀ x ∈ K, ‖fderivWithin ℝ f K x‖ ≤ C :=
    fun x hx => (hM x hx).trans (le_max_left _ _)
  have hlip : ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * ‖x - y‖ := by
    intro x hx y hy
    exact (convex_closedBall (0 : Euc d) R).norm_image_sub_le_of_norm_fderivWithin_le
      (hf.differentiableOn (by simp)) hbound hy hx
  have hcross : ∀ x ∈ B, ∀ y ∉ B, ‖f x‖ ≤ C * ‖x - y‖ := by
    intro x hx y hy
    have hx' : ‖x‖ < R := by simpa [B, Metric.mem_ball] using hx
    have hy' : R ≤ ‖y‖ := by simpa [B, Metric.mem_ball] using hy
    let p : ℝ → Euc d := fun t => x + t • (y - x)
    have hp : Continuous p := by unfold p; fun_prop
    have hr : R ∈ Icc ‖p 0‖ ‖p 1‖ := by
      simpa [p] using (show R ∈ Icc ‖x‖ ‖y‖ from ⟨hx'.le, hy'⟩)
    obtain ⟨t, ht, het⟩ := intermediate_value_Icc zero_le_one
      hp.norm.continuousOn hr
    have hs : p t ∈ Metric.sphere (0 : Euc d) R := by
      simpa [Metric.mem_sphere] using het
    have hk : p t ∈ K := by
      simpa [K, Metric.mem_closedBall] using le_of_eq het
    have hh := hlip x (Metric.ball_subset_closedBall hx) (p t) hk
    rw [hz _ hs, sub_zero] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hC
    have he : x - p t = -(t • (y - x)) := by
      unfold p
      abel
    rw [he, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, norm_sub_rev y x]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  refine ⟨C, hC, ?_⟩
  intro x y
  by_cases hx : x ∈ B
  · by_cases hy : y ∈ B
    · simp only [show Metric.ball (0 : Euc d) R = B from rfl,
        indicator_of_mem hx, indicator_of_mem hy]
      exact hlip x (Metric.ball_subset_closedBall hx) y (Metric.ball_subset_closedBall hy)
    · simpa [B, hx, hy] using hcross x hx y hy
  · by_cases hy : y ∈ B
    · have h := hcross y hy x hx
      rw [norm_sub_rev] at h
      simpa [B, hx, hy] using h
    · simp only [show Metric.ball (0 : Euc d) R = B from rfl,
        indicator_of_notMem hx, indicator_of_notMem hy, sub_zero, norm_zero]
      exact mul_nonneg hC (norm_nonneg _)

private lemma ball_component_integral {d : ℕ} {R : ℝ} (hR : 0 < R)
    {f : Euc d → ℝ} (hf : ContDiffOn ℝ ∞ f (Metric.closedBall (0 : Euc d) R))
    (hz : ∀ x ∈ Metric.sphere (0 : Euc d) R, f x = 0) (i : Fin d) :
    IntegrableOn (fun x => fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)))
      (Metric.ball (0 : Euc d) R) volume ∧
    (∫ x in Metric.ball (0 : Euc d) R,
      fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))) = 0 := by
  letI : Nonempty (Fin d) := ⟨i⟩
  let B := Metric.ball (0 : Euc d) R
  let K := Metric.closedBall (0 : Euc d) R
  let v : Euc d := EuclideanSpace.single i (1 : ℝ)
  let g := B.indicator f
  let D := B.indicator (fun x => fderiv ℝ f x v)
  have hv : ‖v‖ = 1 := by simp [v]
  have hd : ContinuousOn (fderivWithin ℝ f K) K :=
    hf.continuousOn_fderivWithin (uniqueDiff_closed_ball hR) (by simp)
  have hi : IntegrableOn (fun x => fderiv ℝ f x v) B volume := by
    have hi' : IntegrableOn (fun x => fderivWithin ℝ f K x v) B volume :=
      ((hd.clm_apply (continuousOn_const (c := v))).integrableOn_compact
        (isCompact_closedBall (0 : Euc d) R)).mono_set Metric.ball_subset_closedBall
    apply hi'.congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hk : K ∈ 𝓝 x :=
      mem_of_superset (Metric.isOpen_ball.mem_nhds hx) Metric.ball_subset_closedBall
    rw [fderivWithin_of_mem_nhds hk]
  refine ⟨hi, ?_⟩
  have hg : Integrable g volume := by
    apply (integrable_indicator_iff measurableSet_ball).mpr
    exact (hf.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Euc d) R)).mono_set Metric.ball_subset_closedBall
  obtain ⟨C, hC, hLip⟩ := zero_extension_bound hR hf hz
  let q : ℝ → Euc d → ℝ := fun t x => t⁻¹ * (g (x + t • v) - g x)
  have htg : ∀ t : ℝ, Integrable (fun x => g (x + t • v)) volume := by
    intro t
    have hm := measurePreserving_add_right volume (t • v)
    have hi' : Integrable g (Measure.map (fun x => x + t • v) volume) := by
      rw [hm.map_eq]
      exact hg
    exact hi'.comp_measurable hm.measurable
  have hq : ∀ t : ℝ, Integrable (q t) volume :=
    fun t => ((htg t).sub hg).const_mul _
  have hqzero : ∀ t : ℝ, (∫ x, q t x) = 0 := by
    intro t
    unfold q
    rw [integral_const_mul, integral_sub (htg t) hg, integral_add_right_eq_self,
      sub_self, mul_zero]
  let bound := (Metric.closedBall (0 : Euc d) (R + 1)).indicator (fun _ => C)
  have hib : Integrable bound volume := by
    apply (integrable_indicator_iff measurableSet_closedBall).mpr
    exact continuousOn_const.integrableOn_compact
      (isCompact_closedBall (0 : Euc d) (R + 1))
  have hb : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂volume, ‖q t x‖ ≤ bound x := by
    have ht1 : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ‖t‖ < 1 := by
      exact (continuous_norm.continuousAt.eventually
        (gt_mem_nhds (by simp : ‖(0 : ℝ)‖ < 1))).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, ht1] with t ht ht'
    have ht0 : t ≠ 0 := ht
    apply ae_of_all
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : Euc d) (R + 1)
    · rw [show bound x = C from indicator_of_mem hx _]
      unfold q
      rw [norm_mul, norm_inv]
      calc
        _ ≤ ‖t‖⁻¹ * (C * ‖x + t • v - x‖) :=
          mul_le_mul_of_nonneg_left (hLip _ _) (by positivity)
        _ = C := by
          rw [add_sub_cancel_left, norm_smul, hv, mul_one]
          field_simp
    · have hx' : R + 1 < ‖x‖ := by
        simpa [Metric.mem_closedBall] using hx
      have hxB : x ∉ B := by
        simp only [B, Metric.mem_ball, dist_zero_right, not_lt]
        linarith
      have hxtB : x + t • v ∉ B := by
        simp only [B, Metric.mem_ball, dist_zero_right, not_lt]
        have h := norm_sub_le (x + t • v) (t • v)
        rw [add_sub_cancel_right, norm_smul, hv, mul_one] at h
        linarith
      simp [q, g, bound, hx, hxB, hxtB]
  have hnull : ∀ᵐ x : Euc d ∂volume, x ∉ Metric.sphere (0 : Euc d) R := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using
      (Measure.addHaar_sphere volume (0 : Euc d) R)
  have hlim : ∀ᵐ x ∂volume,
      Tendsto (fun t => q t x) (𝓝[≠] (0 : ℝ)) (𝓝 (D x)) := by
    filter_upwards [hnull] with x hx
    have hder : ∃ l : Euc d →L[ℝ] ℝ, HasFDerivAt g l x ∧ l v = D x := by
      by_cases hxB : x ∈ B
      · refine ⟨fderiv ℝ f x, ?_, ?_⟩
        · apply (ball_differentiable hf hxB).hasFDerivAt.congr_of_eventuallyEq
          filter_upwards [Metric.isOpen_ball.mem_nhds hxB] with y hy
          exact indicator_of_mem hy _
        · simp [D, hxB]
      · have hxK : x ∉ K := by
          simp only [K, Metric.mem_closedBall, dist_zero_right, not_le]
          have h1 : R ≤ ‖x‖ := by simpa [B, Metric.mem_ball] using hxB
          have h2 : ‖x‖ ≠ R := by simpa [Metric.mem_sphere] using hx
          exact lt_of_le_of_ne h1 (Ne.symm h2)
        refine ⟨0, ?_, by simp [D, hxB]⟩
        apply (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
        have hclosed : IsClosed K := Metric.isClosed_closedBall
        filter_upwards [hclosed.isOpen_compl.mem_nhds hxK] with y hy
        have hyK : y ∉ K := hy
        exact indicator_of_notMem (fun hyB => hyK (Metric.ball_subset_closedBall hyB)) _
    obtain ⟨l, hl, he⟩ := hder
    have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
    have hl' : HasFDerivAt g l (x + (0 : ℝ) • v) := by simpa using hl
    have hh := hl'.comp_hasDerivAt (0 : ℝ) hline
    simpa [q, he, smul_eq_mul, Function.comp_def] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hh)
  have hconv : Tendsto (fun t => ∫ x, q t x) (𝓝[≠] (0 : ℝ)) (𝓝 (∫ x, D x)) :=
    tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun t => (hq t).aestronglyMeasurable) hb hib hlim
  have hzero : (∫ x, D x) = 0 := by
    apply tendsto_nhds_unique hconv
    simpa only [hqzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[≠] (0 : ℝ)) (𝓝 0))
  rw [show D = B.indicator (fun x => fderiv ℝ f x v) from rfl,
    integral_indicator measurableSet_ball] at hzero
  exact hzero

private lemma ball_product_integral {d : ℕ} {R : ℝ} (hR : 0 < R)
    {F : Euc d → Euc d} {φ : Euc d → ℝ}
    (hF : ∀ x ∈ Metric.ball (0 : Euc d) R, ∀ i,
      DifferentiableAt ℝ (fun y => F y i) x)
    (hφ : ∀ x ∈ Metric.ball (0 : Euc d) R, DifferentiableAt ℝ φ x)
    (hp : ∀ i, ContDiffOn ℝ ∞ (fun y => F y i * φ y)
      (Metric.closedBall (0 : Euc d) R))
    (hz : ∀ x ∈ Metric.sphere (0 : Euc d) R, φ x = 0) :
    IntegrableOn (fun x => divVec F x * φ x + inner ℝ (F x) (gradVec φ x))
      (Metric.ball (0 : Euc d) R) volume ∧
    (∫ x in Metric.ball (0 : Euc d) R,
      divVec F x * φ x + inner ℝ (F x) (gradVec φ x)) = 0 := by
  apply divergence_integral measurableSet_ball hF hφ
  intro i
  exact ball_component_integral hR (hp i) (fun x hx => by rw [hz x hx, mul_zero]) i

/-- **Integration by parts on `B_R(0) ⊆ ℝ²`** when `φ = 0` on `∂B_R(0)`. -/
theorem ibp_ball2 {R : ℝ} (hR : 0 < R)
    {F : Euc 2 → Euc 2} (hF : ContDiffOn ℝ ∞ F (Metric.closedBall (0 : Euc 2) R))
    {φ : Euc 2 → ℝ} (hφ : ContDiffOn ℝ ∞ φ (Metric.closedBall (0 : Euc 2) R))
    (hφ_bdry : ∀ y ∈ Metric.sphere (0 : Euc 2) R, φ y = 0) :
    (∫ y in Metric.ball (0 : Euc 2) R, divVec F y * φ y) =
      -(∫ y in Metric.ball (0 : Euc 2) R, inner ℝ (F y) (gradVec φ y)) := by
  have h := ball_product_integral hR (F := F) (φ := φ)
    (fun _ hx i => ball_differentiable (smoothOn_coord hF i) hx)
    (fun _ hx => ball_differentiable hφ hx)
    (fun i => (smoothOn_coord hF i).mul hφ) hφ_bdry
  exact integral_cancel h.1 h.2

private lemma smooth_flux_coord {d : ℕ} {U : Set (Euc d)} (hU : IsOpen U)
    {A : Euc d → Mat d} (hA : IsSmoothMat A)
    {u : Euc d → ℝ} (hu : ContDiffOn ℝ ∞ u U) (i : Fin d) :
    ContDiffOn ℝ ∞ (fun x => fluxVec A u x i) U := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ u) U := by
    have huniq : UniqueDiffOn ℝ U := fun x hx =>
      uniqueDiffWithinAt_of_mem_nhds (hU.mem_nhds hx)
    apply (hu.fderivWithin huniq (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).congr
    intro x hx
    exact (fderivWithin_of_mem_nhds (hU.mem_nhds hx)).symm
  have hterm : ∀ j : Fin d, ContDiffOn ℝ ∞
      (fun x => A x i j * fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))) U :=
    fun j => (hA i j).contDiffOn.mul (hd.clm_apply contDiffOn_const)
  change ContDiffOn ℝ ∞
    (fun x => ∑ j : Fin d, A x i j *
      fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))) U
  exact ContDiffOn.sum fun j _ => hterm j

/-- **Integration by parts for compactly supported test functions** on `B_R(0) ⊆ ℝ^d`:
every smooth classical solution on `B_R(0)` with `L²` value and gradient is a weak solution. -/
theorem classical_to_weak_elliptic_sol {d : ℕ} {R : ℝ} (hR : 0 < R)
    {A : Euc d → Mat d} (hA : IsSmoothMat A)
    {u : Euc d → ℝ}
    (hu_sol : IsClassicalEllipticSol A (Metric.ball (0 : Euc d) R) u)
    (hu_l2 : IntegrableOn (fun y : Euc d => (u y) ^ 2 + ‖gradVec u y‖ ^ 2)
      (Metric.ball (0 : Euc d) R) volume) :
    IsWeakEllipticSol A (Metric.ball (0 : Euc d) R) u := by
  refine ⟨hu_l2, ?_⟩
  intro φ hφ _ hs
  let B := Metric.ball (0 : Euc d) R
  let K := Metric.closedBall (0 : Euc d) R
  let F := fluxVec A u
  have hF : ∀ i : Fin d, ContDiffOn ℝ ∞ (fun x => F x i) B :=
    smooth_flux_coord Metric.isOpen_ball hA hu_sol.1
  have hzero : ∀ x ∉ tsupport φ, φ x = 0 := by
    intro x hx
    by_contra h
    exact hx (subset_closure (show x ∈ Function.support φ from h))
  have hp : ∀ i, ContDiffOn ℝ ∞ (fun x => F x i * φ x) K := by
    intro i x _
    by_cases hx : x ∈ B
    · exact (((hF i).mul hφ.contDiffOn).contDiffAt
        (Metric.isOpen_ball.mem_nhds hx)).contDiffWithinAt
    · have hxt : x ∉ tsupport φ := fun h => hx (hs h)
      have he : (fun y => F y i * φ y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxt] with y hy
        rw [hzero y hy, mul_zero]
      exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
  have hb : ∀ x ∈ Metric.sphere (0 : Euc d) R, φ x = 0 := by
    intro x hx
    apply hzero
    intro h
    have h1 := hs h
    rw [Metric.mem_ball] at h1
    rw [Metric.mem_sphere] at hx
    exact (ne_of_lt h1) hx
  have h := ball_product_integral hR (F := F) (φ := φ)
    (fun x hx i => ((hF i).differentiableOn (by simp) x hx).differentiableAt
      (Metric.isOpen_ball.mem_nhds hx))
    (fun x _ => hφ.differentiable (by simp) x) hp hb
  refine Eq.trans ?_ h.2
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  simp [F, hu_sol.2 x hx]

open MeasureTheory.Measure in
private lemma affine_integral_bound {d : ℕ} {S : Set (Euc d)}
    (hS : MeasurableSet S) {W : Euc d → ℝ}
    (hi : IntegrableOn W S volume) (hn : ∀ x, 0 ≤ W x)
    {a : ℝ} (ha : 1 / 2 ≤ a) (b : Euc d)
    (hm : MapsTo (fun x => a • x + b) S S) :
    (∫ x in S, W (a • x + b)) ≤ (2 : ℝ) ^ d * ∫ x in S, W x := by
  let V := S.indicator W
  let g := fun x => V (x + b)
  have ha' : 0 < a := by linarith
  have hiV : Integrable V volume := (integrable_indicator_iff hS).mpr hi
  have hig : Integrable g volume := by
    have hp := measurePreserving_add_right volume b
    have hi' : Integrable V (Measure.map (fun x => x + b) volume) := by
      rw [hp.map_eq]
      exact hiV
    exact hi'.comp_measurable hp.measurable
  have hgn : ∀ x, 0 ≤ g x := by
    intro x
    by_cases hx : x + b ∈ S
    · simpa [g, V, hx] using hn (x + b)
    · simp [g, V, hx]
  have hgint : (∫ x, g x) = ∫ x in S, W x := by
    unfold g
    rw [integral_add_right_eq_self]
    exact integral_indicator hS
  have he : (∫ x in S, W (a • x + b)) = ∫ x in S, g (a • x) := by
    apply setIntegral_congr_fun hS
    intro x hx
    exact (indicator_of_mem (hm hx) W).symm
  have hpow : (a ^ Module.finrank ℝ (Euc d))⁻¹ ≤ (2 : ℝ) ^ d := by
    rw [← inv_pow, show Module.finrank ℝ (Euc d) = d by simp [Euc]]
    have hainv : a⁻¹ ≤ (2 : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ ha']
      linarith
    exact pow_le_pow_left₀ (by positivity) hainv d
  rw [he, setIntegral_comp_smul_of_pos volume g S ha', smul_eq_mul]
  calc
    _ ≤ (a ^ Module.finrank ℝ (Euc d))⁻¹ * ∫ x, g x := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact setIntegral_le_integral hig (ae_of_all _ hgn)
    _ ≤ (2 : ℝ) ^ d * ∫ x, g x :=
      mul_le_mul_of_nonneg_right hpow (integral_nonneg hgn)
    _ = _ := by rw [hgint]

private lemma line_energy_bound {d : ℕ} {S K : Set (Euc d)}
    (hc : Convex ℝ S) (hsub : S ⊆ K)
    {u : Euc d → ℝ} {G : Euc d → Euc d}
    (hd : ∀ x ∈ S, DifferentiableAt ℝ u x)
    (hG : ContinuousOn G K) (he : EqOn G (gradVec u) S)
    {M : ℝ} (hM : 0 ≤ M)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ M)
    {x y : Euc d} (hx : x ∈ S) (hy : y ∈ S) :
    (u x - u ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) ^ 2 ≤
      M ^ 2 * ∫ t in Icc (1 / 2 : ℝ) 1, ‖G (t • x + (1 - t) • y)‖ ^ 2 := by
  let I := Icc (1 / 2 : ℝ) 1
  let p : ℝ → Euc d := fun t => t • x + (1 - t) • y
  let D : ℝ → ℝ := fun t => inner ℝ (x - y) (G (p t))
  let W : ℝ → ℝ := fun t => ‖G (p t)‖ ^ 2
  let δ := u x - u ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)
  have hp : Continuous p := by unfold p; fun_prop
  have hps : MapsTo p I S := by
    intro t ht
    exact hc hx hy (by linarith [ht.1]) (by linarith [ht.2]) (by ring)
  have hgp : ContinuousOn (fun t => G (p t)) I :=
    hG.comp hp.continuousOn (fun _ ht => hsub (hps ht))
  have hD : ContinuousOn D I := continuousOn_const.inner hgp
  have hW : ContinuousOn W I := hgp.norm.pow 2
  have hiD : IntegrableOn D I volume := hD.integrableOn_compact isCompact_Icc
  have hiW : IntegrableOn W I volume := hW.integrableOn_compact isCompact_Icc
  have hder : ∀ t ∈ I, HasDerivAt (fun r => u (p r)) (D t) t := by
    intro t ht
    have hp' : HasDerivAt p (x - y) t := by
      have h := ((hasDerivAt_id' t).smul_const x).add
        (((hasDerivAt_id' t).const_sub 1).smul_const y)
      simp only [one_smul, neg_smul] at h
      rw [sub_eq_add_neg x y]
      exact h
    have hh := (hd (p t) (hps ht)).hasFDerivAt.comp_hasDerivAt t hp'
    simpa only [D, he (hps ht), inner_grad, Function.comp_def] using hh
  have hint : (∫ t in I, D t) = δ := by
    have hle : (1 / 2 : ℝ) ≤ 1 := by norm_num
    have hi : IntervalIntegrable D volume (1 / 2) 1 :=
      intervalIntegrable_iff_integrableOn_Ioc_of_le hle |>.mpr
        (hiD.mono_set Ioc_subset_Icc_self)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => u (p t)) (f' := D)
      (a := (1 / 2 : ℝ)) (b := 1)
      (fun t ht => hder t (by rwa [uIcc_of_le hle] at ht)) hi
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc] at h
    have hmid : p (1 / 2) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
      unfold p
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have hend : p 1 = x := by simp [p]
    rw [hend, hmid] at h
    exact h
  have hpw : ∀ t ∈ I, 2 * δ * D t ≤ δ ^ 2 + M ^ 2 * W t := by
    intro t _
    have h1 : |D t| ≤ M * ‖G (p t)‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hdiam x hx y hy) (norm_nonneg _))
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at h2
    unfold W
    nlinarith [sq_nonneg (δ - D t)]
  have hic : IntegrableOn (fun _ : ℝ => δ ^ 2) I volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hineq := setIntegral_mono_on (hiD.const_mul (2 * δ))
    (hic.add (hiW.const_mul (M ^ 2))) measurableSet_Icc hpw
  simp only [Pi.add_apply] at hineq
  rw [integral_const_mul, hint, integral_add hic (hiW.const_mul (M ^ 2)),
    integral_const_mul, setIntegral_const] at hineq
  have hv : volume.real I = 1 / 2 := by
    norm_num [I, Measure.real, Real.volume_Icc]
  rw [hv, smul_eq_mul] at hineq
  change δ ^ 2 ≤ M ^ 2 * ∫ t in I, W t
  nlinarith [sq_nonneg δ]

private lemma mean_square_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (hμ : 0 < μ.real univ)
    {u : α → ℝ} (hu : Integrable u μ)
    (hu2 : Integrable (fun x => (u x) ^ 2) μ)
    (hmean : (∫ x, u x ∂μ) = 0)
    {D : α → α → ℝ}
    (hi : Integrable (Function.uncurry D) (μ.prod μ))
    (hslice : ∀ᵐ y ∂μ, Integrable (fun x => D x y) μ ∧ Integrable (D y) μ)
    (hpoint : ∀ x y, (u x - u y) ^ 2 ≤ 2 * (D x y + D y x))
    {C : ℝ} (hb : ∀ᵐ y ∂μ, (∫ x, D x y ∂μ) ≤ C) :
    (∫ x, (u x) ^ 2 ∂μ) ≤ 4 * C := by
  let U := ∫ x, (u x) ^ 2 ∂μ
  let A := fun y => ∫ x, D x y ∂μ
  let B := fun y => ∫ x, D y x ∂μ
  have hiA : Integrable A μ := by
    first | exact hi.integral_prod_left | exact hi.integral_prod_right
  have hiB : Integrable B μ := by
    first | exact hi.integral_prod_right | exact hi.integral_prod_left
  have hAB : (∫ y, A y ∂μ) = ∫ y, B y ∂μ := by
    exact (integral_integral_swap hi).symm
  have hU : ∀ᵐ y ∂μ, U ≤ 2 * (A y + B y) := by
    filter_upwards [hslice] with y hy
    have hh := integral_mono (hu2.sub (hu.const_mul (2 * u y)))
      ((hy.1.add hy.2).const_mul 2)
      (show ∀ x, (u x) ^ 2 - 2 * u y * u x ≤ 2 * (D x y + D y x) from
        fun x => by nlinarith [hpoint x y, sq_nonneg (u y)])
    simp only [Pi.add_apply, Pi.sub_apply] at hh
    rw [integral_sub hu2 (hu.const_mul (2 * u y)), integral_const_mul, hmean,
      mul_zero, sub_zero, integral_const_mul, integral_add hy.1 hy.2] at hh
    exact hh
  have hU' := integral_mono_ae (integrable_const U)
    ((hiA.add hiB).const_mul 2) hU
  have hC := integral_mono_ae hiA (integrable_const C) hb
  simp only [Pi.add_apply] at hU'
  rw [integral_const, smul_eq_mul, integral_const_mul, integral_add hiA hiB,
    ← hAB] at hU'
  rw [integral_const, smul_eq_mul] at hC
  change U ≤ 4 * C
  apply le_of_mul_le_mul_left _ hμ
  linarith

private lemma convex_poincare {d : ℕ} {S K : Set (Euc d)}
    (hS : MeasurableSet S) (hpos : 0 < (volume S).toReal)
    (hc : Convex ℝ S) (hK : IsCompact K) (hKc : Convex ℝ K) (hsub : S ⊆ K)
    {u : Euc d → ℝ} (hu : ContinuousOn u K)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ u x)
    {G : Euc d → Euc d} (hG : ContinuousOn G K)
    (he : EqOn G (gradVec u) S)
    (hmean : (∫ x in S, u x) = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ M) :
    (∫ x in S, (u x) ^ 2) ≤
      4 * (M ^ 2 * (2 : ℝ) ^ d * ∫ x in S, ‖gradVec u x‖ ^ 2) := by
  let μ := (volume : Measure (Euc d)).restrict S
  haveI : IsFiniteMeasure μ := by
    constructor
    change volume.restrict S univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hsub) hK.measure_lt_top
  have hμ : 0 < μ.real univ := by
    simpa [μ, Measure.real] using hpos
  let I := Icc (1 / 2 : ℝ) 1
  let ν := (volume : Measure ℝ).restrict I
  let W := fun x => ‖G x‖ ^ 2
  let m := fun x y : Euc d => (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  let D := fun x y => (u x - u (m x y)) ^ 2
  have hW : ContinuousOn W K := hG.norm.pow 2
  have hiW : IntegrableOn W S volume := (hW.integrableOn_compact hK).mono_set hsub
  have hWn : ∀ x, 0 ≤ W x := fun x => sq_nonneg _
  have hm : ∀ x ∈ K, ∀ y ∈ K, m x y ∈ K :=
    fun _ hx _ hy => hKc hx hy (by norm_num) (by norm_num) (by norm_num)
  have hmc : Continuous (fun p : Euc d × Euc d => m p.1 p.2) := by
    unfold m
    fun_prop
  have hD : ContinuousOn (Function.uncurry D) (K ×ˢ K) := by
    have hf : MapsTo (fun p : Euc d × Euc d => p.1) (K ×ˢ K) K :=
      fun _ h => h.1
    have hmp : MapsTo (fun p : Euc d × Euc d => m p.1 p.2) (K ×ˢ K) K :=
      fun _ h => hm _ h.1 _ h.2
    exact ((hu.comp continuous_fst.continuousOn hf).sub
      (hu.comp hmc.continuousOn hmp)).pow 2
  have hiD : Integrable (Function.uncurry D) (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    exact (hD.integrableOn_compact (hK.prod hK)).mono_set (prod_mono hsub hsub)
  have hslice : ∀ᵐ y ∂μ, Integrable (fun x => D x y) μ ∧ Integrable (D y) μ := by
    filter_upwards [ae_restrict_mem hS] with y hy
    constructor
    · have hh : ContinuousOn (fun x => D x y) K :=
        hD.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ hx => ⟨hx, hsub hy⟩)
      exact (hh.integrableOn_compact hK).mono_set hsub
    · have hh : ContinuousOn (D y) K :=
        hD.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hx => ⟨hsub hy, hx⟩)
      exact (hh.integrableOn_compact hK).mono_set hsub
  have hpoint : ∀ x y, (u x - u y) ^ 2 ≤ 2 * (D x y + D y x) := by
    intro x y
    have hm' : m y x = m x y := add_comm _ _
    unfold D
    rw [hm']
    nlinarith [sq_nonneg (u x + u y - 2 * u (m x y))]
  have henergy : (∫ x in S, ‖gradVec u x‖ ^ 2) = ∫ x in S, W x := by
    apply setIntegral_congr_fun hS
    intro x hx
    simp [W, he hx]
  rw [henergy]
  apply mean_square_bound (μ := μ) hμ
    ((hu.integrableOn_compact hK).mono_set hsub)
    (((hu.pow 2).integrableOn_compact hK).mono_set hsub)
    hmean hiD hslice hpoint
  filter_upwards [ae_restrict_mem hS, hslice] with y hy hiy
  let p := fun (x : Euc d) (t : ℝ) => t • x + (1 - t) • y
  have hp : Continuous (fun q : Euc d × ℝ => p q.1 q.2) := by
    unfold p
    fun_prop
  have hpK : MapsTo (fun q : Euc d × ℝ => p q.1 q.2) (K ×ˢ I) K := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact hKc hx (hsub hy) (by linarith [ht.1]) (by linarith [ht.2]) (by ring)
  have hpW : Integrable (fun q : Euc d × ℝ => W (p q.1 q.2)) (μ.prod ν) := by
    unfold μ ν
    rw [Measure.prod_restrict]
    exact ((hW.comp hp.continuousOn hpK).integrableOn_compact
      (hK.prod isCompact_Icc)).mono_set (prod_mono hsub (Subset.rfl))
  have hip : Integrable (fun x => ∫ t, W (p x t) ∂ν) μ := by
    first | exact hpW.integral_prod_right | exact hpW.integral_prod_left
  have hit : Integrable (fun t => ∫ x, W (p x t) ∂μ) ν := by
    first | exact hpW.integral_prod_left | exact hpW.integral_prod_right
  have hstep : (∫ x, D x y ∂μ) ≤
      M ^ 2 * ∫ x, ∫ t, W (p x t) ∂ν ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae hiy.1 (hip.const_mul _)
    filter_upwards [ae_restrict_mem hS] with x hx
    exact line_energy_bound hc hsub hd hG he hM hdiam hx hy
  have hswap : (∫ x, ∫ t, W (p x t) ∂ν ∂μ) =
      ∫ t, ∫ x, W (p x t) ∂μ ∂ν :=
    integral_integral_swap hpW
  rw [hswap] at hstep
  let C := (2 : ℝ) ^ d * ∫ x in S, W x
  have hC : 0 ≤ C := mul_nonneg (by positivity) (setIntegral_nonneg hS fun x _ => hWn x)
  have hic : Integrable (fun _ : ℝ => C) ν :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have ht : (∫ t, ∫ x, W (p x t) ∂μ ∂ν) ≤ ∫ _t, C ∂ν := by
    apply integral_mono_ae hit hic
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    apply affine_integral_bound hS hiW hWn ht.1 ((1 - t) • y)
    intro x hx
    exact hc hx hy (by linarith [ht.1]) (by linarith [ht.2]) (by ring)
  have hv : ν.real univ = 1 / 2 := by
    norm_num [ν, I, Measure.real, Real.volume_Icc]
  rw [integral_const, hv, smul_eq_mul] at ht
  calc
    _ ≤ _ := hstep
    _ ≤ M ^ 2 * C := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = _ := by unfold C; ring

private lemma normalized_sqrt_bound {a b w r A : ℝ} {d : ℕ}
    (hw : 0 ≤ w) (hr : 0 < r)
    (h : a ≤ 4 * ((r * A) ^ 2 * (2 : ℝ) ^ d * b)) :
    Real.sqrt (w * a) ≤
      Real.sqrt (4 * A ^ 2 * (2 : ℝ) ^ d) * r * Real.sqrt (w * b) := by
  calc
    _ ≤ Real.sqrt ((4 * A ^ 2 * (2 : ℝ) ^ d) * (r ^ 2 * (w * b))) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ w * (4 * ((r * A) ^ 2 * (2 : ℝ) ^ d * b)) :=
          mul_le_mul_of_nonneg_left h hw
        _ = _ := by ring
    _ = _ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg r),
        Real.sqrt_sq hr.le]
      ring

private lemma convex_cell (L : ℝ) : Convex ℝ (hexCell L) := by
  rintro x ⟨s, hs, t, ht, rfl⟩ y ⟨p, hp, q, hq, rfl⟩ a b ha hb hab
  refine ⟨a * s + b * p, ?_, a * t + b * q, ?_, ?_⟩
  · simpa [smul_eq_mul] using
      (convex_Ico (0 : ℝ) 1) hs hp ha hb hab
  · simpa [smul_eq_mul] using
      (convex_Ico (0 : ℝ) 1) ht hq ha hb hab
  · module

private noncomputable def cellRadius : ℝ := ‖vHex1‖ + ‖vHex2‖ + 1

private lemma cellRadius_pos : 0 < cellRadius := by
  unfold cellRadius
  positivity

private lemma cell_radius_bound {L : ℝ} (hL : 0 < L) :
    hexCell L ⊆ Metric.closedBall (0 : Euc 2) (L * cellRadius) := by
  rintro x ⟨s, hs, t, ht, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hL.le hs.1), abs_of_nonneg (mul_nonneg hL.le ht.1)]
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hL.le hs.2.le) (norm_nonneg vHex1)
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hL.le ht.2.le) (norm_nonneg vHex2)
  unfold cellRadius
  nlinarith

/-- **Rescaled Torus Poincaré inequality** on `Y_L = hexCell L` with a universal constant `C_P`. -/
theorem poincare_hexCell :
    ∃ C_P : ℝ, 0 < C_P ∧
    ∀ (L : ℝ), 0 < L →
    ∀ g : Euc 2 → ℝ, ContDiff ℝ ∞ g → IsHexPeriodic L g →
      (∫ z in hexCell L, g z) = 0 →
      L⁻¹ * Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, (g z) ^ 2)) ≤
        C_P * Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, ‖gradVec g z‖ ^ 2)) := by
  let A := 2 * cellRadius
  have hA : 0 < A := mul_pos (by norm_num) cellRadius_pos
  refine ⟨Real.sqrt (4 * A ^ 2 * (2 : ℝ) ^ 2), by positivity, ?_⟩
  intro L hL g hg _ hmean
  have hv : 0 < (volume (hexCell L)).toReal := by
    rw [volume_hexCell hL]
    positivity
  have hs := cell_radius_bound hL
  have hdiam : ∀ x ∈ hexCell L, ∀ y ∈ hexCell L, ‖x - y‖ ≤ L * A := by
    intro x hx y hy
    have hx' := hs hx
    have hy' := hs hy
    rw [Metric.mem_closedBall, dist_zero_right] at hx' hy'
    unfold A
    nlinarith [norm_sub_le x y]
  have h := convex_poincare (cell_change_of_variables hL).1 hv (convex_cell L)
    (isCompact_closedBall (0 : Euc 2) (L * cellRadius))
    (convex_closedBall _ _) hs hg.continuous.continuousOn
    (fun x _ => hg.differentiable (by simp) x)
    (continuous_grad hg).continuousOn (fun _ _ => rfl)
    hmean (mul_pos hL hA).le hdiam
  have he := normalized_sqrt_bound
    (w := (volume (hexCell L)).toReal⁻¹) (by positivity) hL h
  rw [inv_mul_le_iff₀ hL]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using he

/-- **Mean-zero Ball Poincaré inequality** on `B_r(0) ⊆ ℝ^d` (`d ≥ 2`). -/
theorem poincare_ball_mean_zero (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_P : ℝ, 0 < C_P ∧
    ∀ (r : ℝ), 0 < r →
    ∀ u : Euc d → ℝ, ContDiffOn ℝ ∞ u (Metric.closedBall (0 : Euc d) r) →
      (∫ y in Metric.ball (0 : Euc d) r, u y) = 0 →
      Real.sqrt ((volume (Metric.ball (0 : Euc d) r)).toReal⁻¹ *
        (∫ y in Metric.ball (0 : Euc d) r, (u y) ^ 2)) ≤
        C_P * r * ballL2GradAvg r u := by
  refine ⟨Real.sqrt (4 * (2 : ℝ) ^ 2 * (2 : ℝ) ^ d), by positivity, ?_⟩
  intro r hr u hu hmean
  let B := Metric.ball (0 : Euc d) r
  have hv : 0 < (volume B).toReal := by
    apply ENNReal.toReal_pos
    · exact ne_of_gt (Metric.isOpen_ball.measure_pos volume
        ⟨0, Metric.mem_ball_self hr⟩)
    · exact ne_of_lt (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        (isCompact_closedBall (0 : Euc d) r).measure_lt_top)
  obtain ⟨G, hG, he⟩ := ball_gradient_extension hr hu
  have hdiam : ∀ x ∈ B, ∀ y ∈ B, ‖x - y‖ ≤ r * 2 := by
    intro x hx y hy
    have hx' : ‖x‖ < r := by simpa [B, Metric.mem_ball] using hx
    have hy' : ‖y‖ < r := by simpa [B, Metric.mem_ball] using hy
    linarith [norm_sub_le x y]
  have h := convex_poincare measurableSet_ball hv (convex_ball _ _)
    (isCompact_closedBall (0 : Euc d) r) (convex_closedBall _ _)
    Metric.ball_subset_closedBall hu.continuousOn
    (fun _ hx => ball_differentiable hu hx) hG he hmean
    (show 0 ≤ r * 2 by positivity) hdiam
  exact normalized_sqrt_bound (w := (volume B).toReal⁻¹) (by positivity) hr h

private lemma div_radial_product {u : Euc 2 → ℝ} {x : Euc 2}
    (hu : DifferentiableAt ℝ u x) :
    divVec (fun y => u y • y) x =
      2 * u x + inner ℝ x (gradVec u x) := by
  have hp : ∀ i : Fin 2, DifferentiableAt ℝ (fun y : Euc 2 => y i) x :=
    fun i => (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ).differentiableAt
  have h := product_divergence (F := fun y : Euc 2 => y) (φ := u) hp hu
  have hid : divVec (fun y : Euc 2 => y) x = 2 := by
    unfold divVec
    have hcoord : ∀ i : Fin 2,
        fderiv ℝ (fun y : Euc 2 => y i) x (EuclideanSpace.single i (1 : ℝ)) = 1 := by
      intro i
      change fderiv ℝ (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ) x
        (EuclideanSpace.single i (1 : ℝ)) = 1
      rw [ContinuousLinearMap.fderiv]
      simp
    simp [hcoord]
  rw [hid] at h
  simpa [divVec, smul_eq_mul, mul_comm] using h

/-- **Zero-boundary Poincaré inequality on the unit disk `B_1(0) ⊆ ℝ²`**:
`‖u‖_{L²(B_1)} ≤ 2 ‖∇u‖_{L²(B_1)}` for `u ∈ C^∞(closedBall 0 1)` with `u|_{∂B_1} = 0`. -/
theorem poincare_ball2_zero_bdry
    {u : Euc 2 → ℝ} (hu : ContDiffOn ℝ ∞ u (Metric.closedBall (0 : Euc 2) 1))
    (hu_bdry : ∀ y ∈ Metric.sphere (0 : Euc 2) 1, u y = 0) :
    ballL2Norm 1 u ≤ 2 * ballL2GradNorm 1 u := by
  let B := Metric.ball (0 : Euc 2) 1
  let F : Euc 2 → Euc 2 := fun y => u y • y
  have hF : ContDiffOn ℝ ∞ F (Metric.closedBall (0 : Euc 2) 1) :=
    hu.smul contDiffOn_id
  have h := ball_product_integral (R := 1) (by norm_num) (F := F) (φ := u)
    (fun _ hx i => ball_differentiable (smoothOn_coord hF i) hx)
    (fun _ hx => ball_differentiable hu hx)
    (fun i => (smoothOn_coord hF i).mul hu) hu_bdry
  have hiu : IntegrableOn (fun x => (u x) ^ 2) B volume :=
    ((hu.continuousOn.pow 2).integrableOn_compact
      (isCompact_closedBall (0 : Euc 2) 1)).mono_set Metric.ball_subset_closedBall
  have hig := ball_grad_integrable (by norm_num : (0 : ℝ) < 1) hu
  have hp : ∀ x ∈ B, (u x) ^ 2 - ‖gradVec u x‖ ^ 2 ≤
      divVec F x * u x + inner ℝ (F x) (gradVec u x) := by
    intro x hx
    have hx' : ‖x‖ < 1 := by simpa [B, Metric.mem_ball] using hx
    have hb : |inner ℝ x (gradVec u x)| ≤ ‖gradVec u x‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hx'.le)
    have hb2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hb2
    unfold F
    rw [div_radial_product (ball_differentiable hu hx), real_inner_smul_left]
    nlinarith [sq_nonneg (u x + inner ℝ x (gradVec u x))]
  have hm := setIntegral_mono_on (hiu.sub hig) h.1 measurableSet_ball hp
  simp only [Pi.sub_apply] at hm
  rw [integral_sub hiu hig, h.2] at hm
  have hle : (∫ x in B, (u x) ^ 2) ≤ ∫ x in B, ‖gradVec u x‖ ^ 2 :=
    sub_nonpos.mp hm
  unfold ballL2Norm ballL2GradNorm
  exact (Real.sqrt_le_sqrt hle).trans (by
    nlinarith [Real.sqrt_nonneg (∫ x in B, ‖gradVec u x‖ ^ 2)])

private def polarSquare : Set (Euc 2) :=
  {x | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1}

private def polarClosedSquare : Set (Euc 2) :=
  {x | ∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1}

private noncomputable def annulusParam (x : Euc 2) : Euc 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![(1 + x 0) * Real.cos (2 * Real.pi * x 1),
      (1 + x 0) * Real.sin (2 * Real.pi * x 1)]

private lemma polar_square_geometry :
    MeasurableSet polarSquare ∧
    0 < (volume polarSquare).toReal ∧
    Convex ℝ polarSquare ∧
    IsCompact polarClosedSquare ∧
    Convex ℝ polarClosedSquare ∧
    polarSquare ⊆ polarClosedSquare ∧
    ∀ x ∈ polarSquare, ∀ y ∈ polarSquare, ‖x - y‖ ≤ 4 := by
  have hop : IsOpen polarSquare := by
    have he : polarSquare =
        ⋂ i : Fin 2, (fun x : Euc 2 => x i) ⁻¹' Ioo (0 : ℝ) 1 := by
      ext x
      simp [polarSquare]
    rw [he]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ).continuous
  have hcl : IsClosed polarClosedSquare := by
    have he : polarClosedSquare =
        ⋂ i : Fin 2, (fun x : Euc 2 => x i) ⁻¹' Icc (0 : ℝ) 1 := by
      ext x
      simp [polarClosedSquare]
    rw [he]
    exact isClosed_iInter fun i =>
      isClosed_Icc.preimage (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ).continuous
  have hsub : polarSquare ⊆ polarClosedSquare :=
    fun _ hx i => Ioo_subset_Icc_self (hx i)
  have hnorm : ∀ x ∈ polarClosedSquare, ‖x‖ ≤ 2 := by
    intro x hx
    have h0 := hx 0
    have h1 := hx 1
    have he : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    nlinarith [h0.1, h0.2, h1.1, h1.2, norm_nonneg x,
      mul_nonneg h0.1 (sub_nonneg.mpr h0.2),
      mul_nonneg h1.1 (sub_nonneg.mpr h1.2)]
  have hk : IsCompact polarClosedSquare := by
    apply (isCompact_closedBall (0 : Euc 2) 2).of_isClosed_subset hcl
    intro x hx
    simpa [Metric.mem_closedBall] using hnorm x hx
  have hne : polarSquare.Nonempty := by
    refine ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm (fun _ => 1 / 2), ?_⟩
    intro i
    norm_num
  have hv : 0 < (volume polarSquare).toReal :=
    ENNReal.toReal_pos (ne_of_gt (hop.measure_pos volume hne))
      (ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hk.measure_lt_top))
  refine ⟨hop.measurableSet, hv, ?_, hk, ?_, hsub, ?_⟩
  · intro x hx y hy a b ha hb hab i
    simpa [smul_eq_mul] using
      (convex_Ioo (0 : ℝ) 1) (hx i) (hy i) ha hb hab
  · intro x hx y hy a b ha hb hab i
    simpa [smul_eq_mul] using
      (convex_Icc (0 : ℝ) 1) (hx i) (hy i) ha hb hab
  · intro x hx y hy
    linarith [norm_sub_le x y, hnorm x (hsub hx), hnorm y (hsub hy)]

private lemma plane_norm_sq (x : Euc 2) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private def polarStrip : Set (Euc 2) :=
  {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Ico (0 : ℝ) 1}

private lemma polarSquare_open : IsOpen polarSquare := by
  have he : polarSquare =
      ⋂ i : Fin 2, (fun x : Euc 2 => x i) ⁻¹' Ioo (0 : ℝ) 1 := by
    ext x
    simp [polarSquare]
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ).continuous

private lemma polarStrip_measurable : MeasurableSet polarStrip :=
  (measurableSet_Icc.prod measurableSet_Ico).preimage plane_preserving.measurable

private lemma polarStrip_restrict :
    volume.restrict polarStrip = volume.restrict polarSquare := by
  let P := Icc (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
  let Q := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hp : polarStrip = planePair ⁻¹' P := rfl
  have hq : polarSquare = planePair ⁻¹' Q := by
    ext x
    constructor
    · intro hx
      exact ⟨hx 0, hx 1⟩
    · intro hx i
      fin_cases i
      · exact hx.1
      · exact hx.2
  have hP : MeasurableSet P := measurableSet_Icc.prod measurableSet_Ico
  have hQ : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioo
  have hv : volume polarStrip = volume polarSquare := by
    rw [hp, hq, plane_preserving.measure_preimage hP.nullMeasurableSet,
      plane_preserving.measure_preimage hQ.nullMeasurableSet]
    simp [P, Q, Measure.prod_prod, Real.volume_Icc, Real.volume_Ico,
      Real.volume_Ioo]
  have hsub : polarSquare ⊆ polarStrip :=
    fun _ hx => ⟨Ioo_subset_Icc_self (hx 0), ⟨(hx 1).1.le, (hx 1).2⟩⟩
  obtain ⟨hs, _, _, hk, _, hsk, _⟩ := polar_square_geometry
  have hfin : volume polarSquare ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hsk) hk.measure_lt_top)
  have hnull : volume (polarStrip \ polarSquare) = 0 := by
    rw [measure_diff hsub hs.nullMeasurableSet hfin, hv, tsub_self]
  have hae : ∀ᵐ x : Euc 2 ∂volume, x ∉ polarStrip \ polarSquare := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using hnull
  apply Measure.restrict_congr_set
  filter_upwards [hae] with x hx
  have hiff : x ∈ polarStrip ↔ x ∈ polarSquare :=
    ⟨fun h => by
      by_contra hn
      exact hx ⟨h, hn⟩, fun h => hsub h⟩
  exact hiff

private noncomputable def annulusJ (x : Euc 2) : ℝ :=
  2 * Real.pi * (1 + x 0)

private lemma annulusJ_bounds {x : Euc 2} (hx : x 0 ∈ Icc (0 : ℝ) 1) :
    1 ≤ annulusJ x ∧ annulusJ x ≤ 4 * Real.pi := by
  unfold annulusJ
  constructor
  · nlinarith [Real.pi_gt_three, hx.1, mul_nonneg Real.pi_pos.le hx.1]
  · nlinarith [mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le]

private lemma annulusParam_norm {x : Euc 2} (hx : 0 ≤ x 0) :
    ‖annulusParam x‖ = 1 + x 0 := by
  have he : ‖annulusParam x‖ ^ 2 = (1 + x 0) ^ 2 := by
    rw [plane_norm_sq]
    simp [annulusParam]
    <;> linear_combination
      (1 + x 0) ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * x 1)
  nlinarith [norm_nonneg (annulusParam x)]

private lemma annulusParam_maps :
    MapsTo annulusParam polarClosedSquare (closedAnnulus 1 2) := by
  intro x hx
  have h0 := hx 0
  change 1 ≤ ‖annulusParam x‖ ∧ ‖annulusParam x‖ ≤ 2
  rw [annulusParam_norm h0.1]
  constructor <;> linarith [h0.1, h0.2]

private lemma annulusParam_smooth : ContDiff ℝ ∞ annulusParam := by
  let e := fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ)
  have he : annulusParam = fun x : Euc 2 =>
      ((1 + x 0) * Real.cos (2 * Real.pi * x 1)) • e 0 +
      ((1 + x 0) * Real.sin (2 * Real.pi * x 1)) • e 1 := by
    funext x
    ext i
    fin_cases i <;> simp [annulusParam, e, Pi.single_apply]
  have h0 : ContDiff ℝ ∞ (fun x : Euc 2 => x 0) :=
    (EuclideanSpace.proj 0 : Euc 2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : Euc 2 => x 1) :=
    (EuclideanSpace.proj 1 : Euc 2 →L[ℝ] ℝ).contDiff
  have hr := (contDiff_const (c := (1 : ℝ))).add h0
  have ht := (contDiff_const (c := 2 * Real.pi)).mul h1
  rw [he]
  exact ((hr.mul ht.cos).smul contDiff_const).add
    ((hr.mul ht.sin).smul contDiff_const)

private lemma annulus_columns (x v : Euc 2) :
    fderiv ℝ annulusParam x v 0 =
      v 0 * Real.cos (2 * Real.pi * x 1) -
        annulusJ x * v 1 * Real.sin (2 * Real.pi * x 1) ∧
    fderiv ℝ annulusParam x v 1 =
      v 0 * Real.sin (2 * Real.pi * x 1) +
        annulusJ x * v 1 * Real.cos (2 * Real.pi * x 1) := by
  let p := fun t : ℝ => x + t • v
  have hp : HasDerivAt p v 0 := by
    simpa [p] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hp0 : p 0 = x := by simp [p]
  have hd : HasFDerivAt annulusParam (fderiv ℝ annulusParam x) (p 0) := by
    rw [hp0]
    exact (annulusParam_smooth.differentiable (by simp) x).hasFDerivAt
  have hp' : HasDerivAt (fun t => annulusParam (p t))
      (fderiv ℝ annulusParam x v) 0 :=
    hd.comp_hasDerivAt 0 hp
  have hc : ∀ i : Fin 2, HasDerivAt (fun t => annulusParam (p t) i)
      (fderiv ℝ annulusParam x v i) 0 := by
    intro i
    exact (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hp'
  have hpc : ∀ i : Fin 2, HasDerivAt (fun t => p t i) (v i) 0 := by
    intro i
    exact (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hp
  have hr := (hpc 0).const_add (1 : ℝ)
  have ht := (hpc 1).const_mul (2 * Real.pi)
  have h0 := (hc 0).unique (hr.mul ht.cos)
  have h1 := (hc 1).unique (hr.mul ht.sin)
  constructor
  · refine h0.trans ?_
    simp only [hp0, annulusJ]
    ring
  · refine h1.trans ?_
    simp only [hp0, annulusJ]
    ring

private lemma annulus_angle_inj {a b : ℝ}
    (ha : a ∈ Ico 0 (2 * Real.pi)) (hb : b ∈ Ico 0 (2 * Real.pi))
    (hc : Real.cos a = Real.cos b) (hs : Real.sin a = Real.sin b) :
    a = b := by
  have hlt : ∀ s t : ℝ, s ∈ Ico 0 (2 * Real.pi) →
      t ∈ Ico 0 (2 * Real.pi) → Real.cos s = Real.cos t →
      Real.sin s = Real.sin t → s < t → False := by
    intro s t hst htt hcos hsin h
    have h1 : Real.cos (t - s) = 1 := by
      rw [Real.cos_sub, ← hcos, ← hsin]
      nlinarith [Real.sin_sq_add_cos_sq s]
    have h2 := Real.sin_pos_of_pos_of_lt_pi
      (show 0 < (t - s) / 2 by linarith)
      (show (t - s) / 2 < Real.pi by linarith [hst.1, htt.2])
    have h3 := Real.cos_two_mul ((t - s) / 2)
    rw [show 2 * ((t - s) / 2) = t - s by ring, h1] at h3
    nlinarith [Real.sin_sq_add_cos_sq ((t - s) / 2), sq_pos_of_pos h2]
  exact le_antisymm (le_of_not_gt (hlt b a hb ha hc.symm hs.symm))
    (le_of_not_gt (hlt a b ha hb hc hs))

private lemma annulusParam_inj : InjOn annulusParam polarStrip := by
  intro x hx y hy hxy
  have h0 : x 0 = y 0 := by
    have h := congrArg norm hxy
    rw [annulusParam_norm hx.1.1, annulusParam_norm hy.1.1] at h
    linarith
  have hr : 1 + y 0 ≠ 0 := by linarith [hy.1.1]
  have hc : Real.cos (2 * Real.pi * x 1) = Real.cos (2 * Real.pi * y 1) := by
    apply mul_left_cancel₀ hr
    simpa [annulusParam, h0] using congrArg (fun z : Euc 2 => z 0) hxy
  have hs : Real.sin (2 * Real.pi * x 1) = Real.sin (2 * Real.pi * y 1) := by
    apply mul_left_cancel₀ hr
    simpa [annulusParam, h0] using congrArg (fun z : Euc 2 => z 1) hxy
  have hrange : ∀ t ∈ Ico (0 : ℝ) 1, 2 * Real.pi * t ∈ Ico 0 (2 * Real.pi) := by
    intro t ht
    exact ⟨mul_nonneg (by positivity) ht.1,
      mul_lt_of_lt_one_right (by positivity) ht.2⟩
  have h1 := mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    (annulus_angle_inj (hrange _ hx.2) (hrange _ hy.2) hc hs)
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma annulus_angle_exists (z : Euc 2) :
    ∃ t ∈ Ico (0 : ℝ) (2 * Real.pi),
      ‖z‖ * Real.cos t = z 0 ∧ ‖z‖ * Real.sin t = z 1 := by
  have hnorm := plane_norm_sq z
  have hmem : z 0 ∈ Icc (‖z‖ * Real.cos Real.pi) (‖z‖ * Real.cos 0) := by
    rw [Real.cos_pi, Real.cos_zero, mul_neg_one, mul_one]
    constructor <;> nlinarith [norm_nonneg z, sq_nonneg (z 1)]
  have hcont : Continuous (fun t : ℝ => ‖z‖ * Real.cos t) :=
    continuous_const.mul Real.continuous_cos
  obtain ⟨t, ht, hc⟩ := intermediate_value_Icc' Real.pi_pos.le
    hcont.continuousOn hmem
  have hsq : (‖z‖ * Real.sin t) ^ 2 = (z 1) ^ 2 := by
    have h := congrArg (fun r : ℝ => r ^ 2) hc
    change (‖z‖ * Real.cos t) ^ 2 = (z 0) ^ 2 at h
    linear_combination
      ‖z‖ ^ 2 * Real.sin_sq_add_cos_sq t - h + hnorm
  by_cases hs : ‖z‖ * Real.sin t = z 1
  · exact ⟨t, ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩, hc, hs⟩
  · have hneg : ‖z‖ * Real.sin t = -(z 1) :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left hs
    have ht0 : 0 < t := by
      by_contra h
      have ht' : t = 0 := le_antisymm (le_of_not_gt h) ht.1
      rw [ht', Real.sin_zero, mul_zero] at hs hneg
      exact hs (by linarith)
    refine ⟨2 * Real.pi - t, ⟨by linarith [ht.2, Real.pi_pos], by linarith⟩, ?_, ?_⟩
    · simpa [Real.cos_sub] using hc
    · simp [Real.sin_sub]
      <;> linarith

private lemma annulus_image :
    annulusParam '' polarStrip = closedAnnulus 1 2 := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    apply annulusParam_maps
    intro i
    fin_cases i
    · exact hx.1
    · exact Ico_subset_Icc_self hx.2
  · intro hz
    obtain ⟨t, ht, hc, hs⟩ := annulus_angle_exists z
    let x := (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![‖z‖ - 1, t / (2 * Real.pi)]
    have hx0 : x 0 = ‖z‖ - 1 := by simp [x]
    have hx1 : x 1 = t / (2 * Real.pi) := by simp [x]
    have ht' : 2 * Real.pi * x 1 = t := by
      rw [hx1]
      field_simp
    have hr : 1 + x 0 = ‖z‖ := by rw [hx0]; ring
    refine ⟨x, ?_, ?_⟩
    · change x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Ico (0 : ℝ) 1
      rw [hx0, hx1]
      refine ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩,
        div_nonneg ht.1 (by positivity), ?_⟩
      exact (div_lt_one (by positivity : 0 < 2 * Real.pi)).mpr ht.2
    · ext i
      fin_cases i
      · change (1 + x 0) * Real.cos (2 * Real.pi * x 1) = z 0
        rw [hr, ht', hc]
      · change (1 + x 0) * Real.sin (2 * Real.pi * x 1) = z 1
        rw [hr, ht', hs]

private lemma annulus_formula (f : Euc 2 → ℝ) :
    (∫ z in closedAnnulus 1 2, f z) =
      ∫ x in polarSquare, annulusJ x * f (annulusParam x) := by
  have hJ : ∀ x ∈ polarStrip,
      |LinearMap.det (fderiv ℝ annulusParam x).toLinearMap| = annulusJ x := by
    intro x hx
    have hpos : 0 < annulusJ x := by
      linarith [(annulusJ_bounds hx.1).1]
    rw [plane_det]
    refine (congrArg (fun r : ℝ => |r|) ?_).trans (abs_of_pos hpos)
    rw [(annulus_columns x _).1, (annulus_columns x _).2,
      (annulus_columns x _).1, (annulus_columns x _).2]
    simp [Pi.single_apply]
    <;> linear_combination
      annulusJ x * Real.sin_sq_add_cos_sq (2 * Real.pi * x 1)
  have h := plane_substitution polarStrip_measurable
    (annulusParam_smooth.differentiable (by simp)) annulusParam_inj hJ f
  rw [annulus_image, polarStrip_restrict] at h
  exact h

private lemma square_gradient_extension {f : Euc 2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f polarClosedSquare) :
    ∃ G : Euc 2 → Euc 2, ContinuousOn G polarClosedSquare ∧
      EqOn G (gradVec f) polarSquare := by
  obtain ⟨_, _, _, _, hc, hsub, _⟩ := polar_square_geometry
  have huniq : UniqueDiffOn ℝ polarClosedSquare := by
    apply uniqueDiffOn_convex hc
    let x := (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun _ => 1 / 2)
    have hx : x ∈ polarSquare := by
      intro i
      norm_num [x]
    exact ⟨x, mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (polarSquare_open.mem_nhds hx) hsub)⟩
  let D := fderivWithin ℝ f polarClosedSquare
  have hD : ContinuousOn D polarClosedSquare :=
    hf.continuousOn_fderivWithin huniq (by simp)
  let G : Euc 2 → Euc 2 := fun x =>
    (EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun i => D x (EuclideanSpace.single i (1 : ℝ)))
  refine ⟨G, ?_, ?_⟩
  · exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i => hD.clm_apply continuousOn_const)
  · intro x hx
    have hk : polarClosedSquare ∈ 𝓝 x :=
      mem_of_superset (polarSquare_open.mem_nhds hx) hsub
    have he : D x = fderiv ℝ f x := fderivWithin_of_mem_nhds hk
    simp only [G, he, gradVec]

private lemma annulus_gradient_identity {u : Euc 2 → ℝ}
    {x : Euc 2} (hx : x ∈ polarSquare)
    (hu : DifferentiableAt ℝ u (annulusParam x)) :
    ((gradVec (u ∘ annulusParam) x 0) ^ 2 * annulusJ x ^ 2 +
      (gradVec (u ∘ annulusParam) x 1) ^ 2) / annulusJ x =
      annulusJ x * ‖gradVec u (annulusParam x)‖ ^ 2 := by
  let w := gradVec u (annulusParam x)
  let e := fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ)
  have hchain := fderiv_comp x hu (annulusParam_smooth.differentiable (by simp) x)
  have hcoord : ∀ i : Fin 2, gradVec (u ∘ annulusParam) x i =
      fderiv ℝ annulusParam x (e i) 0 * w 0 +
      fderiv ℝ annulusParam x (e i) 1 * w 1 := by
    intro i
    change fderiv ℝ (u ∘ annulusParam) x (e i) = _
    rw [hchain, ContinuousLinearMap.comp_apply, ← inner_grad]
    simp [PiLp.inner_apply, Fin.sum_univ_two, w, mul_comm]
  have hj : 0 < annulusJ x := by
    linarith [(annulusJ_bounds (Ioo_subset_Icc_self (hx 0))).1]
  rw [div_eq_iff hj.ne', hcoord 0, hcoord 1]
  change _ = annulusJ x * ‖w‖ ^ 2 * annulusJ x
  rw [plane_norm_sq, (annulus_columns x (e 0)).1, (annulus_columns x (e 0)).2,
    (annulus_columns x (e 1)).1, (annulus_columns x (e 1)).2]
  simp [e, Pi.single_apply]
  <;> linear_combination
    ((w 0) ^ 2 + (w 1) ^ 2) * annulusJ x ^ 2 *
      Real.sin_sq_add_cos_sq (2 * Real.pi * x 1)

private lemma annulus_pullback {u : Euc 2 → ℝ}
    (hu : ContDiffOn ℝ ∞ u (closedAnnulus 1 2)) :
    ContinuousOn (u ∘ annulusParam) polarClosedSquare ∧
    (∀ x ∈ polarSquare, DifferentiableAt ℝ (u ∘ annulusParam) x) ∧
    (∃ G : Euc 2 → Euc 2, ContinuousOn G polarClosedSquare ∧
      EqOn G (gradVec (u ∘ annulusParam)) polarSquare) ∧
    (∀ c : ℝ, (∫ z in closedAnnulus 1 2, (u z - c) ^ 2) ≤
      (4 * Real.pi) * ∫ x in polarSquare, (u (annulusParam x) - c) ^ 2) ∧
    (∫ x in polarSquare, ‖gradVec (u ∘ annulusParam) x‖ ^ 2) ≤
      100 * ∫ z in closedAnnulus 1 2, ‖gradVec u z‖ ^ 2 := by
  obtain ⟨hs, _, _, hk, _, hsub, _⟩ := polar_square_geometry
  have hf : ContDiffOn ℝ ∞ (u ∘ annulusParam) polarClosedSquare :=
    hu.comp annulusParam_smooth.contDiffOn annulusParam_maps
  have hd : ∀ x ∈ polarSquare, DifferentiableAt ℝ (u ∘ annulusParam) x := by
    intro x hx
    exact (hf.differentiableOn (by simp) x (hsub hx)).differentiableAt
      (mem_of_superset (polarSquare_open.mem_nhds hx) hsub)
  have hdu : ∀ x ∈ polarSquare, DifferentiableAt ℝ u (annulusParam x) := by
    intro x hx
    have hx0 := hx 0
    have hr := annulusParam_norm hx0.1.le
    have hn1 : 1 < ‖annulusParam x‖ := by linarith [hx0.1]
    have hn2 : ‖annulusParam x‖ < 2 := by linarith [hx0.2]
    have hn : closedAnnulus 1 2 ∈ 𝓝 (annulusParam x) := by
      have hmem : ∀ᶠ y in 𝓝 (annulusParam x), ‖y‖ ∈ Ioo (1 : ℝ) 2 :=
        continuous_norm.continuousAt.eventually (Ioo_mem_nhds hn1 hn2)
      filter_upwards [hmem] with y hy
      exact ⟨hy.1.le, hy.2.le⟩
    exact (hu.differentiableOn (by simp) _ (annulusParam_maps (hsub hx))).differentiableAt hn
  obtain ⟨G, hG, he⟩ := square_gradient_extension hf
  have hJc : Continuous annulusJ := by
    have h0 := (EuclideanSpace.proj 0 : Euc 2 →L[ℝ] ℝ).continuous
    exact continuous_const.mul (continuous_const.add h0)
  have hJpos : ∀ x ∈ polarClosedSquare, 0 < annulusJ x := by
    intro x hx
    linarith [(annulusJ_bounds (hx 0)).1]
  refine ⟨hf.continuousOn, hd, ⟨G, hG, he⟩, ?_, ?_⟩
  · intro c
    let W := fun x => (u (annulusParam x) - c) ^ 2
    have hW : ContinuousOn W polarClosedSquare :=
      (hf.continuousOn.sub continuousOn_const).pow 2
    have hiW : IntegrableOn W polarSquare volume :=
      (hW.integrableOn_compact hk).mono_set hsub
    have hiJW : IntegrableOn (fun x => annulusJ x * W x) polarSquare volume :=
      ((hJc.continuousOn.mul hW).integrableOn_compact hk).mono_set hsub
    rw [annulus_formula (fun z => (u z - c) ^ 2), ← integral_const_mul]
    apply setIntegral_mono_on hiJW (hiW.const_mul (4 * Real.pi)) hs
    intro x hx
    exact mul_le_mul_of_nonneg_right
      (annulusJ_bounds (hsub hx 0)).2 (sq_nonneg _)
  · let Q := fun x => ((G x 0) ^ 2 * annulusJ x ^ 2 + (G x 1) ^ 2) / annulusJ x
    have hGc : ∀ i : Fin 2, ContinuousOn (fun x => G x i) polarClosedSquare :=
      fun i => (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ).continuous.comp_continuousOn hG
    have hQ : ContinuousOn Q polarClosedSquare :=
      ((((hGc 0).pow 2).mul (hJc.continuousOn.pow 2)).add
        ((hGc 1).pow 2)).div hJc.continuousOn
          (fun x hx => (hJpos x hx).ne')
    have hiQ : IntegrableOn Q polarSquare volume :=
      (hQ.integrableOn_compact hk).mono_set hsub
    have hiG : IntegrableOn (fun x => ‖G x‖ ^ 2) polarSquare volume :=
      ((hG.norm.pow 2).integrableOn_compact hk).mono_set hsub
    have hQi : (∫ z in closedAnnulus 1 2, ‖gradVec u z‖ ^ 2) =
        ∫ x in polarSquare, Q x := by
      rw [annulus_formula (fun z => ‖gradVec u z‖ ^ 2)]
      apply setIntegral_congr_fun hs
      intro x hx
      unfold Q
      rw [he hx]
      exact (annulus_gradient_identity hx (hdu x hx)).symm
    have hGi : (∫ x in polarSquare, ‖gradVec (u ∘ annulusParam) x‖ ^ 2) =
        ∫ x in polarSquare, ‖G x‖ ^ 2 := by
      apply setIntegral_congr_fun hs
      intro x hx
      exact congrArg (fun w : Euc 2 => ‖w‖ ^ 2) (he hx).symm
    rw [hGi, hQi, ← integral_const_mul]
    apply setIntegral_mono_on hiG (hiQ.const_mul 100) hs
    intro x hx
    have hj := hJpos x (hsub hx)
    have hjb := annulusJ_bounds (hsub hx 0)
    have hj100 : annulusJ x ≤ 100 := by linarith [hjb.2, Real.pi_lt_four]
    have hj2 : 1 ≤ annulusJ x ^ 2 := by nlinarith [hjb.1]
    unfold Q
    rw [plane_norm_sq, ← mul_div_assoc, le_div_iff₀ hj]
    have ha := mul_le_mul_of_nonneg_left hj100
      (add_nonneg (sq_nonneg (G x 0)) (sq_nonneg (G x 1)))
    have hb := mul_le_mul_of_nonneg_left hj2 (sq_nonneg (G x 0))
    nlinarith

private lemma annulus_compact : IsCompact (closedAnnulus 1 2) := by
  apply (isCompact_closedBall (0 : Euc 2) 2).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro x hx
    simpa [Metric.mem_closedBall] using hx.2

private lemma annulus_mean_minimizes {u : Euc 2 → ℝ}
    (hu : ContDiffOn ℝ ∞ u (closedAnnulus 1 2))
    (hm : (∫ x in closedAnnulus 1 2, u x) = 0) (c : ℝ) :
    (∫ x in closedAnnulus 1 2, (u x) ^ 2) ≤
      ∫ x in closedAnnulus 1 2, (u x - c) ^ 2 := by
  have hi : IntegrableOn u (closedAnnulus 1 2) volume :=
    hu.continuousOn.integrableOn_compact annulus_compact
  have hi2 : IntegrableOn (fun x => (u x) ^ 2) (closedAnnulus 1 2) volume :=
    (hu.continuousOn.pow 2).integrableOn_compact annulus_compact
  have hic : IntegrableOn (fun _ : Euc 2 => c ^ 2) (closedAnnulus 1 2) volume :=
    continuousOn_const.integrableOn_compact annulus_compact
  have he : (fun x => (u x - c) ^ 2) =
      (fun x => ((u x) ^ 2 - 2 * c * u x) + c ^ 2) := by
    funext x
    ring
  have his : IntegrableOn (fun x => (u x) ^ 2 - 2 * c * u x)
      (closedAnnulus 1 2) volume := hi2.sub (hi.const_mul (2 * c))
  rw [he, integral_add his hic,
    integral_sub hi2 (hi.const_mul (2 * c)), integral_const_mul, hm, mul_zero,
    sub_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

/-- **Mean-zero Poincaré inequality on the fixed unit annulus `closedAnnulus 1 2 ⊆ ℝ²`**
(proved via polar coordinates `(r, θ) ∈ [1, 2] × [0, 2π]` and 1D FTC + Fubini). -/
theorem poincare_unit_annulus :
    ∃ C_ann : ℝ, 0 < C_ann ∧
    ∀ u : Euc 2 → ℝ, ContDiffOn ℝ ∞ u (closedAnnulus 1 2) →
      (∫ z in closedAnnulus 1 2, u z) = 0 →
      Real.sqrt (∫ z in closedAnnulus 1 2, (u z) ^ 2) ≤
        C_ann * Real.sqrt (∫ z in closedAnnulus 1 2, ‖gradVec u z‖ ^ 2) := by
  let C := 4 * Real.pi * (4 * ((4 : ℝ) ^ 2 * 2 ^ 2 * 100))
  have hC : 0 < C := by unfold C; positivity
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  intro u hu hm
  obtain ⟨hs, hv, hc, hk, hkc, hsub, hdiam⟩ := polar_square_geometry
  obtain ⟨hcont, hdiff, ⟨G, hG, he⟩, hval, hgrad⟩ := annulus_pullback hu
  let f := u ∘ annulusParam
  let c := (volume polarSquare).toReal⁻¹ * ∫ x in polarSquare, f x
  let v := fun x => f x - c
  have hif : IntegrableOn f polarSquare volume :=
    (hcont.integrableOn_compact hk).mono_set hsub
  have hic : IntegrableOn (fun _ : Euc 2 => c) polarSquare volume :=
    (continuousOn_const.integrableOn_compact hk).mono_set hsub
  have hvm : (∫ x in polarSquare, v x) = 0 := by
    unfold v
    rw [integral_sub hif hic, setIntegral_const, smul_eq_mul]
    unfold c
    rw [Measure.real, ← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul, sub_self]
  have hve : EqOn (gradVec v) (gradVec f) polarSquare := by
    intro x hx
    have hd : fderiv ℝ v x = fderiv ℝ f x := by
      exact ((hdiff x hx).hasFDerivAt.sub_const c).fderiv
    simp only [gradVec, hd]
  have hve' : EqOn G (gradVec v) polarSquare :=
    fun x hx => (he hx).trans (hve hx).symm
  have hpc := convex_poincare hs hv hc hk hkc hsub
    (show ContinuousOn v polarClosedSquare from hcont.sub continuousOn_const)
    (fun x hx => (hdiff x hx).sub_const c) hG hve' hvm
    (by norm_num : (0 : ℝ) ≤ 4) hdiam
  have hg : (∫ x in polarSquare, ‖gradVec v x‖ ^ 2) ≤
      100 * ∫ z in closedAnnulus 1 2, ‖gradVec u z‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) hgrad
    apply setIntegral_congr_fun hs
    intro x hx
    exact congrArg (fun w : Euc 2 => ‖w‖ ^ 2) (hve hx)
  have hfinal : (∫ z in closedAnnulus 1 2, (u z) ^ 2) ≤
      C * ∫ z in closedAnnulus 1 2, ‖gradVec u z‖ ^ 2 := by
    calc
      _ ≤ ∫ z in closedAnnulus 1 2, (u z - c) ^ 2 :=
        annulus_mean_minimizes hu hm c
      _ ≤ 4 * Real.pi * ∫ x in polarSquare, (v x) ^ 2 := hval c
      _ ≤ 4 * Real.pi *
          (4 * ((4 : ℝ) ^ 2 * 2 ^ 2 * ∫ x in polarSquare, ‖gradVec v x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hpc (by positivity)
      _ ≤ 4 * Real.pi *
          (4 * ((4 : ℝ) ^ 2 * 2 ^ 2 *
            (100 * ∫ z in closedAnnulus 1 2, ‖gradVec u z‖ ^ 2))) := by
        gcongr
      _ = _ := by unfold C; ring
  exact (Real.sqrt_le_sqrt hfinal).trans_eq (Real.sqrt_mul hC.le _)

end AlmostPeriodicLipschitzFailure
