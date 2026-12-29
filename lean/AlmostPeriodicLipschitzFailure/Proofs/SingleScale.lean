module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import AlmostPeriodicLipschitzFailure.Defs.Basic
public import AlmostPeriodicLipschitzFailure.Proofs.HexMedia
public import AlmostPeriodicLipschitzFailure.Proofs.IBPAndPoincare
public import AlmostPeriodicLipschitzFailure.Proofs.MaxPrinciple
public import AlmostPeriodicLipschitzFailure.Proofs.HomPert
public import AlmostPeriodicLipschitzFailure.Proofs.Modes
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.TangentCone.Real

@[expose] public section

open scoped ContDiff RealInnerProductSpace
open Filter MeasureTheory Set Topology

namespace AlmostPeriodicLipschitzFailure

/-!
# Proposition 6.1: Single-Scale Homogenization and Maximum-Principle Barrier
-/

private noncomputable def ssArg (x : Euc 2) : ℝ :=
  Complex.arg ⟨x 0, x 1⟩

private noncomputable def ssRay (θ : ℝ) : Euc 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, Real.sin θ]

private noncomputable def ssTan (θ : ℝ) : Euc 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-Real.sin θ, Real.cos θ]

private noncomputable def ssN (r : ℝ) (x : Euc 2) : Mat 2 :=
  zetaBump r (‖x‖ / 2) • radialMatVec x

private noncomputable def ssMac (hPDE : ClassicalEllipticPDE)
    (L : ℝ) (A : Euc 2 → Mat 2) (η r : ℝ) (x : Euc 2) : Mat 2 :=
  homMatrix hPDE L (fun z => A z + η • ssN r x)

private noncomputable def ssBar (hPDE : ClassicalEllipticPDE)
    (L : ℝ) (A : Euc 2 → Mat 2) (η θ : ℝ) : Mat 2 :=
  homMatrix hPDE L (fun z => A z + η • radialMat θ)

private noncomputable def ssRR (B : ℝ → Mat 2) (θ : ℝ) : ℝ :=
  inner ℝ (ssRay θ) ((Matrix.toEuclideanLin (B θ)) (ssRay θ))

private noncomputable def ssRT (B : ℝ → Mat 2) (θ : ℝ) : ℝ :=
  inner ℝ (ssRay θ) ((Matrix.toEuclideanLin (B θ)) (ssTan θ))

private noncomputable def ssTT (B : ℝ → Mat 2) (θ : ℝ) : ℝ :=
  inner ℝ (ssTan θ) ((Matrix.toEuclideanLin (B θ)) (ssTan θ))

private noncomputable def ssMode (α : ℝ) (ψ : ℝ → ℝ) (x : Euc 2) : ℝ :=
  ‖x‖ ^ α * ψ (ssArg x)

private noncomputable def ssPoly (x : Euc 2) : ℝ :=
  (‖x‖ ^ 2 - 1 / 64 + x 0 / 8) * x 0

private def ssDom (l h : ℝ) : Set (Euc 2) :=
  {x | l < ‖x‖ ∧ ‖x‖ < h ∧ 0 < x 0}

private def ssClosed (l h : ℝ) : Set (Euc 2) :=
  {x | l ≤ ‖x‖ ∧ ‖x‖ ≤ h ∧ 0 ≤ x 0}

private lemma ss_fin (i : Fin 2) : i = 0 ∨ i = 1 := by
  omega

private lemma ss_coord_smooth (i : Fin 2) :
    ContDiff ℝ ∞ (fun x : Euc 2 => x i) := by
  exact (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) i).contDiff

private lemma ss_coord_cont (i : Fin 2) :
    Continuous (fun x : Euc 2 => x i) :=
  (ss_coord_smooth i).continuous

private lemma ss_norm_sq (x : Euc 2) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma ss_xy (x : Euc 2) :
    ‖x‖ * Real.cos (ssArg x) = x 0 ∧
    ‖x‖ * Real.sin (ssArg x) = x 1 := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hn : ‖x‖ = ‖z‖ := by
    have he : ‖x‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [ss_norm_sq, Complex.sq_norm, Complex.normSq_apply]
      change x 0 ^ 2 + x 1 ^ 2 = x 0 * x 0 + x 1 * x 1
      ring
    nlinarith [norm_nonneg x, norm_nonneg z]
  change ‖x‖ * Real.cos z.arg = z.re ∧ ‖x‖ * Real.sin z.arg = z.im
  rw [hn]
  exact ⟨Complex.norm_mul_cos_arg z, Complex.norm_mul_sin_arg z⟩

private lemma ss_coord_le (x : Euc 2) : x 0 ≤ ‖x‖ := by
  calc
    x 0 = ‖x‖ * Real.cos (ssArg x) := (ss_xy x).1.symm
    _ ≤ ‖x‖ * 1 :=
      mul_le_mul_of_nonneg_left (Real.cos_le_one _) (norm_nonneg _)
    _ = ‖x‖ := mul_one _

private lemma ss_coord_ge (x : Euc 2) : -‖x‖ ≤ x 0 := by
  calc
    -‖x‖ = ‖x‖ * (-1) := by ring
    _ ≤ ‖x‖ * Real.cos (ssArg x) :=
      mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _) (norm_nonneg _)
    _ = x 0 := (ss_xy x).1

private lemma ss_arg_mem {x : Euc 2} (hx : x ≠ 0) (hx0 : 0 ≤ x 0) :
    ssArg x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hc : 0 ≤ Real.cos (ssArg x) := by
    by_contra! h
    have ht := mul_neg_of_pos_of_neg hn h
    rw [(ss_xy x).1] at ht
    exact (not_lt_of_ge hx0) ht
  apply abs_le.mp
  by_contra! h
  have ha : |ssArg x| ≤ Real.pi := by
    exact Complex.abs_arg_le_pi ⟨x 0, x 1⟩
  have hp := Real.pi_pos
  have ht := Real.strictAntiOn_cos
    (show Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi from
      ⟨by linarith, by linarith⟩)
    (show |ssArg x| ∈ Set.Icc (0 : ℝ) Real.pi from
      ⟨abs_nonneg _, ha⟩) h
  rw [Real.cos_abs, Real.cos_pi_div_two] at ht
  exact (not_lt_of_ge hc) ht

private lemma ss_ray_eq (x : Euc 2) :
    x = (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![‖x‖ * Real.cos (ssArg x), ‖x‖ * Real.sin (ssArg x)] := by
  rw [(ss_xy x).1, (ss_xy x).2]
  ext i
  rcases ss_fin i with rfl | rfl <;> rfl

private lemma ss_radial_arg {x : Euc 2} (hx : x ≠ 0) :
    radialMatVec x = radialMat (ssArg x) := by
  have h := radialMatVec_polar ‖x‖ (ssArg x) (norm_pos_iff.mpr hx)
  rw [← ss_ray_eq x] at h
  exact h

private lemma ss_ray_norm (θ : ℝ) : ‖ssRay θ‖ = 1 := by
  have h : ‖ssRay θ‖ ^ 2 = 1 := by
    rw [ss_norm_sq]
    change Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1
    linarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (ssRay θ)]

private lemma ss_ray_radial (θ : ℝ) :
    radialMat (ssArg (ssRay θ)) = radialMat θ := by
  have hn : ssRay θ ≠ 0 := by
    intro h
    have ht := ss_ray_norm θ
    rw [h, norm_zero] at ht
    norm_num at ht
  rw [← ss_radial_arg hn]
  simpa only [one_mul, ssRay] using
    (radialMatVec_polar 1 θ (by norm_num))

private lemma ss_half_radial (x : Euc 2) :
    radialMatVec ((1 / 2 : ℝ) • x) = radialMatVec x := by
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  have he : (1 / 2 : ℝ) • x =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![(‖x‖ / 2) * Real.cos (ssArg x),
          (‖x‖ / 2) * Real.sin (ssArg x)] := by
    ext i
    rcases ss_fin i with rfl | rfl
    · change 1 / 2 * x 0 = ‖x‖ / 2 * Real.cos (ssArg x)
      linarith [(ss_xy x).1]
    · change 1 / 2 * x 1 = ‖x‖ / 2 * Real.sin (ssArg x)
      linarith [(ss_xy x).2]
  rw [he, radialMatVec_polar _ _ (by positivity), ss_radial_arg hx]

private lemma ss_N_local {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 16)
    {x : Euc 2} (hx : ‖x‖ ≤ 1) :
    ssN r x = hexBump r ((1 / 2 : ℝ) • x) := by
  have hn : ‖(1 / 2 : ℝ) • x‖ = ‖x‖ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have hb := (hexBump_props hr hr').2.2.2.2.2.1
  rw [hb _ (by rw [hn]; linarith), hn, ss_half_radial]
  rfl

private lemma ss_N_zero {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 16)
    {x : Euc 2} (hx : 1 / 2 ≤ ‖x‖) : ssN r x = 0 := by
  unfold ssN
  rw [(zetaBump_props hr hr').2.2.2.1 _ (by linarith), zero_smul]

private lemma ss_N_props {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 16) :
    IsSmoothParamMat (ssN r) ∧
    (∀ x, (ssN r x).IsSymm) ∧
    (∀ x, matOpNorm (ssN r x) ≤ 1) := by
  obtain ⟨hs, hsym, _, _, hb, _, _⟩ := hexBump_props hr hr'
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < 1
    · have hscale : ContDiff ℝ ∞ (fun y : Euc 2 => (1 / 2 : ℝ) • y) :=
        (show ContDiff ℝ ∞ (fun _ : Euc 2 => (1 / 2 : ℝ)) from
          contDiff_const).smul
          (show ContDiff ℝ ∞ (fun y : Euc 2 => y) from contDiff_id)
      have hc : ContDiff ℝ ∞
          (fun y : Euc 2 => hexBump r ((1 / 2 : ℝ) • y) i j) :=
        (hs i j).comp hscale
      apply hc.contDiffAt.congr_of_eventuallyEq
      filter_upwards [continuous_norm.continuousAt.eventually
        (gt_mem_nhds hx)] with y hy
      exact congrArg (fun M : Mat 2 => M i j) (ss_N_local hr hr' hy.le)
    · have hx' : (1 / 2 : ℝ) < ‖x‖ := by linarith
      have hc : ContDiffAt ℝ ∞ (fun _ : Euc 2 => (0 : Mat 2) i j) x :=
        contDiffAt_const
      apply hc.congr_of_eventuallyEq
      filter_upwards [continuous_norm.continuousAt.eventually
        (lt_mem_nhds hx')] with y hy
      exact congrArg (fun M : Mat 2 => M i j) (ss_N_zero hr hr' hy.le)
  · intro x
    by_cases hx : ‖x‖ ≤ 1
    · rw [ss_N_local hr hr' hx]
      exact hsym _
    · rw [ss_N_zero hr hr' (by linarith)]
      simp [Matrix.IsSymm]
  · intro x
    by_cases hx : ‖x‖ ≤ 1
    · rw [ss_N_local hr hr' hx]
      exact hb _
    · rw [ss_N_zero hr hr' (by linarith)]
      simp [matOpNorm]

private lemma ss_mac_annulus (hPDE : ClassicalEllipticPDE)
    (L : ℝ) (A : Euc 2 → Mat 2) (η : ℝ)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 16)
    {x : Euc 2} (hl : 4 * r ≤ ‖x‖) (hh : ‖x‖ ≤ 1 / 4) :
    ssMac hPDE L A η r x = ssBar hPDE L A η (ssArg x) := by
  have hx : x ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖x‖)
  have hz := (zetaBump_props hr hr').2.2.2.2 (‖x‖ / 2)
    (by linarith) (by linarith)
  unfold ssMac ssN ssBar
  rw [hz, one_smul, ss_radial_arg hx]

private lemma ss_N_outer {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 64)
    {x : Euc 2} (hx : 1 / 16 ≤ ‖x‖) :
    ssN r x = ssN (1 / 64) x := by
  have h₁ : 2 ≤ ‖x‖ / 2 / r :=
    (le_div_iff₀ hr).mpr (by linarith)
  have h₂ : 2 ≤ ‖x‖ / 2 / (1 / 64) :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 64)).mpr (by linarith)
  unfold ssN zetaBump
  rw [zeta0_props.2.2.2 _ h₁, zeta0_props.2.2.2 _ h₂]

private lemma ss_poly_smooth : ContDiff ℝ ∞ ssPoly := by
  have he : ssPoly = fun x : Euc 2 =>
      (x 0 ^ 2 + x 1 ^ 2 - 1 / 64 + x 0 / 8) * x 0 := by
    funext x
    unfold ssPoly
    rw [ss_norm_sq]
  rw [he]
  exact ((((ss_coord_smooth 0).pow 2).add
    ((ss_coord_smooth 1).pow 2)).sub contDiff_const |>.add
      ((ss_coord_smooth 0).div_const 8)).mul (ss_coord_smooth 0)

private lemma ss_dom_open (l h : ℝ) : IsOpen (ssDom l h) := by
  exact (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const (ss_coord_cont 0)))

private lemma ss_dom_closure (l h : ℝ) :
    closure (ssDom l h) ⊆ ssClosed l h := by
  apply closure_minimal
  · intro x hx
    exact ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
  · exact (isClosed_le continuous_const continuous_norm).inter
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (ss_coord_cont 0)))

private lemma ss_dom_subset {l h : ℝ} (hh : h ≤ 1) :
    ssDom l h ⊆ Metric.ball (0 : Euc 2) 1 := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_lt_of_le hx.2.1 hh

private lemma ss_closed_subset {l h : ℝ} (hh : h ≤ 1) :
    ssClosed l h ⊆ Metric.closedBall (0 : Euc 2) 1 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_trans hx.2.1 hh

private lemma ss_dom_closed (l h : ℝ) : ssDom l h ⊆ ssClosed l h := by
  intro x hx
  exact ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩

private lemma ss_frontier {l h : ℝ} {x : Euc 2}
    (hx : x ∈ frontier (ssDom l h)) :
    x ∈ ssClosed l h ∧ (‖x‖ = l ∨ ‖x‖ = h ∨ x 0 = 0) := by
  have hc := ss_dom_closure l h hx.1
  refine ⟨hc, ?_⟩
  by_contra hn
  push Not at hn
  have ho : x ∈ ssDom l h :=
    ⟨lt_of_le_of_ne hc.1 (Ne.symm hn.1),
      lt_of_le_of_ne hc.2.1 hn.2.1,
      lt_of_le_of_ne hc.2.2 (Ne.symm hn.2.2)⟩
  exact hx.2 (by rw [(ss_dom_open l h).interior_eq]; exact ho)

private lemma ss_div_congr {A B : Euc 2 → Mat 2} {x : Euc 2}
    (he : A =ᶠ[𝓝 x] B) (u : Euc 2 → ℝ) :
    divVec (fluxVec A u) x = divVec (fluxVec B u) x := by
  unfold divVec
  apply Finset.sum_congr rfl
  intro i _
  have h : (fun y => fluxVec A u y i) =ᶠ[𝓝 x]
      (fun y => fluxVec B u y i) := by
    filter_upwards [he] with y hy
    simp only [fluxVec, hy]
  rw [h.fderiv_eq]

private lemma ss_flux_diff {A : Euc 2 → Mat 2} (hA : IsSmoothMat A)
    {u : Euc 2 → ℝ} {x : Euc 2} (hu : ContDiffAt ℝ 2 u x)
    (i : Fin 2) :
    DifferentiableAt ℝ (fun y => fluxVec A u y i) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (by norm_cast : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
      (by simp)
  have ht (j : Fin 2) :
      DifferentiableAt ℝ
        (fun y => A y i j * fderiv ℝ u y (EuclideanSpace.single j (1 : ℝ))) x :=
    ((hA i j).differentiable (by simp) x).mul
      (hd.clm_apply (differentiableAt_const (EuclideanSpace.single j (1 : ℝ))))
  change DifferentiableAt ℝ
    (fun y => ∑ j : Fin 2, A y i j *
      fderiv ℝ u y (EuclideanSpace.single j (1 : ℝ))) x
  simp only [Fin.sum_univ_two]
  exact (ht 0).add (ht 1)

private lemma ss_div_linear {A : Euc 2 → Mat 2} (hA : IsSmoothMat A)
    {Ω : Set (Euc 2)} (ho : IsOpen Ω)
    {f g : Euc 2 → ℝ} (hf : ContDiffOn ℝ 2 f Ω)
    (hg : ContDiffOn ℝ 2 g Ω) {x : Euc 2} (hx : x ∈ Ω)
    (a b : ℝ) :
    divVec (fluxVec A (fun y => a * f y - b - g y)) x =
      a * divVec (fluxVec A f) x - divVec (fluxVec A g) x := by
  have hgrad (y : Euc 2) (hy : y ∈ Ω) :
      gradVec (fun z => a * f z - b - g z) y =
        a • gradVec f y - gradVec g y := by
    have df := (hf.contDiffAt (ho.mem_nhds hy)).differentiableAt
      (by norm_num : (2 : ℕ∞ω) ≠ 0)
    have dg := (hg.contDiffAt (ho.mem_nhds hy)).differentiableAt
      (by norm_num : (2 : ℕ∞ω) ≠ 0)
    have hd : HasFDerivAt (fun z => a * f z - b - g z)
        (a • fderiv ℝ f y - fderiv ℝ g y) y :=
      ((df.hasFDerivAt.const_smul a).sub_const b).sub dg.hasFDerivAt
    ext j
    change fderiv ℝ (fun z => a * f z - b - g z) y
        (EuclideanSpace.single j (1 : ℝ)) =
      a * fderiv ℝ f y (EuclideanSpace.single j (1 : ℝ)) -
        fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))
    rw [hd.fderiv]
    rfl
  unfold divVec
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he :
      (fun y => fluxVec A (fun z => a * f z - b - g z) y i) =ᶠ[𝓝 x]
      (fun y => a * fluxVec A f y i - fluxVec A g y i) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    unfold fluxVec
    rw [hgrad y hy, map_sub, map_smul]
    rfl
  have df := ss_flux_diff hA (hf.contDiffAt (ho.mem_nhds hx)) i
  have dg := ss_flux_diff hA (hg.contDiffAt (ho.mem_nhds hx)) i
  have hd : HasFDerivAt
      (fun y => a * fluxVec A f y i - fluxVec A g y i)
      (a • fderiv ℝ (fun y => fluxVec A f y i) x -
        fderiv ℝ (fun y => fluxVec A g y i) x) x :=
    (df.hasFDerivAt.const_smul a).sub dg.hasFDerivAt
  rw [he.fderiv_eq, hd.fderiv]
  rfl

private lemma ss_compare {A : Euc 2 → Mat 2}
    (hA : IsSmoothMat A) (he : IsSymmElliptic A (1 / 2) 2)
    {v : Euc 2 → ℝ}
    (hv : ContDiffOn ℝ ∞ v (Metric.closedBall (0 : Euc 2) 1))
    (hsol : IsClassicalEllipticSol A (Metric.ball (0 : Euc 2) 1) v)
    {l h : ℝ} (hh : h ≤ 1)
    {f : Euc 2 → ℝ} (hf : ContDiffOn ℝ 2 f (ssClosed l h))
    {a b : ℝ} (ha : 0 ≤ a)
    (hsub : ∀ x ∈ ssDom l h, 0 ≤ divVec (fluxVec A f) x)
    (hbd : ∀ x ∈ ssClosed l h, ‖x‖ = l ∨ ‖x‖ = h ∨ x 0 = 0 →
      a * f x - b ≤ v x) :
    ∀ x ∈ ssDom l h, a * f x - b ≤ v x := by
  have ho := ss_dom_open l h
  have hb : Bornology.IsBounded (ssDom l h) :=
    Metric.isBounded_ball.subset (ss_dom_subset hh)
  have hf' := hf.mono (ss_dom_closed l h)
  have hv' : ContDiffOn ℝ 2 v (ssDom l h) :=
    (hsol.1.mono (ss_dom_subset hh)).of_le (by simp)
  have hc : ContDiffOn ℝ 2 (fun x => a * f x - b - v x) (ssDom l h) :=
    (((contDiffOn_const.mul hf').sub contDiffOn_const).sub hv')
  have hcont : ContinuousOn (fun x => a * f x - b - v x)
      (closure (ssDom l h)) :=
    ((continuousOn_const.mul
      (hf.continuousOn.mono (ss_dom_closure l h))).sub continuousOn_const).sub
        (hv.continuousOn.mono ((ss_dom_closure l h).trans (ss_closed_subset hh)))
  have hm := elliptic_weak_max_principle ho hb hA he hc hcont
    (M := 0) (by
      intro x hx
      rw [ss_div_linear hA ho hf' hv' hx a b,
        hsol.2 x (ss_dom_subset hh hx), sub_zero]
      exact mul_nonneg ha (hsub x hx)) (by
      intro x hx
      obtain ⟨hc', hb'⟩ := ss_frontier hx
      exact sub_nonpos.mpr (hbd x hc' hb'))
  intro x hx
  exact sub_nonpos.mp (hm x (subset_closure hx))

private lemma ss_flip_fixed (x : Euc 2) (hx : x 0 = 0) :
    (Matrix.toEuclideanLin (-reflS)) x = x := by
  ext i
  change (∑ j : Fin 2, (-reflS) i j * x j) = x i
  rcases ss_fin i with rfl | rfl <;>
    simp [Fin.sum_univ_two, reflS, hx]

private lemma ss_grad_zero :
    gradVec (fun _ : Euc 2 => (0 : ℝ)) = fun _ => 0 := by
  funext x
  ext i
  change fderiv ℝ (fun _ : Euc 2 => (0 : ℝ)) x
    (EuclideanSpace.single i (1 : ℝ)) = 0
  simp

private lemma ss_nonneg {A : Euc 2 → Mat 2}
    (hA : IsSmoothMat A) (he : IsSymmElliptic A (1 / 2) 2)
    (hs : ∀ y : Euc 2,
      (-reflS) * A ((Matrix.toEuclideanLin (-reflS).transpose) y) *
        (-reflS).transpose = A y)
    {v : Euc 2 → ℝ}
    (hv : ContDiffOn ℝ ∞ v (Metric.closedBall (0 : Euc 2) 1))
    (hsol : IsClassicalEllipticSol A (Metric.ball (0 : Euc 2) 1) v)
    (hbd : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, v x = x 0) :
    (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, x 0 = 0 → v x = 0) ∧
    (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, 0 ≤ x 0 → 0 ≤ v x) := by
  have hodd := (dirichlet_ball_odd_x1 (R := 1) (c := 1) (by norm_num)
    hA he hs hv hsol (by simpa only [one_mul] using hbd)).1
  have hz : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, x 0 = 0 → v x = 0 := by
    intro x hx hx0
    have ht := hodd x hx
    rw [ss_flip_fixed x hx0] at ht
    linarith
  refine ⟨hz, ?_⟩
  have hm := ss_compare hA he hv hsol (l := -1) (h := 1) le_rfl
    (f := fun _ => 0) contDiffOn_const (a := 1) (b := 0)
    (by norm_num) (by
      intro x _
      have hf0 : fluxVec A (fun _ => 0) = fun _ => 0 := by
        funext y
        unfold fluxVec
        rw [ss_grad_zero, map_zero]
      rw [hf0]
      simp [divVec]) (by
      intro x hx hb
      rcases hb with h | h | h
      · linarith [norm_nonneg x]
      · have hsp : x ∈ Metric.sphere (0 : Euc 2) 1 := by
          rw [Metric.mem_sphere, dist_zero_right]
          exact h
        rw [hbd x hsp]
        simpa using hx.2.2
      · rw [hz x (ss_closed_subset le_rfl hx) h]
        norm_num)
  intro x hx hx0
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rcases hx.eq_or_lt with h | h
  · have hsp : x ∈ Metric.sphere (0 : Euc 2) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact h
    rw [hbd x hsp]
    exact hx0
  · rcases hx0.eq_or_lt with h0 | h0
    · have hcl : x ∈ Metric.closedBall (0 : Euc 2) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hx
      exact le_of_eq (hz x hcl h0.symm).symm
    · simpa using hm x ⟨by linarith [norm_nonneg x], h, h0⟩

private lemma ss_refl_mem : IsD6Matrix reflS := by
  refine ⟨0, true, ?_⟩
  simp

private lemma ss_refl_ray (θ : ℝ) :
    (Matrix.toEuclideanLin reflS) (ssRay θ) = ssRay (-θ) := by
  ext i
  change (∑ j : Fin 2, reflS i j * ssRay θ j) = ssRay (-θ) i
  have h0 (t : ℝ) : ssRay t 0 = Real.cos t := rfl
  have h1 (t : ℝ) : ssRay t 1 = Real.sin t := rfl
  rcases ss_fin i with rfl | rfl <;>
    simp [Fin.sum_univ_two, reflS, h0, h1]

private lemma ss_bar_reflection (hPDE : ClassicalEllipticPDE)
    (L : ℝ) (A : Euc 2 → Mat 2) (s : ℝ)
    (hc : ∀ Q : Mat 2, IsD6Matrix Q → ∀ θ : ℝ,
      Q * ssBar hPDE L A s θ * Q.transpose =
        ssBar hPDE L A s (ssArg ((Matrix.toEuclideanLin Q) (ssRay θ)))) :
    ∀ θ, reflS * ssBar hPDE L A s θ * reflS.transpose =
      ssBar hPDE L A s (-θ) := by
  intro θ
  rw [hc reflS ss_refl_mem θ, ss_refl_ray]
  unfold ssBar
  rw [ss_ray_radial]

private lemma ss_radial_pi_sub (θ : ℝ) :
    radialMat (Real.pi - θ) = radialMat (-θ) := by
  have h : 2 * (Real.pi - θ) = 2 * (-θ) + 2 * Real.pi := by ring
  unfold radialMat
  rw [h, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma ss_mac_reflection (hPDE : ClassicalEllipticPDE)
    (L : ℝ) (A : Euc 2 → Mat 2)
    {η r : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8)
    (hr : 0 < r) (hr' : r < 1 / 16)
    (href : ∀ s : ℝ, |s| ≤ 1 / 8 → ∀ θ : ℝ,
      reflS * ssBar hPDE L A s θ * reflS.transpose = ssBar hPDE L A s (-θ)) :
    ∀ x : Euc 2,
      (-reflS) * ssMac hPDE L A η r
        ((Matrix.toEuclideanLin (-reflS).transpose) x) * (-reflS).transpose =
      ssMac hPDE L A η r x := by
  intro x
  let y := (Matrix.toEuclideanLin (-reflS).transpose) x
  have hy0 : y 0 = -x 0 := by
    change (∑ j : Fin 2, (-reflS).transpose 0 j * x j) = -x 0
    simp [Fin.sum_univ_two, reflS]
  have hy1 : y 1 = x 1 := by
    change (∑ j : Fin 2, (-reflS).transpose 1 j * x j) = x 1
    simp [Fin.sum_univ_two, reflS]
  have hyn : ‖y‖ = ‖x‖ := by
    have ht : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [ss_norm_sq y, ss_norm_sq x, hy0, hy1]
      ring
    nlinarith [norm_nonneg x, norm_nonneg y]
  let s := η * zetaBump r (‖x‖ / 2)
  obtain ⟨hz0, hz1⟩ := (zetaBump_props hr hr').2.1 (‖x‖ / 2)
  have hs : |s| ≤ 1 / 8 := by
    have hp : 0 ≤ s := mul_nonneg hη.le hz0
    rw [abs_of_nonneg hp]
    exact le_trans (mul_le_of_le_one_right hη.le hz1) hη'
  have hxbar : ssMac hPDE L A η r x = ssBar hPDE L A s (ssArg x) := by
    by_cases hx : x = 0
    · have hz := (zetaBump_props hr hr').2.2.1 (‖x‖ / 2)
        (by rw [hx, norm_zero]; linarith)
      simp [ssMac, ssN, ssBar, s, hz]
    · unfold ssMac ssN ssBar
      rw [ss_radial_arg hx, smul_smul]
  have hybar : ssMac hPDE L A η r y = ssBar hPDE L A s (-(ssArg x)) := by
    by_cases hx : x = 0
    · have hz := (zetaBump_props hr hr').2.2.1 (‖x‖ / 2)
        (by rw [hx, norm_zero]; linarith)
      simp [ssMac, ssN, ssBar, s, hyn, hz]
    · have hy : y = (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![‖x‖ * Real.cos (Real.pi - ssArg x),
            ‖x‖ * Real.sin (Real.pi - ssArg x)] := by
        ext i
        rcases ss_fin i with rfl | rfl
        · change y 0 = ‖x‖ * Real.cos (Real.pi - ssArg x)
          rw [hy0, Real.cos_pi_sub, mul_neg, (ss_xy x).1]
        · change y 1 = ‖x‖ * Real.sin (Real.pi - ssArg x)
          rw [hy1, Real.sin_pi_sub, (ss_xy x).2]
      have hm : radialMatVec y = radialMat (-(ssArg x)) := by
        rw [hy, radialMatVec_polar _ _ (norm_pos_iff.mpr hx), ss_radial_pi_sub]
      unfold ssMac ssN ssBar
      rw [hyn, hm, smul_smul]
  change (-reflS) * ssMac hPDE L A η r y * (-reflS).transpose =
    ssMac hPDE L A η r x
  rw [hybar, hxbar, Matrix.transpose_neg, neg_mul, neg_mul_neg,
    href s hs, neg_neg]

private def ssPolarBounds (B : ℝ → Mat 2) (a c η C : ℝ) : Prop :=
  ContDiff ℝ ∞ (ssRR B) ∧ ContDiff ℝ ∞ (ssRT B) ∧ ContDiff ℝ ∞ (ssTT B) ∧
  (∀ θ, ssRR B (θ + 2 * Real.pi) = ssRR B θ ∧
    ssRR B (-θ) = ssRR B θ ∧ ssRR B (Real.pi - θ) = ssRR B θ) ∧
  (∀ θ, ssTT B (θ + 2 * Real.pi) = ssTT B θ ∧
    ssTT B (-θ) = ssTT B θ ∧ ssTT B (Real.pi - θ) = ssTT B θ) ∧
  (∀ θ, ssRT B (θ + 2 * Real.pi) = ssRT B θ ∧
    ssRT B (-θ) = -(ssRT B θ) ∧ ssRT B (Real.pi - θ) = -(ssRT B θ)) ∧
  (∀ θ : ℝ,
    |ssRR B θ - (a + c * η)| + |deriv (ssRR B) θ| +
      |deriv (deriv (ssRR B)) θ| +
    |ssTT B θ - (a - c * η)| + |deriv (ssTT B) θ| +
      |deriv (deriv (ssTT B)) θ| +
    |ssRT B θ| + |deriv (ssRT B) θ| +
      |deriv (deriv (ssRT B)) θ| ≤ C * η ^ 2)

private lemma ss_inner_expand (u v : Euc 2) (M : Mat 2) :
    inner ℝ u ((Matrix.toEuclideanLin M) v) =
      u 0 * (v 0 * M 0 0 + v 1 * M 0 1) +
      u 1 * (v 0 * M 1 0 + v 1 * M 1 1) := by
  have hi (x y : ℝ) : inner ℝ x y = y * x := by
    first | rfl | exact mul_comm x y
  change (∑ i : Fin 2, inner ℝ (u i) (∑ j : Fin 2, M i j * v j)) = _
  simp only [Fin.sum_univ_two, hi]
  ring

private lemma ss_inner_bound (u v : Euc 2) :
    |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := by
  simpa only [Real.norm_eq_abs] using
    (norm_inner_le_norm (𝕜 := ℝ) u v)

private noncomputable def ssRot (B : ℝ → Mat 2)
    (f g h k : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t * (h t * B t 0 0 + k t * B t 0 1) +
  g t * (h t * B t 1 0 + k t * B t 1 1)

private def ssCtrl (f : ℝ → ℝ) (K : ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧
    ∀ t, |f t| + |deriv f t| + |deriv (deriv f) t| ≤ K

private def ssTrig (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧
    ∀ t, |f t| ≤ 1 ∧ |deriv f t| ≤ 1 ∧ |deriv (deriv f) t| ≤ 1

private lemma ss_deriv_diff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    DifferentiableAt ℝ (deriv f) x := by
  have hc : ContDiffAt ℝ ∞ f x := hf.contDiffAt
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hc.fderiv_right (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).differentiableAt
      (by simp)
  change DifferentiableAt ℝ (fun y => fderiv ℝ f y (1 : ℝ)) x
  exact hd.clm_apply (differentiableAt_const (1 : ℝ))

private lemma ss_ctrl_add {f g : ℝ → ℝ} {K H : ℝ}
    (hf : ssCtrl f K) (hg : ssCtrl g H) :
    ssCtrl (fun t => f t + g t) (K + H) := by
  have df := hf.1.differentiable (by simp)
  have dg := hg.1.differentiable (by simp)
  have d1 : deriv (fun t => f t + g t) =
      fun t => deriv f t + deriv g t := by
    funext t
    exact ((df t).hasDerivAt.add (dg t).hasDerivAt).deriv
  refine ⟨hf.1.add hg.1, ?_⟩
  intro t
  have d2 : deriv (fun y => deriv f y + deriv g y) t =
      deriv (deriv f) t + deriv (deriv g) t :=
    ((ss_deriv_diff hf.1 t).hasDerivAt.add
      (ss_deriv_diff hg.1 t).hasDerivAt).deriv
  rw [d1, d2]
  linarith only [hf.2 t, hg.2 t, abs_add_le (f t) (g t),
    abs_add_le (deriv f t) (deriv g t),
    abs_add_le (deriv (deriv f) t) (deriv (deriv g) t)]

private lemma ss_ctrl_mul {f g : ℝ → ℝ} {K : ℝ}
    (hf : ssTrig f) (hg : ssCtrl g K) :
    ssCtrl (fun t => f t * g t) (3 * K) := by
  have df := hf.1.differentiable (by simp)
  have dg := hg.1.differentiable (by simp)
  have d1 : deriv (fun t => f t * g t) =
      fun t => deriv f t * g t + f t * deriv g t := by
    funext t
    exact ((df t).hasDerivAt.mul (dg t).hasDerivAt).deriv
  refine ⟨hf.1.mul hg.1, ?_⟩
  intro t
  have d2 : deriv (fun y => deriv f y * g y + f y * deriv g y) t =
      (deriv (deriv f) t * g t + deriv f t * deriv g t) +
      (deriv f t * deriv g t + f t * deriv (deriv g) t) :=
    (((ss_deriv_diff hf.1 t).hasDerivAt.mul (dg t).hasDerivAt).add
      ((df t).hasDerivAt.mul (ss_deriv_diff hg.1 t).hasDerivAt)).deriv
  obtain ⟨h0, h1, h2⟩ := hf.2 t
  have hm (a b : ℝ) (ha : |a| ≤ 1) : |a * b| ≤ |b| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha
  have hb0 := hm _ (g t) h0
  have hb1 := (abs_add_le (deriv f t * g t) (f t * deriv g t)).trans
    (add_le_add (hm _ _ h1) (hm _ _ h0))
  have hb2 := (abs_add_le
    (deriv (deriv f) t * g t + deriv f t * deriv g t)
    (deriv f t * deriv g t + f t * deriv (deriv g) t)).trans
      (add_le_add
        ((abs_add_le _ _).trans (add_le_add (hm _ _ h2) (hm _ _ h1)))
        ((abs_add_le _ _).trans (add_le_add (hm _ _ h1) (hm _ _ h0))))
  rw [d1, d2]
  linarith only [hb0, hb1, hb2, hg.2 t, abs_nonneg (deriv (deriv g) t)]

private lemma ss_trig_bounds :
    ssTrig Real.cos ∧ ssTrig Real.sin ∧ ssTrig (fun t => -Real.sin t) := by
  have hs : deriv Real.sin = Real.cos := by
    funext t
    exact (Real.hasDerivAt_sin t).deriv
  have hc : deriv Real.cos = fun t => -Real.sin t := by
    funext t
    exact (Real.hasDerivAt_cos t).deriv
  have hn : deriv (fun t => -Real.sin t) = fun t => -Real.cos t := by
    funext t
    exact (Real.hasDerivAt_sin t).neg.deriv
  have hk : deriv (fun t => -Real.cos t) = Real.sin := by
    funext t
    exact (Real.hasDerivAt_cos t).neg.deriv.trans (neg_neg _)
  refine ⟨⟨Real.contDiff_cos, ?_⟩, ⟨Real.contDiff_sin, ?_⟩,
    ⟨Real.contDiff_sin.neg, ?_⟩⟩
  · intro t
    simp only [hc, hn, abs_neg]
    exact ⟨Real.abs_cos_le_one t, Real.abs_sin_le_one t, Real.abs_cos_le_one t⟩
  · intro t
    simp only [hs, hc, abs_neg]
    exact ⟨Real.abs_sin_le_one t, Real.abs_cos_le_one t, Real.abs_sin_le_one t⟩
  · intro t
    simp only [hn, hk, abs_neg]
    exact ⟨Real.abs_sin_le_one t, Real.abs_cos_le_one t, Real.abs_sin_le_one t⟩

private lemma ss_rot_bound {B : ℝ → Mat 2} {K : ℝ}
    (hB : ∀ i j, ssCtrl (fun t => B t i j) K)
    {f g h k : ℝ → ℝ}
    (hf : ssTrig f) (hg : ssTrig g) (hh : ssTrig h) (hk : ssTrig k) :
    ssCtrl (ssRot B f g h k) (36 * K) := by
  have hb := ss_ctrl_add
    (ss_ctrl_mul hf (ss_ctrl_add
      (ss_ctrl_mul hh (hB 0 0)) (ss_ctrl_mul hk (hB 0 1))))
    (ss_ctrl_mul hg (ss_ctrl_add
      (ss_ctrl_mul hh (hB 1 0)) (ss_ctrl_mul hk (hB 1 1))))
  refine ⟨hb.1, ?_⟩
  intro t
  exact (hb.2 t).trans (le_of_eq (by ring))

private lemma ss_ctrl_shift {f g : ℝ → ℝ} {K d : ℝ}
    (hg : ssCtrl g K) (he : f = fun t => g t + d) :
    ContDiff ℝ ∞ f ∧ ∀ t,
      |f t - d| + |deriv f t| + |deriv (deriv f) t| ≤ K := by
  subst f
  have hd : deriv (fun t => g t + d) = deriv g := by
    funext t
    exact ((hg.1.differentiable (by simp) t).hasDerivAt.add_const d).deriv
  refine ⟨hg.1.add contDiff_const, ?_⟩
  intro t
  rw [hd, add_sub_cancel_right]
  exact hg.2 t

private lemma ss_polar_estimates
    {C : ℝ} (hC : 0 < C)
    {B : ℝ → Mat 2} {a c η : ℝ}
    (hs : ∀ i j : Fin 2, ContDiff ℝ ∞ (fun θ => B θ i j))
    (hper : ∀ θ, B (θ + 2 * Real.pi) = B θ)
    (href : ∀ θ, reflS * B θ * reflS.transpose = B (-θ))
    (hpi : ∀ θ, B (Real.pi - θ) = B (-θ))
    (hrem : ∀ θ : ℝ, ∀ i j : Fin 2,
      let R : ℝ → ℝ := fun s => (B s - (a • 1 + (c * η) • radialMat s)) i j
      |R θ| + |deriv R θ| + |deriv (deriv R) θ| ≤ C * η ^ 2) :
    ssPolarBounds B a c η (200 * C) := by
  let R : ℝ → Mat 2 := fun t => B t - (a • 1 + (c * η) • radialMat t)
  have hrad (i j : Fin 2) :
      ContDiff ℝ ∞ (fun t => radialMat t i j) := by
    have h2 : ContDiff ℝ ∞ (fun t : ℝ => 2 * t) :=
      contDiff_const.mul contDiff_id
    rcases ss_fin i with rfl | rfl <;> rcases ss_fin j with rfl | rfl
    · exact Real.contDiff_cos.comp h2
    · exact Real.contDiff_sin.comp h2
    · exact Real.contDiff_sin.comp h2
    · exact (Real.contDiff_cos.comp h2).neg
  have hR (i j : Fin 2) :
      ssCtrl (fun t => R t i j) (C * η ^ 2) := by
    refine ⟨?_, fun t => hrem t i j⟩
    change ContDiff ℝ ∞ (fun t => B t i j -
      (a * (1 : Mat 2) i j + c * η * radialMat t i j))
    exact (hs i j).sub (contDiff_const.add (contDiff_const.mul (hrad i j)))
  have err : ssRR B = ssRot B Real.cos Real.sin Real.cos Real.sin := by
    funext t
    exact ss_inner_expand (ssRay t) (ssRay t) (B t)
  have ett : ssTT B = ssRot B (fun t => -Real.sin t) Real.cos
      (fun t => -Real.sin t) Real.cos := by
    funext t
    exact ss_inner_expand (ssTan t) (ssTan t) (B t)
  have ert : ssRT B = ssRot B Real.cos Real.sin
      (fun t => -Real.sin t) Real.cos := by
    funext t
    exact ss_inner_expand (ssRay t) (ssTan t) (B t)
  have drr : ssRR B = fun t =>
      ssRot R Real.cos Real.sin Real.cos Real.sin t + (a + c * η) := by
    rw [err]
    funext t
    have hh : (a + c * η * (2 * Real.cos t ^ 2 + 1)) *
        (Real.sin t ^ 2 + Real.cos t ^ 2) =
        (a + c * η * (2 * Real.cos t ^ 2 + 1)) * 1 := by
      rw [Real.sin_sq_add_cos_sq]
    simp [ssRot, R, radialMat, Matrix.one_apply,
      Real.cos_two_mul, Real.sin_two_mul]
    <;> linarith only [hh]
  have dtt : ssTT B = fun t =>
      ssRot R (fun u => -Real.sin u) Real.cos
        (fun u => -Real.sin u) Real.cos t + (a - c * η) := by
    rw [ett]
    funext t
    have hh : (a - c * η * (2 * Real.cos t ^ 2 + 1)) *
        (Real.sin t ^ 2 + Real.cos t ^ 2) =
        (a - c * η * (2 * Real.cos t ^ 2 + 1)) * 1 := by
      rw [Real.sin_sq_add_cos_sq]
    simp [ssRot, R, radialMat, Matrix.one_apply,
      Real.cos_two_mul, Real.sin_two_mul]
    <;> linarith only [hh]
  have drt : ssRT B = ssRot R Real.cos Real.sin
      (fun t => -Real.sin t) Real.cos := by
    rw [ert]
    funext t
    have hh : (2 * c * η * Real.sin t * Real.cos t) *
        (Real.sin t ^ 2 + Real.cos t ^ 2) =
        (2 * c * η * Real.sin t * Real.cos t) * 1 := by
      rw [Real.sin_sq_add_cos_sq]
    simp [ssRot, R, radialMat, Matrix.one_apply,
      Real.cos_two_mul, Real.sin_two_mul]
    <;> linarith only [hh]
  obtain ⟨hcos, hsin, hneg⟩ := ss_trig_bounds
  obtain ⟨srr, brr⟩ :=
    ss_ctrl_shift (ss_rot_bound hR hcos hsin hcos hsin) drr
  obtain ⟨stt, btt⟩ :=
    ss_ctrl_shift (ss_rot_bound hR hneg hcos hneg hcos) dtt
  have brt : ssCtrl (ssRT B) (36 * (C * η ^ 2)) := by
    rw [drt]
    exact ss_rot_bound hR hcos hsin hneg hcos
  refine ⟨srr, brt.1, stt, ?_, ?_, ?_, ?_⟩
  · intro θ
    rw [err]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [ssRot, hper, hpi, ← href, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two] <;>
      simp [reflS, Real.cos_pi_sub, Real.sin_pi_sub] <;> ring
  · intro θ
    rw [ett]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [ssRot, hper, hpi, ← href, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two] <;>
      simp [reflS, Real.cos_pi_sub, Real.sin_pi_sub] <;> ring
  · intro θ
    rw [ert]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [ssRot, hper, hpi, ← href, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two] <;>
      simp [reflS, Real.cos_pi_sub, Real.sin_pi_sub] <;> ring
  · intro θ
    linarith only [brr θ, btt θ, brt.2 θ, mul_nonneg hC.le (sq_nonneg η)]

private def ssMedium (L : ℝ) (B : Euc 2 → Mat 2) : Prop :=
  IsSmoothMat B ∧ IsHexPeriodic L B ∧ IsSymmElliptic B (1 / 2) 2

private lemma ss_quad_inner (M : Mat 2) (ξ : Euc 2) :
    quadForm M ξ = inner ℝ ξ ((Matrix.toEuclideanLin M) ξ) := by
  rw [ss_inner_expand]
  simp only [quadForm, Fin.sum_univ_two]
  ring

private lemma ss_quad_one (ξ : Euc 2) :
    quadForm (1 : Mat 2) ξ = ‖ξ‖ ^ 2 := by
  rw [ss_norm_sq]
  simp [quadForm, Fin.sum_univ_two, Matrix.one_apply]
  <;> ring

private lemma ss_quad_sub (M P : Mat 2) (ξ : Euc 2) :
    quadForm (M - P) ξ = quadForm M ξ - quadForm P ξ := by
  simp only [quadForm, Fin.sum_univ_two, Matrix.sub_apply]
  ring

private lemma ss_quad_bound (M : Mat 2) (ξ : Euc 2) :
    |quadForm M ξ| ≤ matOpNorm M * ‖ξ‖ ^ 2 := by
  rw [ss_quad_inner]
  have hb : ‖(Matrix.toEuclideanLin M) ξ‖ ≤ matOpNorm M * ‖ξ‖ :=
    (Matrix.toEuclideanLin M).toContinuousLinearMap.le_opNorm ξ
  calc
    |inner ℝ ξ ((Matrix.toEuclideanLin M) ξ)| ≤
        ‖ξ‖ * ‖(Matrix.toEuclideanLin M) ξ‖ := ss_inner_bound _ _
    _ ≤ ‖ξ‖ * (matOpNorm M * ‖ξ‖) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = matOpNorm M * ‖ξ‖ ^ 2 := by ring

private lemma ss_shift_medium {L : ℝ} {A : Euc 2 → Mat 2}
    (hs : IsSmoothMat A) (hp : IsHexPeriodic L A)
    (hsym : ∀ z, (A z).IsSymm) (hd : ∀ z, matOpNorm (A z - 1) ≤ 1 / 8)
    {P : Mat 2} (hps : P.IsSymm) (hpb : matOpNorm P ≤ 1)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) :
    ssMedium L (fun z => A z + η • P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    change ContDiff ℝ ∞ (fun z => A z i j + (η • P) i j)
    exact (hs i j).add contDiff_const
  · intro z n m
    exact congrArg (fun M : Mat 2 => M + η • P) (hp z n m)
  · intro z
    change (A z + η • P).transpose = A z + η • P
    rw [Matrix.transpose_add, Matrix.transpose_smul,
      show (A z).transpose = A z from hsym z,
      show P.transpose = P from hps]
  · intro z ξ
    have h1 := abs_le.mp ((ss_quad_bound (A z - 1) ξ).trans
      (mul_le_mul_of_nonneg_right (hd z) (sq_nonneg ‖ξ‖)))
    have h2 := abs_le.mp ((ss_quad_bound P ξ).trans
      (mul_le_mul_of_nonneg_right hpb (sq_nonneg ‖ξ‖)))
    have hh : quadForm (A z + η • P) ξ =
        ‖ξ‖ ^ 2 + quadForm (A z - 1) ξ + η * quadForm P ξ := by
      rw [ss_quad_sub, ss_quad_one]
      simp only [quadForm, Fin.sum_univ_two, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hh]
    have hl := mul_le_mul_of_nonneg_left h2.1 hη.le
    have hu := mul_le_mul_of_nonneg_left h2.2 hη.le
    have hb := mul_le_mul_of_nonneg_right hη' (sq_nonneg ‖ξ‖)
    constructor <;> linarith only [h1.1, h1.2, hl, hu, hb, sq_nonneg ‖ξ‖]

private lemma ss_hex_enclosure {L : ℝ} (hL : 0 < L) :
    hexCell L ⊆ Metric.closedBall (0 : Euc 2)
      (L * ‖vHex1‖ + L * ‖vHex2‖) := by
  let D := L * ‖vHex1‖ + L * ‖vHex2‖
  intro z hz
  obtain ⟨s, hs, t, ht, rfl⟩ := hz
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL.le hs.1)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hL.le hs.2.le) (norm_nonneg _)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL.le ht.1)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hL.le ht.2.le) (norm_nonneg _)

private lemma ss_hex_integrable_aux {E : Type*} [NormedAddCommGroup E]
    {L : ℝ} (hL : 0 < L) {f : Euc 2 → E} (hf : Continuous f) :
    IntegrableOn f (hexCell L) volume := by
  exact (hf.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Euc 2) (L * ‖vHex1‖ + L * ‖vHex2‖))).mono_set
      (ss_hex_enclosure hL)

private lemma ss_hex_integrable {L : ℝ} (hL : 0 < L)
    {f : Euc 2 → ℝ} (hf : Continuous f) :
    IntegrableOn f (hexCell L) volume :=
  ss_hex_integrable_aux hL hf

private lemma ss_cell_integrable {L : ℝ} (hL : 0 < L)
    {B : Euc 2 → Mat 2} (hs : IsSmoothMat B)
    {φ : Euc 2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (ξ : Euc 2) :
    IntegrableOn (fun z => quadForm (B z) (ξ + gradVec φ z))
      (hexCell L) volume := by
  have hg (i : Fin 2) :
      Continuous (fun z => (ξ + gradVec φ z) i) := by
    change Continuous (fun z => ξ i +
      fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)))
    apply continuous_const.add
    rw [continuous_iff_continuousAt]
    intro x
    have hc : ContDiffAt ℝ ∞ φ x := hφ.contDiffAt
    have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (hc.fderiv_right (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).differentiableAt
        (by simp)
    exact (hd.clm_apply
      (differentiableAt_const (EuclideanSpace.single i (1 : ℝ)))).continuousAt
  have ht (i j : Fin 2) :
      Continuous (fun z => B z i j * (ξ + gradVec φ z) i *
        (ξ + gradVec φ z) j) :=
    ((hs i j).continuous.mul (hg i)).mul (hg j)
  apply ss_hex_integrable hL
  simp only [quadForm, Fin.sum_univ_two]
  exact ((ht 0 0).add (ht 0 1)).add ((ht 1 0).add (ht 1 1))

private lemma ss_hom_order (hPDE : ClassicalEllipticPDE)
    {L : ℝ} (hL : 0 < L) {B D : Euc 2 → Mat 2}
    (hB : ssMedium L B) (hD : ssMedium L D)
    {t : ℝ} (hBD : ∀ z ξ, quadForm (B z) ξ ≤ t * quadForm (D z) ξ)
    (ξ : Euc 2) :
    quadForm (homMatrix hPDE L B) ξ ≤
      t * quadForm (homMatrix hPDE L D) ξ := by
  obtain ⟨φ, hφ, hpφ, _, heφ⟩ :=
    hPDE.periodic_cell_exists L hL B hB.1 hB.2.1 hB.2.2 ξ
  obtain ⟨ψ, hψ, hpψ, _, heψ⟩ :=
    hPDE.periodic_cell_exists L hL D hD.1 hD.2.1 hD.2.2 ξ
  have hvarB := (homMatrix_variational hPDE hL hB.1 hB.2.1 hB.2.2).2
    ξ φ hφ hpφ heφ
  have hvarD := (homMatrix_variational hPDE hL hD.1 hD.2.1 hD.2.2).2
    ξ ψ hψ hpψ heψ
  have hiB := ss_cell_integrable hL hB.1 hψ ξ
  have hiD := ss_cell_integrable hL hD.1 hψ ξ
  have hm : (∫ z in hexCell L, quadForm (B z) (ξ + gradVec ψ z)) ≤
      ∫ z in hexCell L, t * quadForm (D z) (ξ + gradVec ψ z) :=
    integral_mono hiB (hiD.const_mul t) (fun z => hBD z _)
  rw [integral_const_mul] at hm
  apply (hvarB.2 ψ hψ hpψ).trans
  rw [hvarD.1, mul_left_comm t]
  exact mul_le_mul_of_nonneg_left hm
    (inv_nonneg.mpr ENNReal.toReal_nonneg)

private lemma ss_hom_elliptic (hPDE : ClassicalEllipticPDE)
    {L : ℝ} (hL : 0 < L) {B : Euc 2 → Mat 2} (hB : ssMedium L B) :
    (homMatrix hPDE L B).IsSymm ∧
      ∀ ξ : Euc 2, (1 / 2 : ℝ) * ‖ξ‖ ^ 2 ≤ quadForm (homMatrix hPDE L B) ξ ∧
        quadForm (homMatrix hPDE L B) ξ ≤ 2 * ‖ξ‖ ^ 2 := by
  let I : Euc 2 → Mat 2 := fun _ => 1
  have hi : ssMedium L I := by
    refine ⟨fun _ _ => contDiff_const, fun _ _ _ => rfl, ?_, ?_⟩
    · intro z
      simp [I, Matrix.IsSymm]
    · intro z ξ
      change (1 / 2 : ℝ) * ‖ξ‖ ^ 2 ≤ quadForm (1 : Mat 2) ξ ∧
        quadForm (1 : Mat 2) ξ ≤ 2 * ‖ξ‖ ^ 2
      rw [ss_quad_one]
      constructor <;> linarith [sq_nonneg ‖ξ‖]
  refine ⟨(homMatrix_variational hPDE hL hB.1 hB.2.1 hB.2.2).1, ?_⟩
  intro ξ
  have hid : quadForm (homMatrix hPDE L I) ξ = ‖ξ‖ ^ 2 := by
    have ht := (homMatrix_variational hPDE hL hi.1 hi.2.1 hi.2.2).2
      ξ (fun _ => 0) contDiff_const (fun _ _ _ => rfl) (by
        intro z
        simp [ss_grad_zero, I, divVec])
    rw [ht.1]
    simp only [ss_grad_zero, add_zero, I, ss_quad_one, setIntegral_const,
      Measure.real, smul_eq_mul]
    have hvol : 0 < (volume (hexCell L)).toReal := by
      rw [volume_hexCell hL]
      positivity
    rw [← mul_assoc, inv_mul_cancel₀ hvol.ne', one_mul]
  have hl := ss_hom_order hPDE hL hi hB (t := 2) (by
    intro z u
    change quadForm (1 : Mat 2) u ≤ 2 * quadForm (B z) u
    rw [ss_quad_one]
    linarith [(hB.2.2.2 z u).1]) ξ
  have hu := ss_hom_order hPDE hL hB hi (t := 2) (by
    intro z u
    change quadForm (B z) u ≤ 2 * quadForm (1 : Mat 2) u
    rw [ss_quad_one]
    exact (hB.2.2.2 z u).2) ξ
  rw [hid] at hl hu
  exact ⟨by linarith, hu⟩

private lemma ss_hom_sensitivity (hPDE : ClassicalEllipticPDE)
    {L : ℝ} (hL : 0 < L) {B D : Euc 2 → Mat 2}
    (hB : ssMedium L B) (hD : ssMedium L D)
    {d : ℝ} (hd : 0 ≤ d) (hdiff : ∀ z, matOpNorm (B z - D z) ≤ d)
    (ξ : Euc 2) :
    |quadForm (homMatrix hPDE L B) ξ - quadForm (homMatrix hPDE L D) ξ| ≤
      4 * d * ‖ξ‖ ^ 2 := by
  have hq (z u : Euc 2) :
      |quadForm (B z) u - quadForm (D z) u| ≤ d * ‖u‖ ^ 2 := by
    rw [← ss_quad_sub]
    exact (ss_quad_bound _ _).trans
      (mul_le_mul_of_nonneg_right (hdiff z) (sq_nonneg _))
  have aux (P Q : Euc 2 → Mat 2) (hP : ssMedium L P) (hQ : ssMedium L Q)
      (hPQ : ∀ z u, quadForm (P z) u - quadForm (Q z) u ≤ d * ‖u‖ ^ 2) :
      quadForm (homMatrix hPDE L P) ξ - quadForm (homMatrix hPDE L Q) ξ ≤
        4 * d * ‖ξ‖ ^ 2 := by
    have ht := ss_hom_order hPDE hL hP hQ (t := 1 + 2 * d) (by
      intro z u
      have hb := mul_le_mul_of_nonneg_left (hQ.2.2.2 z u).1 hd
      linarith only [hb, hPQ z u]) ξ
    have hu := (ss_hom_elliptic hPDE hL hQ).2 ξ
    linarith only [ht, mul_le_mul_of_nonneg_left hu.2 hd]
  have h₁ := aux B D hB hD (fun z u => (abs_le.mp (hq z u)).2)
  have h₂ := aux D B hD hB (by
    intro z u
    linarith only [(abs_le.mp (hq z u)).1])
  exact abs_le.mpr ⟨by linarith, h₁⟩

private noncomputable def ssE (i : Fin 2) : Euc 2 :=
  EuclideanSpace.single i (1 : ℝ)

private lemma ss_E_norm (i : Fin 2) : ‖ssE i‖ = 1 := by
  simp [ssE]

private lemma ss_E_apply (i j : Fin 2) :
    ssE i j = if j = i then 1 else 0 := by
  rcases ss_fin i with rfl | rfl <;>
    rcases ss_fin j with rfl | rfl <;>
    simp [ssE] <;> rfl

private lemma ss_polarization (M : Mat 2) (hs : M.IsSymm) (i j : Fin 2) :
    4 * M i j =
      quadForm M (ssE i + ssE j) - quadForm M (ssE i - ssE j) := by
  have he : M 1 0 = M 0 1 :=
    congrArg (fun P : Mat 2 => P 0 1) (show M.transpose = M from hs)
  rcases ss_fin i with rfl | rfl <;> rcases ss_fin j with rfl | rfl <;>
    simp [quadForm, Fin.sum_univ_two, ss_E_apply, he] <;>
    ring

private lemma ss_hom_entry_bound (hPDE : ClassicalEllipticPDE)
    {L : ℝ} (hL : 0 < L) {B D : Euc 2 → Mat 2}
    (hB : ssMedium L B) (hD : ssMedium L D)
    {d : ℝ} (hd : 0 ≤ d) (hdiff : ∀ z, matOpNorm (B z - D z) ≤ d)
    (i j : Fin 2) :
    |homMatrix hPDE L B i j - homMatrix hPDE L D i j| ≤ 8 * d := by
  have hplus : ‖ssE i + ssE j‖ ≤ 2 := by
    apply (norm_add_le (ssE i) (ssE j)).trans
    rw [ss_E_norm, ss_E_norm]
    norm_num
  have hminus : ‖ssE i - ssE j‖ ≤ 2 := by
    apply (norm_sub_le (ssE i) (ssE j)).trans
    rw [ss_E_norm, ss_E_norm]
    norm_num
  have aux (u : Euc 2) (hu : ‖u‖ ≤ 2) :
      |quadForm (homMatrix hPDE L B) u - quadForm (homMatrix hPDE L D) u| ≤
        16 * d := by
    apply (ss_hom_sensitivity hPDE hL hB hD hd hdiff u).trans
    have hs : ‖u‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg u]
    linarith only [mul_le_mul_of_nonneg_left hs hd]
  have hp := abs_le.mp (aux _ hplus)
  have hm := abs_le.mp (aux _ hminus)
  have hb := ss_polarization _ (ss_hom_elliptic hPDE hL hB).1 i j
  have hc := ss_polarization _ (ss_hom_elliptic hPDE hL hD).1 i j
  apply abs_le.mpr
  constructor <;> linarith only [hp.1, hp.2, hm.1, hm.2, hb, hc]

private lemma ss_fderiv_smooth {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fderiv ℝ f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (hf.contDiffAt (x := x)).fderiv_right
    (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)

private lemma ss_grad_coord_smooth {f : Euc 2 → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (fun x => gradVec f x i) := by
  change ContDiff ℝ ∞ (fun x => fderiv ℝ f x (ssE i))
  exact (ss_fderiv_smooth hf).clm_apply contDiff_const

private lemma ss_cell_grad_smooth {χ : Euc 2 × Euc 2 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (i : Fin 2) :
    ContDiff ℝ ∞ (fun q : Euc 2 × Euc 2 =>
      gradVec (fun z => χ (q.1, z)) q.2 i) := by
  have he : (fun q : Euc 2 × Euc 2 =>
      gradVec (fun z => χ (q.1, z)) q.2 i) =
      fun q => fderiv ℝ χ q (0, ssE i) := by
    funext q
    have hd : HasFDerivAt (fun z : Euc 2 => (q.1, z))
        (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)) q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    have ht := (hχ.differentiable (by simp) (q.1, q.2)).hasFDerivAt.comp q.2 hd
    change fderiv ℝ (χ ∘ fun z => (q.1, z)) q.2 (ssE i) = _
    rw [ht.fderiv]
    rfl
  rw [he]
  exact (ss_fderiv_smooth hχ).clm_apply contDiff_const

private noncomputable def ssParamDeriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : Euc 2 × Euc 2 → E) (q : Euc 2 × Euc 2) :
    Euc 2 →L[ℝ] E :=
  (fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))

private lemma ss_param_deriv_smooth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Euc 2 × Euc 2 → E} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (ssParamDeriv H) := by
  exact (ss_fderiv_smooth hH).clm_comp contDiff_const

private lemma ss_integral_deriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L : ℝ} (hL : 0 < L)
    {H : Euc 2 × Euc 2 → E} (hH : ContDiff ℝ ∞ H) (x : Euc 2) :
    HasFDerivAt (fun p => ∫ z in hexCell L, H (p, z))
      (∫ z in hexCell L, ssParamDeriv H (x, z)) x := by
  let D := L * ‖vHex1‖ + L * ‖vHex2‖
  let S := Metric.closedBall (0 : Euc 2) D
  let U := Metric.closedBall x 1
  have hS : hexCell L ⊆ S := ss_hex_enclosure hL
  have hSc : IsCompact S := isCompact_closedBall _ _
  have hUc : IsCompact U := isCompact_closedBall _ _
  have hder := ss_param_deriv_smooth hH
  obtain ⟨K, hK⟩ := (hUc.prod hSc).exists_bound_of_continuousOn
    hder.continuous.continuousOn
  have hμ : volume (hexCell L) ≠ ⊤ :=
    ((measure_mono hS).trans_lt hSc.measure_lt_top).ne
  have hae : ∀ᵐ z ∂volume.restrict (hexCell L), z ∈ S :=
    (ae_restrict_mem hSc.measurableSet).filter_mono
      (ae_mono (Measure.restrict_mono hS le_rfl))
  have hc (p : Euc 2) : Continuous (fun z => H (p, z)) :=
    hH.continuous.comp (continuous_const.prodMk continuous_id)
  have hd (p : Euc 2) : Continuous (fun z => ssParamDeriv H (p, z)) :=
    hder.continuous.comp (continuous_const.prodMk continuous_id)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (hexCell L))
    (F := fun p z => H (p, z))
    (F' := fun p z => ssParamDeriv H (p, z))
    (bound := fun _ => K)
    (show U ∈ 𝓝 x from Metric.closedBall_mem_nhds x (by norm_num))
  · exact Eventually.of_forall fun p => (hc p).aestronglyMeasurable
  · exact ss_hex_integrable_aux hL (hc x)
  · exact (hd x).aestronglyMeasurable
  · filter_upwards [hae] with z hz
    intro p hp
    exact hK (p, z) ⟨hp, hz⟩
  · exact integrableOn_const hμ
  · filter_upwards with z
    intro p _
    have hi : HasFDerivAt (fun y : Euc 2 => (y, z))
        (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const z p)
    exact (hH.differentiable (by simp) (p, z)).hasFDerivAt.comp p hi

private lemma ss_integral_smooth_nat {L : ℝ} (hL : 0 < L) (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {H : Euc 2 × Euc 2 → E}, ContDiff ℝ ∞ H →
      ContDiff ℝ n (fun p => ∫ z in hexCell L, H (p, z)) := by
  induction n with
  | zero =>
    intro E _ _ _ H hH
    have hd : Differentiable ℝ (fun p => ∫ z in hexCell L, H (p, z)) :=
      fun p => (ss_integral_deriv hL hH p).differentiableAt
    simpa using hd.continuous
  | succ n ih =>
    intro E _ _ _ H hH
    have hd : Differentiable ℝ (fun p => ∫ z in hexCell L, H (p, z)) :=
      fun p => (ss_integral_deriv hL hH p).differentiableAt
    have he : fderiv ℝ (fun p => ∫ z in hexCell L, H (p, z)) =
        fun p => ∫ z in hexCell L, ssParamDeriv H (p, z) := by
      funext p
      exact (ss_integral_deriv hL hH p).fderiv
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨hd, ?_⟩
    rw [he]
    simpa using ih (ss_param_deriv_smooth hH)

private lemma ss_integral_smooth {L : ℝ} (hL : 0 < L)
    {H : Euc 2 × Euc 2 → ℝ} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fun p => ∫ z in hexCell L, H (p, z)) := by
  rw [contDiff_infty]
  intro n
  exact ss_integral_smooth_nat hL n hH

private lemma ss_hom_smooth (hPDE : ClassicalEllipticPDE)
    {L : ℝ} (hL : 0 < L)
    {A N : Euc 2 → Mat 2} {η : ℝ}
    (hs : IsSmoothMat A) (hn : IsSmoothParamMat N)
    (hB : ∀ p : Euc 2, ssMedium L (fun z => A z + η • N p))
    (hχ : ∀ ξ : Euc 2,
      ∃ χ : Euc 2 × Euc 2 → ℝ, ContDiff ℝ ∞ χ ∧
        ∀ p : Euc 2, IsHexPeriodic L (fun z => χ (p, z)) ∧
          (∫ z in hexCell L, χ (p, z)) = 0 ∧
          ∀ z : Euc 2, divVec (fun w => (Matrix.toEuclideanLin (A w + η • N p))
            (ξ + gradVec (fun u => χ (p, u)) w)) z = 0) :
    IsSmoothMat (fun p => homMatrix hPDE L (fun z => A z + η • N p)) := by
  let M := fun p => homMatrix hPDE L (fun z => A z + η • N p)
  have hq (ξ : Euc 2) : ContDiff ℝ ∞ (fun p => quadForm (M p) ξ) := by
    obtain ⟨χ, hc, hχp⟩ := hχ ξ
    let V : Euc 2 × Euc 2 → Euc 2 := fun q =>
      ξ + gradVec (fun z => χ (q.1, z)) q.2
    let H : Euc 2 × Euc 2 → ℝ := fun q =>
      quadForm (A q.2 + η • N q.1) (V q)
    have hv (i : Fin 2) : ContDiff ℝ ∞ (fun q => V q i) :=
      contDiff_const.add (ss_cell_grad_smooth hc i)
    have hm (i j : Fin 2) : ContDiff ℝ ∞
        (fun q : Euc 2 × Euc 2 => (A q.2 + η • N q.1) i j) := by
      change ContDiff ℝ ∞ (fun q : Euc 2 × Euc 2 =>
        A q.2 i j + η * N q.1 i j)
      exact ((hs i j).comp contDiff_snd).add
        (contDiff_const.mul ((hn i j).comp contDiff_fst))
    have ht (i j : Fin 2) : ContDiff ℝ ∞
        (fun q : Euc 2 × Euc 2 =>
          (A q.2 + η • N q.1) i j * V q i * V q j) :=
      ((hm i j).mul (hv i)).mul (hv j)
    have hH : ContDiff ℝ ∞ H := by
      simp only [H, quadForm, Fin.sum_univ_two]
      exact ((ht 0 0).add (ht 0 1)).add ((ht 1 0).add (ht 1 1))
    have he : (fun p => quadForm (M p) ξ) =
        fun p => (volume (hexCell L)).toReal⁻¹ *
          (∫ z in hexCell L, H (p, z)) := by
      funext p
      have hcp : ContDiff ℝ ∞ (fun z => χ (p, z)) :=
        hc.comp (contDiff_const.prodMk contDiff_id)
      exact ((homMatrix_variational hPDE hL (hB p).1 (hB p).2.1
        (hB p).2.2).2 ξ _ hcp (hχp p).1 (hχp p).2.2).1
    rw [he]
    exact contDiff_const.mul (ss_integral_smooth hL hH)
  intro i j
  have he : (fun p => M p i j) = fun p =>
      (quadForm (M p) (ssE i + ssE j) -
        quadForm (M p) (ssE i - ssE j)) / 4 := by
    funext p
    have ht := ss_polarization (M p) (ss_hom_elliptic hPDE hL (hB p)).1 i j
    linarith
  change ContDiff ℝ ∞ (fun p => M p i j)
  rw [he]
  exact ((hq _).sub (hq _)).div_const 4

private lemma ss_operator_lipschitz {N : Euc 2 → Mat 2}
    (hn : IsSmoothParamMat N) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Metric.closedBall (0 : Euc 2) 1,
      ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        matOpNorm (N y - N x) ≤ K * ‖y - x‖ := by
  let T : (Fin 2 → Fin 2 → ℝ) →ₗ[ℝ] (Euc 2 →L[ℝ] Euc 2) :=
    { toFun := fun M => (Matrix.toEuclideanLin (Matrix.of M)).toContinuousLinearMap
      map_add' := by
        intro M P
        ext x i
        change (∑ j : Fin 2, (M i j + P i j) * x j) =
          (∑ j : Fin 2, M i j * x j) + ∑ j : Fin 2, P i j * x j
        simp only [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c M
        ext x i
        change (∑ j : Fin 2, (c * M i j) * x j) =
          c * ∑ j : Fin 2, M i j * x j
        simp only [Finset.mul_sum, mul_assoc] }
  let F := fun x => T (fun i j => N x i j)
  have hs : ContDiff ℝ ∞ F := by
    have hN : ContDiff ℝ ∞ (fun x => fun i j => N x i j) :=
      contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => hn i j
    exact T.toContinuousLinearMap.contDiff.comp hN
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Euc 2) 1).exists_bound_of_continuousOn
    (ss_fderiv_smooth hs).continuous.continuousOn
  refine ⟨|K| + 1, by positivity, ?_⟩
  intro x hx y hy
  have hb : ∀ z ∈ Metric.closedBall (0 : Euc 2) 1,
      ‖fderiv ℝ F z‖ ≤ |K| + 1 := by
    intro z hz
    linarith [hK z hz, le_abs_self K]
  have ht := (convex_closedBall (0 : Euc 2) (1 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hs.differentiable (by simp) z) hb hx hy
  change ‖T (fun i j => N y i j) - T (fun i j => N x i j)‖ ≤ _ at ht
  rw [← map_sub] at ht
  exact ht

private lemma ss_mat_scale (c : ℝ) (P : Mat 2) :
    matOpNorm (c • P) = |c| * matOpNorm P := by
  have he : (Matrix.toEuclideanLin (c • P)).toContinuousLinearMap =
      c • (Matrix.toEuclideanLin P).toContinuousLinearMap := by
    ext x i
    change (∑ j : Fin 2, (c * P i j) * x j) =
      c * ∑ j : Fin 2, P i j * x j
    simp only [Finset.mul_sum, mul_assoc]
  unfold matOpNorm
  rw [he, norm_smul, Real.norm_eq_abs]

private lemma ss_mac_lipschitz (hPDE : ClassicalEllipticPDE)
    {L : ℝ} (hL : 0 < L) {A N : Euc 2 → Mat 2}
    {η K : ℝ} (hη : 0 < η) (hK : 0 < K)
    (hB : ∀ p : Euc 2, ssMedium L (fun z => A z + η • N p))
    (hN : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1,
      ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        matOpNorm (N y - N x) ≤ K * ‖y - x‖) :
    let M := fun p => homMatrix hPDE L (fun z => A z + η • N p)
    ∀ x ∈ Metric.closedBall (0 : Euc 2) 1,
      ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, ∀ i j : Fin 2,
        |M y i j - M x i j| ≤ (8 * K * η) * ‖y - x‖ := by
  intro M x hx y hy i j
  have hd (z : Euc 2) :
      matOpNorm ((A z + η • N y) - (A z + η • N x)) ≤ η * (K * ‖y - x‖) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, ss_mat_scale, abs_of_pos hη]
    exact mul_le_mul_of_nonneg_left (hN x hx y hy) hη.le
  exact (ss_hom_entry_bound hPDE hL (hB y) (hB x)
    (by positivity) hd i j).trans (le_of_eq (by ring))

private lemma ss_poly_laplacian (x : Euc 2) :
    fderiv ℝ (fun y => gradVec ssPoly y 0) x (ssE 0) +
      fderiv ℝ (fun y => gradVec ssPoly y 1) x (ssE 1) =
      8 * x 0 + 1 / 4 := by
  let P : Fin 2 → Euc 2 →L[ℝ] ℝ :=
    fun i => EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) i
  have hp (y : Euc 2) (i : Fin 2) :
      HasFDerivAt (fun z : Euc 2 => z i) (P i) y :=
    (P i).hasFDerivAt
  have pe (i j : Fin 2) : P i (ssE j) = if j = i then 1 else 0 := by
    change ssE j i = _
    by_cases h : i = j
    · subst j
      simp [ss_E_apply]
    · simp [ss_E_apply, h, Ne.symm h]
  have ep : ssPoly = fun y : Euc 2 =>
      (y 0 * y 0 + y 1 * y 1 - 1 / 64 + (1 / 8 : ℝ) * y 0) * y 0 := by
    funext y
    unfold ssPoly
    rw [ss_norm_sq]
    ring
  have hd := fun y : Euc 2 =>
    (((((hp y 0).mul (hp y 0)).add ((hp y 1).mul (hp y 1))).sub_const
      (1 / 64 : ℝ)).add ((hp y 0).const_smul (1 / 8 : ℝ))).mul (hp y 0)
  have h0 : (fun y => gradVec ssPoly y 0) =
      fun y : Euc 2 => 3 * (y 0 * y 0) + y 1 * y 1 - 1 / 64 + (1 / 4 : ℝ) * y 0 := by
    funext y
    change fderiv ℝ ssPoly y (ssE 0) = _
    rw [ep]
    refine (congrArg (fun T : Euc 2 →L[ℝ] ℝ => T (ssE 0))
      (hd y).fderiv).trans ?_
    simp [pe, smul_eq_mul] <;> ring
  have h1 : (fun y => gradVec ssPoly y 1) =
      fun y : Euc 2 => 2 * (y 0 * y 1) := by
    funext y
    change fderiv ℝ ssPoly y (ssE 1) = _
    rw [ep]
    refine (congrArg (fun T : Euc 2 →L[ℝ] ℝ => T (ssE 1))
      (hd y).fderiv).trans ?_
    simp [pe, smul_eq_mul] <;> ring
  have d0 := (((((hp x 0).mul (hp x 0)).const_smul (3 : ℝ)).add
    ((hp x 1).mul (hp x 1))).sub_const (1 / 64 : ℝ)).add
      ((hp x 0).const_smul (1 / 4 : ℝ))
  have d1 := ((hp x 0).mul (hp x 1)).const_smul (2 : ℝ)
  rw [h0, h1]
  refine (congrArg₂ (fun T U : Euc 2 →L[ℝ] ℝ =>
    T (ssE 0) + U (ssE 1)) d0.fderiv d1.fderiv).trans ?_
  simp [pe, smul_eq_mul] <;> ring

private lemma ss_poly_bounds :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, ∀ j : Fin 2,
      |gradVec ssPoly x j| ≤ D ∧
      ‖fderiv ℝ (fun y => gradVec ssPoly y j) x‖ ≤ D := by
  have aux (j : Fin 2) :
      ∃ D : ℝ, 0 < D ∧ ∀ x ∈ Metric.closedBall (0 : Euc 2) 1,
        |gradVec ssPoly x j| ≤ D ∧
        ‖fderiv ℝ (fun y => gradVec ssPoly y j) x‖ ≤ D := by
    have hs := ss_grad_coord_smooth ss_poly_smooth j
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Euc 2) 1).exists_bound_of_continuousOn
      hs.continuous.continuousOn
    obtain ⟨H, hH⟩ := (isCompact_closedBall (0 : Euc 2) 1).exists_bound_of_continuousOn
      (ss_fderiv_smooth hs).continuous.continuousOn
    refine ⟨|K| + |H| + 1, by positivity, ?_⟩
    intro x hx
    have hk := hK x hx
    rw [Real.norm_eq_abs] at hk
    constructor <;> linarith [hH x hx, le_abs_self K, le_abs_self H,
      abs_nonneg K, abs_nonneg H]
  obtain ⟨D, hD, hd⟩ := aux 0
  obtain ⟨E, hE, he⟩ := aux 1
  refine ⟨D + E, by positivity, ?_⟩
  intro x hx j
  rcases ss_fin j with rfl | rfl
  · exact ⟨by linarith [(hd x hx).1], by linarith [(hd x hx).2]⟩
  · exact ⟨by linarith [(he x hx).1], by linarith [(he x hx).2]⟩

private lemma ss_flux_row_deriv {M : Euc 2 → Mat 2} (hs : IsSmoothMat M)
    (x : Euc 2) (i : Fin 2) :
    fderiv ℝ (fun y => fluxVec M ssPoly y i) x (ssE i) =
      ∑ j : Fin 2,
        (M x i j * fderiv ℝ (fun y => gradVec ssPoly y j) x (ssE i) +
          fderiv ℝ (fun y => M y i j) x (ssE i) * gradVec ssPoly x j) := by
  have hd := fun j : Fin 2 =>
    ((hs i j).differentiable (by simp) x).hasFDerivAt.mul
      ((ss_grad_coord_smooth ss_poly_smooth j).differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (fun y =>
    ∑ j : Fin 2, M y i j * gradVec ssPoly y j) x (ssE i) = _
  simp only [Fin.sum_univ_two]
  refine (congrArg (fun T : Euc 2 →L[ℝ] ℝ => T (ssE i))
    ((hd 0).add (hd 1)).fderiv).trans ?_
  change
    (M x i 0 * fderiv ℝ (fun y => gradVec ssPoly y 0) x (ssE i) +
      gradVec ssPoly x 0 * fderiv ℝ (fun y => M y i 0) x (ssE i)) +
    (M x i 1 * fderiv ℝ (fun y => gradVec ssPoly y 1) x (ssE i) +
      gradVec ssPoly x 1 * fderiv ℝ (fun y => M y i 1) x (ssE i)) = _
  ring

private lemma ss_outer_estimate {M : Euc 2 → Mat 2}
    (hs : IsSmoothMat M) {a K D : ℝ}
    (ha : 7 / 8 ≤ a) (hzero : M 0 = a • (1 : Mat 2))
    (hK : 0 ≤ K) (hD : 0 < D) (hsmall : 8 * K * D ≤ 1 / 8)
    (hlip : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1,
      ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, ∀ i j : Fin 2,
        |M y i j - M x i j| ≤ K * ‖y - x‖)
    (hb : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, ∀ j : Fin 2,
      |gradVec ssPoly x j| ≤ D ∧
      ‖fderiv ℝ (fun y => gradVec ssPoly y j) x‖ ≤ D)
    (x : Euc 2) (hx : x ∈ ssDom (1 / 16) 1) :
    0 ≤ divVec (fluxVec M ssPoly) x := by
  have hx' : x ∈ Metric.ball (0 : Euc 2) 1 := ss_dom_subset le_rfl hx
  have hc := Metric.ball_subset_closedBall hx'
  have h0 : (0 : Euc 2) ∈ Metric.closedBall (0 : Euc 2) 1 :=
    Metric.mem_closedBall_self (by norm_num)
  have hm (i j : Fin 2) : |M x i j - (a • (1 : Mat 2)) i j| ≤ K := by
    have ht := hlip 0 h0 x hc i j
    rw [hzero, sub_zero] at ht
    exact ht.trans (mul_le_of_le_one_right hK hx.2.1.le)
  have hd (i j : Fin 2) :
      ‖fderiv ℝ (fun y => M y i j) x‖ ≤ K := by
    apply norm_fderiv_le_of_lip'
    all_goals
      first
      | exact hK
      | filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
        simpa only [Real.norm_eq_abs] using
          hlip x hc y (Metric.ball_subset_closedBall hy) i j
  have happ (T : Euc 2 →L[ℝ] ℝ) (i : Fin 2) :
      |T (ssE i)| ≤ ‖T‖ := by
    simpa only [ss_E_norm, mul_one, Real.norm_eq_abs] using T.le_opNorm (ssE i)
  have hterm (i j : Fin 2) :
      (a • (1 : Mat 2)) i j *
          fderiv ℝ (fun y => gradVec ssPoly y j) x (ssE i) - 2 * K * D ≤
        M x i j * fderiv ℝ (fun y => gradVec ssPoly y j) x (ssE i) +
          fderiv ℝ (fun y => M y i j) x (ssE i) * gradVec ssPoly x j := by
    have hg := (happ (fderiv ℝ (fun y => gradVec ssPoly y j) x) i).trans
      (hb x hc j).2
    have hdm := (happ (fderiv ℝ (fun y => M y i j) x) i).trans (hd i j)
    have h₁ := mul_le_mul (hm i j) hg (abs_nonneg _) hK
    have h₂ := mul_le_mul hdm (hb x hc j).1 (abs_nonneg _) hK
    rw [← abs_mul] at h₁ h₂
    linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).1]
  have hsum := add_le_add
    (add_le_add (hterm 0 0) (hterm 0 1))
    (add_le_add (hterm 1 0) (hterm 1 1))
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Fin.zero_ne_one, ne_eq, one_ne_zero, if_true, if_false,
    mul_one, mul_zero, zero_mul] at hsum
  have hlap := congrArg (fun z : ℝ => a * z) (ss_poly_laplacian x)
  have hax : 0 ≤ a * x 0 :=
    mul_nonneg (by linarith) hx.2.2.le
  unfold divVec
  change 0 ≤ ∑ i : Fin 2, fderiv ℝ (fun y => fluxVec M ssPoly y i) x (ssE i)
  simp only [Fin.sum_univ_two, ss_flux_row_deriv hs]
  linarith only [hsum, hlap, hax, ha, hsmall]

private lemma ss_outer_uniform (hPDE : ClassicalEllipticPDE) :
    ∃ t : ℝ, 0 < t ∧
    ∀ (L : ℝ), 0 < L →
    ∀ (A : Euc 2 → Mat 2), IsSmoothMat A → IsHexPeriodic L A →
      IsD6Invariant A → (∀ z, (A z).IsSymm) →
      (∀ z, matOpNorm (A z - 1) ≤ 1 / 8) →
    ∀ η : ℝ, 0 < η → η ≤ t → η ≤ 1 / 8 →
    ∀ x ∈ ssDom (1 / 16) 1,
      0 ≤ divVec (fluxVec (ssMac hPDE L A η (1 / 64)) ssPoly) x := by
  let N := ssN (1 / 64)
  obtain ⟨hn, hns, hnb⟩ := ss_N_props
    (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num)
  obtain ⟨K, hK, hlip⟩ := ss_operator_lipschitz hn
  obtain ⟨D, hD, hb⟩ := ss_poly_bounds
  refine ⟨1 / (512 * K * D), by positivity, ?_⟩
  intro L hL A hs hp hD6 hsym hd η hη hηt hη8
  have hB (p : Euc 2) : ssMedium L (fun z => A z + η • N p) :=
    ss_shift_medium hs hp hsym hd (hns p) (hnb p) hη hη8
  have hχ (ξ : Euc 2) :
      ∃ χ : Euc 2 × Euc 2 → ℝ, ContDiff ℝ ∞ χ ∧
        ∀ p : Euc 2, IsHexPeriodic L (fun z => χ (p, z)) ∧
          (∫ z in hexCell L, χ (p, z)) = 0 ∧
          ∀ z : Euc 2, divVec (fun w => (Matrix.toEuclideanLin (A w + η • N p))
            (ξ + gradVec (fun u => χ (p, u)) w)) z = 0 := by
    obtain ⟨φ, hφ, he⟩ :=
      hPDE.periodic_cell_param_smooth L hL A hs hp hsym hd 2 N hn hns hnb ξ
    have hi : η ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) :=
      ⟨by linarith, by linarith⟩
    refine ⟨fun q => φ (η, q), ?_, he η hi⟩
    have hc : ContDiff ℝ ∞ (fun q : Euc 2 × Euc 2 => (η, q)) :=
      contDiff_const.prodMk contDiff_id
    rw [← contDiffOn_univ]
    exact hφ.comp hc.contDiffOn (fun q _ => ⟨hi, Set.mem_univ _, Set.mem_univ _⟩)
  obtain ⟨_, _, hom⟩ := hom_perturbation_D6 hPDE
  obtain ⟨a, _, ha, _, ha0, _, _⟩ :=
    hom L hL A hs hp hD6 hsym (1 / 8) (by norm_num) le_rfl hd
  have hzero : ssMac hPDE L A η (1 / 64) 0 = a • (1 : Mat 2) := by
    have hz : ssN (1 / 64) 0 = 0 := by
      simp [ssN, radialMatVec]
    simpa only [ssMac, hz, smul_zero, add_zero] using ha0
  have hsmall : 8 * (8 * K * η) * D ≤ 1 / 8 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 512 * K * D)).mp hηt
    linarith
  have hMs : IsSmoothMat (ssMac hPDE L A η (1 / 64)) :=
    ss_hom_smooth hPDE hL hs hn hB hχ
  exact ss_outer_estimate hMs (by linarith [ha.1]) hzero
    (by positivity) hD hsmall
    (ss_mac_lipschitz hPDE hL hη hK hB hlip) hb

private lemma ss_outer_lower (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} {η r : ℝ}
    (hr : 0 < r) (hr' : r < 1 / 64)
    (hA : IsSmoothMat (ssMac hPDE L A η r))
    (he : IsSymmElliptic (ssMac hPDE L A η r) (1 / 2) 2)
    {v : Euc 2 → ℝ}
    (hv : ContDiffOn ℝ ∞ v (Metric.closedBall (0 : Euc 2) 1))
    (hsol : IsClassicalEllipticSol (ssMac hPDE L A η r)
      (Metric.ball (0 : Euc 2) 1) v)
    (hbd : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, v x = x 0)
    (hn : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, 0 ≤ x 0 → 0 ≤ v x)
    (hout : ∀ x ∈ ssDom (1 / 16) 1,
      0 ≤ divVec (fluxVec (ssMac hPDE L A η (1 / 64)) ssPoly) x) :
    ∀ x : Euc 2, ‖x‖ = 1 / 4 → 0 < x 0 →
      (5 / 512 : ℝ) * Real.cos (ssArg x) ≤ v x := by
  have hsub : ∀ x ∈ ssDom (1 / 16) 1,
      0 ≤ divVec (fluxVec (ssMac hPDE L A η r) ssPoly) x := by
    intro x hx
    have heq : ssMac hPDE L A η r =ᶠ[𝓝 x] ssMac hPDE L A η (1 / 64) := by
      filter_upwards [(ss_dom_open _ _).mem_nhds hx] with y hy
      unfold ssMac
      rw [ss_N_outer hr hr' hy.1.le]
    rw [ss_div_congr heq]
    exact hout x hx
  have hb : ∀ x ∈ ssClosed (1 / 16) 1,
      ‖x‖ = 1 / 16 ∨ ‖x‖ = 1 ∨ x 0 = 0 →
        (5 / 6 : ℝ) * ssPoly x - 0 ≤ v x := by
    intro x hx hx'
    have hpos := hn x (ss_closed_subset le_rfl hx) hx.2.2
    have hx0 := ss_coord_le x
    rcases hx' with h | h | h
    · have ht : ‖x‖ ^ 2 - 1 / 64 + x 0 / 8 ≤ 0 := by
        rw [h]
        linarith
      have hp := mul_nonpos_of_nonpos_of_nonneg ht hx.2.2
      unfold ssPoly
      linarith
    · have hsp : x ∈ Metric.sphere (0 : Euc 2) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        exact h
      rw [hbd x hsp]
      have ht : ‖x‖ ^ 2 - 1 / 64 + x 0 / 8 ≤ 6 / 5 := by
        rw [h]
        linarith
      have hp := mul_le_mul_of_nonneg_right ht hx.2.2
      unfold ssPoly
      linarith
    · simp only [ssPoly, h, mul_zero, sub_zero]
      exact hpos
  have hm := ss_compare hA he hv hsol (l := 1 / 16) (h := 1) le_rfl
    (ss_poly_smooth.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffOn
    (a := 5 / 6) (b := 0) (by norm_num) hsub hb
  intro x hx hx0
  have ht := hm x ⟨by linarith, by linarith, hx0⟩
  have hc := (ss_xy x).1
  unfold ssPoly at ht
  rw [hx] at ht hc
  nlinarith [sq_nonneg (x 0)]

private lemma ss_positive_mode
    {B : ℝ → Mat 2} {a c η C : ℝ}
    (hs : ∀ i j : Fin 2, ContDiff ℝ ∞ (fun θ => B θ i j))
    (hsym : ∀ θ, (B θ).IsSymm)
    (hper : ∀ θ, B (θ + 2 * Real.pi) = B θ)
    (m : ScaleInvariantModes (ssRR B) (ssRT B) (ssTT B) a c η C) :
    ContDiffOn ℝ 2 (ssMode m.α_pos m.ψ_pos) {x : Euc 2 | x ≠ 0} ∧
    ∀ x : Euc 2, x ≠ 0 →
      divVec (fluxVec (fun y => B (ssArg y)) (ssMode m.α_pos m.ψ_pos)) x = 0 := by
  exact polar_mode_is_elliptic_sol
    (Abar := B) (α := m.α_pos) (ψ := m.ψ_pos)
    (fun i j => (hs i j).of_le (by simp)) hper hsym
    (m.hψ_pos_smooth.of_le (by simp)) m.hψ_pos_oe.1 m.hQ_pos

private lemma ss_inner_lower (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} {η r : ℝ}
    (hr : 0 < r) (hr' : r < 1 / 64)
    (hA : IsSmoothMat (ssMac hPDE L A η r))
    (he : IsSymmElliptic (ssMac hPDE L A η r) (1 / 2) 2)
    {v : Euc 2 → ℝ}
    (hv : ContDiffOn ℝ ∞ v (Metric.closedBall (0 : Euc 2) 1))
    (hsol : IsClassicalEllipticSol (ssMac hPDE L A η r)
      (Metric.ball (0 : Euc 2) 1) v)
    (hn : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, 0 ≤ x 0 → 0 ≤ v x)
    (hout : ∀ x : Euc 2, ‖x‖ = 1 / 4 → 0 < x 0 →
      (5 / 512 : ℝ) * Real.cos (ssArg x) ≤ v x)
    {α : ℝ} (hα : 0 < α) {ψ : ℝ → ℝ}
    (hcmp : ∀ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      (3 / 4 : ℝ) * Real.cos θ ≤ ψ θ ∧ ψ θ ≤ (5 / 4 : ℝ) * Real.cos θ)
    (hm : ContDiffOn ℝ 2 (ssMode α ψ) {x : Euc 2 | x ≠ 0} ∧
      ∀ x : Euc 2, x ≠ 0 →
        divVec (fluxVec (fun y => ssBar hPDE L A η (ssArg y))
          (ssMode α ψ)) x = 0) :
    ∀ x ∈ ssDom (4 * r) (1 / 4),
      (1 / 128 : ℝ) * ssMode α ψ x - (5 / 512 : ℝ) * (4 * r) ^ α ≤ v x := by
  have hne : ssClosed (4 * r) (1 / 4) ⊆ {x : Euc 2 | x ≠ 0} := by
    intro x hx
    exact norm_pos_iff.mp (by linarith [hx.1] : 0 < ‖x‖)
  have hsub : ∀ x ∈ ssDom (4 * r) (1 / 4),
      0 ≤ divVec (fluxVec (ssMac hPDE L A η r) (ssMode α ψ)) x := by
    intro x hx
    have heq : ssMac hPDE L A η r =ᶠ[𝓝 x]
        (fun y => ssBar hPDE L A η (ssArg y)) := by
      filter_upwards [(ss_dom_open _ _).mem_nhds hx] with y hy
      exact ss_mac_annulus hPDE L A η hr (by linarith) hy.1.le hy.2.1.le
    rw [ss_div_congr heq, hm.2 x (hne (ss_dom_closed _ _ hx))]
  apply ss_compare hA he hv hsol (by norm_num : (1 / 4 : ℝ) ≤ 1)
    (hm.1.mono hne) (by norm_num : (0 : ℝ) ≤ 1 / 128) hsub
  intro x hx hb
  have hx' : x ≠ 0 := hne hx
  have hpos := hn x (ss_closed_subset (by norm_num) hx) hx.2.2
  have hψ := (hcmp _ (ss_arg_mem hx' hx.2.2)).2
  have hp : 0 ≤ (4 * r) ^ α := Real.rpow_nonneg (by positivity) _
  have hcos : 0 ≤ Real.cos (ssArg x) := by
    by_contra! h
    have ht := mul_neg_of_pos_of_neg (norm_pos_iff.mpr hx') h
    rw [(ss_xy x).1] at ht
    exact (not_lt_of_ge hx.2.2) ht
  unfold ssMode
  rcases hb with h | h | h
  · rw [h]
    have hψ' : ψ (ssArg x) ≤ 5 / 4 := by
      linarith [Real.cos_le_one (ssArg x)]
    have ht := mul_le_mul_of_nonneg_left hψ' hp
    linarith
  · by_cases hx0 : x 0 = 0
    · have hc : Real.cos (ssArg x) = 0 :=
        (mul_eq_zero.mp ((ss_xy x).1.trans hx0)).resolve_left
          (norm_ne_zero_iff.mpr hx')
      rw [hc] at hψ
      have ht := mul_nonpos_of_nonneg_of_nonpos
        (Real.rpow_nonneg (norm_nonneg x) α) (by linarith : ψ (ssArg x) ≤ 0)
      linarith
    · have ho := hout x h (lt_of_le_of_ne hx.2.2 (Ne.symm hx0))
      have hpow : ‖x‖ ^ α ≤ 1 :=
        Real.rpow_le_one (norm_nonneg x) (by linarith) hα.le
      have ht := mul_le_mul_of_nonneg_left hψ
        (Real.rpow_nonneg (norm_nonneg x) α)
      have hu := mul_le_mul_of_nonneg_right hpow
        (show (0 : ℝ) ≤ 5 / 4 * Real.cos (ssArg x) by positivity)
      linarith
  · have hc : Real.cos (ssArg x) = 0 :=
      (mul_eq_zero.mp ((ss_xy x).1.trans h)).resolve_left
        (norm_ne_zero_iff.mpr hx')
    rw [hc] at hψ
    have ht := mul_nonpos_of_nonneg_of_nonpos
      (Real.rpow_nonneg (norm_nonneg x) α) (by linarith : ψ (ssArg x) ≤ 0)
    linarith

private lemma ss_power_bound {α : ℝ} (hl : 4 / 5 ≤ α) (hu : α ≤ 1) :
    (32 : ℝ) ^ (1 - α) ≤ 2 := by
  have h32 : (32 : ℝ) = (2 : ℝ) ^ ((5 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    norm_num
  calc
    (32 : ℝ) ^ (1 - α) =
        ((2 : ℝ) ^ ((5 : ℕ) : ℝ)) ^ (1 - α) := by rw [← h32]
    _ = (2 : ℝ) ^ (((5 : ℕ) : ℝ) * (1 - α)) :=
      (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
    _ ≤ (2 : ℝ) ^ (1 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      norm_num
      linarith
    _ = 2 := Real.rpow_one _

private lemma ss_mode_pointwise {r α : ℝ} (hr : 0 < r)
    (hl : 4 / 5 ≤ α) (hu : α ≤ 1)
    {ψ : ℝ → ℝ}
    (hcmp : ∀ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      (3 / 4 : ℝ) * Real.cos θ ≤ ψ θ ∧ ψ θ ≤ (5 / 4 : ℝ) * Real.cos θ)
    {x : Euc 2} (hx0 : 16 * r ≤ x 0) (hx : ‖x‖ ≤ 32 * r) :
    (1 / 128 : ℝ) * r ^ α ≤
      (1 / 128 : ℝ) * ssMode α ψ x - (5 / 512 : ℝ) * (4 * r) ^ α := by
  have hn : 0 < ‖x‖ := by linarith [ss_coord_le x]
  have hne := norm_pos_iff.mp hn
  have hα : 0 ≤ 1 - α := by linarith
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr _
  have hd : ‖x‖ ^ (1 - α) ≤ 2 * r ^ (1 - α) := by
    calc
      ‖x‖ ^ (1 - α) ≤ (32 * r) ^ (1 - α) :=
        Real.rpow_le_rpow hn.le hx hα
      _ = (32 : ℝ) ^ (1 - α) * r ^ (1 - α) :=
        Real.mul_rpow (by norm_num) hr.le
      _ ≤ 2 * r ^ (1 - α) :=
        mul_le_mul_of_nonneg_right (ss_power_bound hl hu)
          (Real.rpow_nonneg hr.le _)
  have hmul (t : ℝ) (ht : 0 < t) : t ^ α * t ^ (1 - α) = t := by
    rw [← Real.rpow_add ht, show α + (1 - α) = 1 by ring, Real.rpow_one]
  have hmain : 8 * r ^ α ≤ ‖x‖ ^ α * Real.cos (ssArg x) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hn (1 - α))
    calc
      8 * r ^ α * ‖x‖ ^ (1 - α) ≤
          8 * r ^ α * (2 * r ^ (1 - α)) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 16 * r := by
        rw [mul_mul_mul_comm, hmul r hr]
        ring
      _ ≤ x 0 := hx0
      _ = ‖x‖ ^ α * Real.cos (ssArg x) * ‖x‖ ^ (1 - α) := by
        rw [mul_right_comm, hmul _ hn, (ss_xy x).1]
  have hsmall : (4 * r) ^ α ≤ 4 * r ^ α := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr.le]
    apply mul_le_mul_of_nonneg_right _ hrα.le
    calc
      (4 : ℝ) ^ α ≤ (4 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hu
      _ = 4 := Real.rpow_one _
  have hψ := (hcmp _ (ss_arg_mem hne (by linarith))).1
  have ht := mul_le_mul_of_nonneg_left hψ (Real.rpow_nonneg hn.le α)
  unfold ssMode
  linarith

private noncomputable def ssCenter (r : ℝ) : Euc 2 :=
  EuclideanSpace.single 0 (24 * r)

private lemma ss_small_ball {r : ℝ} (hr : 0 < r)
    {x : Euc 2} (hx : x ∈ Metric.ball (ssCenter r) (8 * r)) :
    16 * r ≤ x 0 ∧ ‖x‖ < 32 * r := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hc : ‖ssCenter r‖ = 24 * r := by
    simp [ssCenter, Real.norm_eq_abs, abs_of_pos hr, hr.le,
      abs_of_pos (show 0 < 24 * r by positivity)]
  have hc0 : ssCenter r 0 = 24 * r := by
    simp [ssCenter]
  have hcoord := ss_coord_ge (x - ssCenter r)
  change -‖x - ssCenter r‖ ≤ x 0 - ssCenter r 0 at hcoord
  have ht := norm_add_le (x - ssCenter r) (ssCenter r)
  rw [sub_add_cancel, hc] at ht
  rw [hc0] at hcoord
  constructor <;> linarith

private lemma ss_volume_ratio {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball (0 : Euc 2) (32 * r))).toReal =
      16 * (volume (Metric.ball (ssCenter r) (8 * r))).toReal := by
  have hv (x : Euc 2) (t : ℝ) (ht : 0 < t) :
      (volume (Metric.ball x t)).toReal =
        t ^ 2 * (volume (Metric.ball (0 : Euc 2) 1)).toReal := by
    rw [Measure.addHaar_ball]
    · simp [finrank_euclideanSpace, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal, ht.le, pow_nonneg ht.le]
    all_goals positivity
  rw [hv _ _ (by positivity), hv (ssCenter r) _ (by positivity)]
  ring

private lemma ss_average_lower {r α : ℝ} (hr : 0 < r) (hr' : r < 1 / 128)
    {v : Euc 2 → ℝ}
    (hv : ContDiffOn ℝ ∞ v (Metric.closedBall (0 : Euc 2) 1))
    (hlo : ∀ x ∈ Metric.ball (ssCenter r) (8 * r),
      (1 / 128 : ℝ) * r ^ α ≤ v x) :
    (2 : ℝ) ^ (-(9 : ℤ)) * r ^ α ≤
      Real.sqrt ((volume (Metric.ball (0 : Euc 2) (32 * r))).toReal⁻¹ *
        (∫ x in Metric.ball (0 : Euc 2) (32 * r), (v x) ^ 2)) := by
  let U := Metric.ball (0 : Euc 2) (32 * r)
  let V := Metric.ball (ssCenter r) (8 * r)
  have hsub : V ⊆ U := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    exact (ss_small_ball hr hx).2
  have hu : U ⊆ Metric.closedBall (0 : Euc 2) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    change x ∈ Metric.ball (0 : Euc 2) (32 * r) at hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    linarith
  have hi : IntegrableOn (fun x => (v x) ^ 2) U volume :=
    ((hv.continuousOn.pow 2).integrableOn_compact
      (isCompact_closedBall (0 : Euc 2) 1)).mono_set hu
  have hb : IntegrableOn (fun _ : Euc 2 => ((1 / 128 : ℝ) * r ^ α) ^ 2)
      V volume :=
    integrableOn_const measure_ball_lt_top.ne
  have h1 : (volume V).toReal * ((1 / 128 : ℝ) * r ^ α) ^ 2 ≤
      ∫ x in V, (v x) ^ 2 := by
    have ht := setIntegral_mono_on hb (hi.mono_set hsub)
      (show MeasurableSet V from measurableSet_ball) (by
        intro x hx
        exact pow_le_pow_left₀
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hr.le α)) (hlo x hx) 2)
    simpa only [setIntegral_const, Measure.real, smul_eq_mul] using ht
  have h2 : (∫ x in V, (v x) ^ 2) ≤ ∫ x in U, (v x) ^ 2 := by
    exact setIntegral_mono_set hi
      (ae_of_all _ (fun x => sq_nonneg (v x)))
      (ae_of_all _ (fun _ hx => hsub hx))
  have hopen : IsOpen U := Metric.isOpen_ball
  have hne : U.Nonempty :=
    ⟨0, Metric.mem_ball_self (by positivity : 0 < 32 * r)⟩
  have hvol : 0 < (volume U).toReal :=
    ENNReal.toReal_pos (hopen.measure_pos volume hne).ne'
      measure_ball_lt_top.ne
  have hratio : (volume U).toReal = 16 * (volume V).toReal :=
    ss_volume_ratio hr
  apply Real.le_sqrt_of_sq_le
  change ((2 : ℝ) ^ (-(9 : ℤ)) * r ^ α) ^ 2 ≤
    (volume U).toReal⁻¹ * (∫ x in U, (v x) ^ 2)
  rw [← div_eq_inv_mul, le_div_iff₀ hvol, hratio]
  calc
    ((2 : ℝ) ^ (-(9 : ℤ)) * r ^ α) ^ 2 * (16 * (volume V).toReal) =
        (volume V).toReal * ((1 / 128 : ℝ) * r ^ α) ^ 2 := by
      norm_num
      <;> ring
    _ ≤ _ := h1.trans h2

private lemma ss_barrier_average (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} {η r : ℝ}
    (hr : 0 < r) (hr' : r < 1 / 1024)
    (hA : IsSmoothMat (ssMac hPDE L A η r))
    (he : IsSymmElliptic (ssMac hPDE L A η r) (1 / 2) 2)
    (href : ∀ y : Euc 2,
      (-reflS) * ssMac hPDE L A η r ((Matrix.toEuclideanLin (-reflS).transpose) y) *
        (-reflS).transpose = ssMac hPDE L A η r y)
    {v : Euc 2 → ℝ}
    (hv : ContDiffOn ℝ ∞ v (Metric.closedBall (0 : Euc 2) 1))
    (hsol : IsClassicalEllipticSol (ssMac hPDE L A η r)
      (Metric.ball (0 : Euc 2) 1) v)
    (hbd : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, v x = x 0)
    (hout : ∀ x ∈ ssDom (1 / 16) 1,
      0 ≤ divVec (fluxVec (ssMac hPDE L A η (1 / 64)) ssPoly) x)
    {α : ℝ} (hl : 4 / 5 ≤ α) (hu : α ≤ 1) {ψ : ℝ → ℝ}
    (hcmp : ∀ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      (3 / 4 : ℝ) * Real.cos θ ≤ ψ θ ∧ ψ θ ≤ (5 / 4 : ℝ) * Real.cos θ)
    (hm : ContDiffOn ℝ 2 (ssMode α ψ) {x : Euc 2 | x ≠ 0} ∧
      ∀ x : Euc 2, x ≠ 0 →
        divVec (fluxVec (fun y => ssBar hPDE L A η (ssArg y))
          (ssMode α ψ)) x = 0) :
    (2 : ℝ) ^ (-(9 : ℤ)) * r ^ α ≤
      Real.sqrt ((volume (Metric.ball (0 : Euc 2) (32 * r))).toReal⁻¹ *
        (∫ x in Metric.ball (0 : Euc 2) (32 * r), (v x) ^ 2)) := by
  have hn := (ss_nonneg hA he href hv hsol hbd).2
  have ho := ss_outer_lower hPDE hr (by linarith) hA he hv hsol hbd hn hout
  have hi := ss_inner_lower hPDE hr (by linarith) hA he hv hsol hn ho
    (by linarith : 0 < α) hcmp hm
  apply ss_average_lower hr (by linarith) hv
  intro x hx
  obtain ⟨hx0, hxn⟩ := ss_small_ball hr hx
  have hd : x ∈ ssDom (4 * r) (1 / 4) :=
    ⟨by linarith [ss_coord_le x], by linarith, by linarith⟩
  exact (ss_mode_pointwise hr hl hu hcmp hx0 hxn.le).trans (hi x hd)

private lemma ss_cell_family (hPDE : ClassicalEllipticPDE)
    {L : ℝ} (hL : 0 < L)
    {A : Euc 2 → Mat 2} (hs : IsSmoothMat A) (hp : IsHexPeriodic L A)
    (hsym : ∀ z, (A z).IsSymm) (hd : ∀ z, matOpNorm (A z - 1) ≤ 1 / 8)
    {N : Euc 2 → Mat 2} (hn : IsSmoothParamMat N)
    (hns : ∀ p, (N p).IsSymm) (hnb : ∀ p, matOpNorm (N p) ≤ 1)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8)
    (ξ : Euc 2) :
    ∃ χ : Euc 2 × Euc 2 → ℝ, ContDiff ℝ ∞ χ ∧
      ∀ p : Euc 2, IsHexPeriodic L (fun z => χ (p, z)) ∧
        (∫ z in hexCell L, χ (p, z)) = 0 ∧
        ∀ z : Euc 2, divVec (fun w => (Matrix.toEuclideanLin (A w + η • N p))
          (ξ + gradVec (fun u => χ (p, u)) w)) z = 0 := by
  obtain ⟨φ, hφ, he⟩ :=
    hPDE.periodic_cell_param_smooth L hL A hs hp hsym hd 2 N hn hns hnb ξ
  have hi : η ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) :=
    ⟨by linarith, by linarith⟩
  refine ⟨fun q => φ (η, q), ?_, he η hi⟩
  have hc : ContDiff ℝ ∞ (fun q : Euc 2 × Euc 2 => (η, q)) :=
    contDiff_const.prodMk contDiff_id
  rw [← contDiffOn_univ]
  exact hφ.comp hc.contDiffOn (fun q _ => ⟨hi, Set.mem_univ _, Set.mem_univ _⟩)

private noncomputable def ssResidual (A : Euc 2 → Mat 2)
    (w p : Euc 2 → ℝ) (F : Euc 2 → Euc 2) (x : Euc 2) : ℝ :=
  (p x) ^ 2 + ‖fluxVec A w x - F x‖ ^ 2

private lemma ss_residual_nonneg (A : Euc 2 → Mat 2)
    (w p : Euc 2 → ℝ) (F : Euc 2 → Euc 2) (x : Euc 2) :
    0 ≤ ssResidual A w p F x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma ss_energy_pointwise (A : Euc 2 → Mat 2)
    (w p : Euc 2 → ℝ) (F : Euc 2 → Euc 2) (x : Euc 2)
    (he : (1 / 2 : ℝ) * ‖gradVec w x‖ ^ 2 ≤
      inner ℝ (fluxVec A w x) (gradVec w x)) :
    ‖gradVec w x‖ ^ 2 ≤
      4 * (inner ℝ (F x) (gradVec w x) + ssResidual A w p F x) := by
  have h := (abs_le.mp (ss_inner_bound
    (fluxVec A w x - F x) (gradVec w x))).2
  rw [inner_sub_left] at h
  have ht := sq_nonneg (‖gradVec w x‖ - 2 * ‖fluxVec A w x - F x‖)
  unfold ssResidual
  nlinarith [sq_nonneg (p x)]

private lemma ss_energy_estimate
    {A : Euc 2 → Mat 2} {u v p : Euc 2 → ℝ} {F : Euc 2 → Euc 2}
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (hu : ContDiffOn ℝ ∞ u (Metric.closedBall (0 : Euc 2) 1))
    (hv : ContDiffOn ℝ ∞ v (Metric.closedBall (0 : Euc 2) 1))
    (hp : ContDiffOn ℝ ∞ p (Metric.closedBall (0 : Euc 2) 1))
    (hbd : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, u x - (v x + p x) = 0)
    (hF : ContDiffOn ℝ ∞ F (Metric.closedBall (0 : Euc 2) 1))
    (hdiv : ∀ x ∈ Metric.ball (0 : Euc 2) 1, divVec F x = 0)
    (he : ∀ x ∈ Metric.ball (0 : Euc 2) 1,
      (1 / 2 : ℝ) * ‖gradVec (fun y => u y - (v y + p y)) x‖ ^ 2 ≤
        inner ℝ (fluxVec A (fun y => u y - (v y + p y)) x)
          (gradVec (fun y => u y - (v y + p y)) x))
    (hi : IntegrableOn (fun x =>
      inner ℝ (F x) (gradVec (fun y => u y - (v y + p y)) x))
      (Metric.ball (0 : Euc 2) 1) volume)
    (hres : IntegrableOn (ssResidual A (fun y => u y - (v y + p y)) p F)
      (Metric.ball (0 : Euc 2) 1) volume)
    (hbound : (∫ x in Metric.ball (0 : Euc 2) 1,
      ssResidual A (fun y => u y - (v y + p y)) p F x) ≤ K ^ 2 * ε) :
    ballL2Norm 1 (fun x => u x - v x) ≤ (6 * K) * Real.sqrt ε := by
  let U := Metric.ball (0 : Euc 2) 1
  let w : Euc 2 → ℝ := fun y => u y - (v y + p y)
  let T := ssResidual A w p F
  let G : Euc 2 → ℝ := fun x => inner ℝ (F x) (gradVec w x)
  have hw : ContDiffOn ℝ ∞ w (Metric.closedBall (0 : Euc 2) 1) :=
    hu.sub (hv.add hp)
  have hwbd : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, w x = 0 := hbd
  have hT : IntegrableOn T U volume := hres
  have hG : IntegrableOn G U volume := hi
  have hT0 : 0 ≤ ∫ x in U, T x :=
    integral_nonneg (fun x => ss_residual_nonneg A w p F x)
  have hTb : (∫ x in U, T x) ≤ K ^ 2 * ε := hbound
  have hG0 : (∫ x in U, G x) = 0 := by
    have hibp := ibp_ball2 (R := 1) (by norm_num) hF hw hwbd
    have hz : (∫ x in U, divVec F x * w x) = 0 := by
      have ht : Set.EqOn (fun x => divVec F x * w x) (fun _ => (0 : ℝ)) U := by
        intro x hx
        simp only [hdiv x hx, zero_mul]
      rw [setIntegral_congr_fun (show MeasurableSet U from measurableSet_ball) ht]
      simp
    change (∫ x in U, divVec F x * w x) = -(∫ x in U, G x) at hibp
    linarith
  have hgrad : (∫ x in U, ‖gradVec w x‖ ^ 2) ≤ 4 * (∫ x in U, T x) := by
    by_cases hg : IntegrableOn (fun x => ‖gradVec w x‖ ^ 2) U volume
    · calc
        (∫ x in U, ‖gradVec w x‖ ^ 2) ≤
            ∫ x in U, 4 * (G x + T x) := by
          apply setIntegral_mono_on hg ((hG.add hT).const_mul 4)
            (show MeasurableSet U from measurableSet_ball)
          intro x hx
          exact ss_energy_pointwise A w p F x (he x hx)
        _ = 4 * (∫ x in U, T x) := by
          rw [integral_const_mul, integral_add hG hT, hG0, zero_add]
    · rw [integral_undef hg]
      positivity
  have hw2 : (∫ x in U, (w x) ^ 2) ≤ 16 * (∫ x in U, T x) := by
    have hpoin := poincare_ball2_zero_bdry hw hwbd
    unfold ballL2Norm ballL2GradNorm at hpoin
    have ht := pow_le_pow_left₀ (Real.sqrt_nonneg _) hpoin 2
    have h₁ : 0 ≤ ∫ x in U, (w x) ^ 2 :=
      integral_nonneg (fun x => sq_nonneg _)
    have h₂ : 0 ≤ ∫ x in U, ‖gradVec w x‖ ^ 2 :=
      integral_nonneg (fun x => sq_nonneg _)
    change (Real.sqrt (∫ x in U, (w x) ^ 2)) ^ 2 ≤
      (2 * Real.sqrt (∫ x in U, ‖gradVec w x‖ ^ 2)) ^ 2 at ht
    rw [Real.sq_sqrt h₁, mul_pow, Real.sq_sqrt h₂] at ht
    linarith
  have hwint : IntegrableOn (fun x => (w x) ^ 2) U volume :=
    ((hw.continuousOn.pow 2).integrableOn_compact
      (isCompact_closedBall (0 : Euc 2) 1)).mono_set Metric.ball_subset_closedBall
  have huv : IntegrableOn (fun x => (u x - v x) ^ 2) U volume :=
    (((hu.continuousOn.sub hv.continuousOn).pow 2).integrableOn_compact
      (isCompact_closedBall (0 : Euc 2) 1)).mono_set Metric.ball_subset_closedBall
  have htotal : (∫ x in U, (u x - v x) ^ 2) ≤ 36 * (K ^ 2 * ε) := by
    calc
      (∫ x in U, (u x - v x) ^ 2) ≤
          ∫ x in U, 2 * ((w x) ^ 2 + T x) := by
        apply setIntegral_mono_on huv ((hwint.add hT).const_mul 2)
          (show MeasurableSet U from measurableSet_ball)
        intro x _
        have hdiff : u x - v x = w x + p x := by
          unfold w
          ring
        rw [hdiff]
        change (w x + p x) ^ 2 ≤
          2 * ((w x) ^ 2 + ((p x) ^ 2 + ‖fluxVec A w x - F x‖ ^ 2))
        nlinarith [sq_nonneg (w x - p x), sq_nonneg ‖fluxVec A w x - F x‖]
      _ = 2 * ((∫ x in U, (w x) ^ 2) + (∫ x in U, T x)) := by
        rw [integral_const_mul, integral_add hwint hT]
      _ ≤ 36 * (K ^ 2 * ε) := by linarith
  unfold ballL2Norm
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hε.le]
  change (∫ x in U, (u x - v x) ^ 2) ≤ (6 * K) ^ 2 * ε
  nlinarith

private def ssApproximation (L : ℝ) (A : Euc 2 → Mat 2)
    (η : ℝ) (N M : Euc 2 → Mat 2) : Prop :=
  ∀ v : Euc 2 → ℝ,
    ContDiffOn ℝ ∞ v (Metric.closedBall (0 : Euc 2) 1) →
    IsClassicalEllipticSol M (Metric.ball (0 : Euc 2) 1) v →
    (∀ x ∈ Metric.sphere (0 : Euc 2) 1, v x = x 0) →
    ∃ K : ℝ, 0 < K ∧
    ∀ R : ℝ, 4 * L < R →
      let B : Euc 2 → Mat 2 := fun x => A (R • x) + η • N x
      ∀ u : Euc 2 → ℝ,
        ContDiffOn ℝ ∞ u (Metric.closedBall (0 : Euc 2) 1) →
        IsClassicalEllipticSol B (Metric.ball (0 : Euc 2) 1) u →
        (∀ x ∈ Metric.sphere (0 : Euc 2) 1, u x = x 0) →
        ∃ (p : Euc 2 → ℝ) (F : Euc 2 → Euc 2),
          let w : Euc 2 → ℝ := fun y => u y - (v y + p y)
          ContDiffOn ℝ ∞ p (Metric.closedBall (0 : Euc 2) 1) ∧
          (∀ x ∈ Metric.sphere (0 : Euc 2) 1, p x = 0) ∧
          ContDiffOn ℝ ∞ F (Metric.closedBall (0 : Euc 2) 1) ∧
          (∀ x ∈ Metric.ball (0 : Euc 2) 1, divVec F x = 0) ∧
          (∀ x ∈ Metric.ball (0 : Euc 2) 1,
            (1 / 2 : ℝ) * ‖gradVec w x‖ ^ 2 ≤
              inner ℝ (fluxVec B w x) (gradVec w x)) ∧
          IntegrableOn (fun x => inner ℝ (F x) (gradVec w x))
            (Metric.ball (0 : Euc 2) 1) volume ∧
          IntegrableOn (ssResidual B w p F) (Metric.ball (0 : Euc 2) 1) volume ∧
          (∫ x in Metric.ball (0 : Euc 2) 1, ssResidual B w p F x) ≤ K ^ 2 * (L / R)

private noncomputable def ssCellFlux (B : Euc 2 → Mat 2)
    (ξ : Euc 2) (φ : Euc 2 → ℝ) (z : Euc 2) : Euc 2 :=
  (Matrix.toEuclideanLin (B z)) (ξ + gradVec φ z)

private def ssCellSol (L : ℝ) (B : Euc 2 → Mat 2)
    (ξ : Euc 2) (φ : Euc 2 → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ IsHexPeriodic L φ ∧
    ∀ z, divVec (ssCellFlux B ξ φ) z = 0

private lemma ss_grad_periodic {L : ℝ} {φ : Euc 2 → ℝ}
    (hs : ContDiff ℝ ∞ φ) (hp : IsHexPeriodic L φ) :
    IsHexPeriodic L (gradVec φ) := by
  intro z n m
  let v := L • hexLatticeVec n m
  have he : (φ ∘ fun y => id y + v) = φ := funext fun y => hp y n m
  have hd := (hs.differentiable (by simp) (z + v)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).add_const v)
  rw [he] at hd
  ext i
  change fderiv ℝ φ (z + v) (ssE i) = fderiv ℝ φ z (ssE i)
  rw [hd.fderiv]
  rfl

private lemma ss_smooth_vec {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Euc 2} :
    ContDiff ℝ ∞ f ↔ ∀ i : Fin 2, ContDiff ℝ ∞ (fun x => f x i) := by
  constructor
  · intro hf i
    exact (ss_coord_smooth i).comp hf
  · intro hf
    have h : ContDiff ℝ ∞ (fun x => fun i => f x i) :=
      contDiff_pi.mpr hf
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp h

private lemma ss_smoothOn_vec {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → Euc 2} :
    ContDiffOn ℝ ∞ f s ↔ ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x => f x i) s := by
  constructor
  · intro hf i
    exact (ss_coord_smooth i).comp_contDiffOn hf
  · intro hf
    have h : ContDiffOn ℝ ∞ (fun x => fun i => f x i) s :=
      contDiffOn_pi.mpr hf
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn h

private lemma ss_cell_flux_smooth {B : Euc 2 → Mat 2}
    (hs : IsSmoothMat B) {φ : Euc 2 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (ξ : Euc 2) :
    ContDiff ℝ ∞ (ssCellFlux B ξ φ) := by
  apply ss_smooth_vec.mpr
  intro i
  have ht (j : Fin 2) :
      ContDiff ℝ ∞ (fun z => B z i j * (ξ j + gradVec φ z j)) :=
    (hs i j).mul (contDiff_const.add (ss_grad_coord_smooth hφ j))
  change ContDiff ℝ ∞
    (fun z => ∑ j : Fin 2, B z i j * (ξ j + gradVec φ z j))
  simp only [Fin.sum_univ_two]
  exact (ht 0).add (ht 1)

private lemma ss_cell_flux_periodic {L : ℝ} {B : Euc 2 → Mat 2}
    (hp : IsHexPeriodic L B) {φ : Euc 2 → ℝ}
    (hs : ContDiff ℝ ∞ φ) (hφ : IsHexPeriodic L φ) (ξ : Euc 2) :
    IsHexPeriodic L (ssCellFlux B ξ φ) := by
  intro z n m
  unfold ssCellFlux
  rw [hp z n m, ss_grad_periodic hs hφ z n m]

private lemma ss_cell_orthogonal {L : ℝ} (hL : 0 < L)
    {B : Euc 2 → Mat 2} (hB : ssMedium L B)
    {ξ : Euc 2} {φ : Euc 2 → ℝ} (hφ : ssCellSol L B ξ φ)
    {ψ : Euc 2 → ℝ} (hs : ContDiff ℝ ∞ ψ) (hp : IsHexPeriodic L ψ) :
    (∫ z in hexCell L, inner ℝ (ssCellFlux B ξ φ z) (gradVec ψ z)) = 0 := by
  have hi := ibp_hexCell hL (ss_cell_flux_smooth hB.1 hφ.1 ξ)
    (ss_cell_flux_periodic hB.2.1 hφ.1 hφ.2.1 ξ) hs hp
  simp only [hφ.2.2, zero_mul, integral_zero, neg_eq_zero, eq_neg_iff_add_eq_zero,
    zero_add] at hi
  linarith

private lemma ss_cell_pair {L : ℝ} (hL : 0 < L)
    {B : Euc 2 → Mat 2} (hB : ssMedium L B)
    {ξ ζ : Euc 2} {φ ψ : Euc 2 → ℝ}
    (hφ : ssCellSol L B ξ φ) (hψ : ssCellSol L B ζ ψ) :
    (∫ z in hexCell L, inner ℝ ζ (ssCellFlux B ξ φ z)) =
      ∫ z in hexCell L, inner ℝ ξ (ssCellFlux B ζ ψ z) := by
  have aux (a b : Euc 2) (f g : Euc 2 → ℝ)
      (hf : ssCellSol L B a f) (hg : ssCellSol L B b g) :
      (∫ z in hexCell L, inner ℝ (b + gradVec g z) (ssCellFlux B a f z)) =
        ∫ z in hexCell L, inner ℝ b (ssCellFlux B a f z) := by
    have hF := (ss_cell_flux_smooth hB.1 hf.1 a).continuous
    have hG : ContDiff ℝ ∞ (gradVec g) :=
      ss_smooth_vec.mpr (ss_grad_coord_smooth hg.1)
    have hi₁ : IntegrableOn
        (fun z => inner ℝ b (ssCellFlux B a f z)) (hexCell L) volume :=
      ss_hex_integrable hL (continuous_const.inner hF)
    have hi₂ : IntegrableOn
        (fun z => inner ℝ (gradVec g z) (ssCellFlux B a f z)) (hexCell L) volume :=
      ss_hex_integrable hL (hG.continuous.inner hF)
    have hz : (∫ z in hexCell L,
        inner ℝ (gradVec g z) (ssCellFlux B a f z)) = 0 := by
      apply Eq.trans _ (ss_cell_orthogonal hL hB hf hg.1 hg.2.1)
      apply integral_congr_ae
      filter_upwards with z
      exact real_inner_comm _ _
    simp_rw [inner_add_left]
    rw [integral_add hi₁ hi₂, hz, add_zero]
  rw [← aux ξ ζ φ ψ hφ hψ, ← aux ζ ξ ψ φ hψ hφ]
  apply integral_congr_ae
  filter_upwards with z
  have he : B z 1 0 = B z 0 1 :=
    congrArg (fun P : Mat 2 => P 0 1)
      (show (B z).transpose = B z from hB.2.2.1 z)
  unfold ssCellFlux
  rw [ss_inner_expand, ss_inner_expand, he]
  ring

private lemma ss_E_inner (i : Fin 2) (v : Euc 2) :
    inner ℝ (ssE i) v = v i := by
  have hi (x y : ℝ) : inner ℝ x y = y * x := by
    first | rfl | exact mul_comm x y
  change (∑ j : Fin 2, inner ℝ (ssE i j) (v j)) = _
  rcases ss_fin i with rfl | rfl <;>
    simp [Fin.sum_univ_two, hi, ss_E_apply]

private lemma ss_cell_mean (hPDE : ClassicalEllipticPDE)
    {L : ℝ} (hL : 0 < L) {B : Euc 2 → Mat 2} (hB : ssMedium L B)
    (i j : Fin 2) {φ : Euc 2 → ℝ} (hφ : ssCellSol L B (ssE j) φ) :
    homMatrix hPDE L B i j =
      (volume (hexCell L)).toReal⁻¹ *
        (∫ z in hexCell L, ssCellFlux B (ssE j) φ z i) := by
  let ex := hPDE.periodic_cell_exists L hL B hB.1 hB.2.1 hB.2.2 (ssE j)
  let ψ := Classical.choose ex
  have hψ : ssCellSol L B (ssE j) ψ :=
    ⟨(Classical.choose_spec ex).1, (Classical.choose_spec ex).2.1,
      (Classical.choose_spec ex).2.2.2⟩
  obtain ⟨g, hg, hgp, _, hge⟩ :=
    hPDE.periodic_cell_exists L hL B hB.1 hB.2.1 hB.2.2 (ssE i)
  have hG : ssCellSol L B (ssE i) g := ⟨hg, hgp, hge⟩
  have he := (ss_cell_pair hL hB hψ hG).trans (ss_cell_pair hL hB hφ hG).symm
  rw [homMatrix, dif_pos (show 0 < L ∧ IsSmoothMat B ∧ IsHexPeriodic L B ∧
    IsSymmElliptic B (1 / 2) 2 from ⟨hL, hB.1, hB.2.1, hB.2.2⟩)]
  change (volume (hexCell L)).toReal⁻¹ *
    (∫ z in hexCell L, inner ℝ (ssE i) (ssCellFlux B (ssE j) ψ z)) = _
  rw [he]
  simp only [ss_E_inner]

private noncomputable def ssFamilyFlux (A N : Euc 2 → Mat 2) (η : ℝ)
    (j : Fin 2) (χ : Euc 2 × Euc 2 → ℝ) (q : Euc 2 × Euc 2) : Euc 2 :=
  ssCellFlux (fun z => A z + η • N q.1) (ssE j) (fun z => χ (q.1, z)) q.2

private lemma ss_family_flux_smooth {A N : Euc 2 → Mat 2}
    (hs : IsSmoothMat A) (hn : IsSmoothParamMat N)
    (η : ℝ) (j : Fin 2) {χ : Euc 2 × Euc 2 → ℝ}
    (hc : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (ssFamilyFlux A N η j χ) := by
  apply ss_smooth_vec.mpr
  intro i
  have ht (k : Fin 2) : ContDiff ℝ ∞
      (fun q : Euc 2 × Euc 2 =>
        (A q.2 i k + η * N q.1 i k) *
          (ssE j k + gradVec (fun z => χ (q.1, z)) q.2 k)) :=
    (((hs i k).comp contDiff_snd).add
      (contDiff_const.mul ((hn i k).comp contDiff_fst))).mul
        (contDiff_const.add (ss_cell_grad_smooth hc k))
  change ContDiff ℝ ∞ (fun q : Euc 2 × Euc 2 =>
    ∑ k : Fin 2, (A q.2 i k + η * N q.1 i k) *
      (ssE j k + gradVec (fun z => χ (q.1, z)) q.2 k))
  simp only [Fin.sum_univ_two]
  exact (ht 0).add (ht 1)

private lemma ss_basis_image (M : Mat 2) (i j : Fin 2) :
    (Matrix.toEuclideanLin M) (ssE j) i = M i j := by
  change (∑ k : Fin 2, M i k * ssE j k) = M i j
  rcases ss_fin j with rfl | rfl <;>
    simp [Fin.sum_univ_two, ss_E_apply]

private def ssStreams (L : ℝ) (A N M : Euc 2 → Mat 2) (η : ℝ) : Prop :=
  ∀ j : Fin 2, ∃ χ ψ : Euc 2 × Euc 2 → ℝ,
    ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ψ ∧
    (∀ p, IsHexPeriodic L (fun z => χ (p, z))) ∧
    (∀ p, IsHexPeriodic L (fun z => ψ (p, z))) ∧
    ∀ p z : Euc 2,
      perpGrad (fun w => ψ (p, w)) z =
        ssFamilyFlux A N η j χ (p, z) - (Matrix.toEuclideanLin (M p)) (ssE j)

private lemma ss_centered_integral {L : ℝ} (hL : 0 < L)
    {G : Euc 2 → Euc 2} (hG : Continuous G) (V : Euc 2)
    (hm : ∀ i : Fin 2, V i = (volume (hexCell L)).toReal⁻¹ *
      (∫ z in hexCell L, G z i)) :
    (∫ z in hexCell L, G z - V) = 0 := by
  have hvol : 0 < (volume (hexCell L)).toReal := by
    rw [volume_hexCell hL]
    positivity
  have hμ : volume (hexCell L) ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.toReal_top] at hvol
    exact lt_irrefl _ hvol
  have hqi : IntegrableOn (fun z => G z - V) (hexCell L) volume :=
    ss_hex_integrable_aux hL (hG.sub continuous_const)
  ext i
  let P := EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) i
  have hi : IntegrableOn (fun z => G z i) (hexCell L) volume :=
    ss_hex_integrable hL ((ss_coord_cont i).comp hG)
  have hv : IntegrableOn (fun _ : Euc 2 => V i) (hexCell L) volume :=
    integrableOn_const hμ
  change P (∫ z in hexCell L, G z - V) = 0
  refine (P.integral_comp_comm hqi).symm.trans ?_
  change (∫ z in hexCell L, G z i - V i) = 0
  rw [integral_sub hi hv, setIntegral_const, Measure.real, smul_eq_mul,
    hm i, ← mul_assoc, mul_inv_cancel₀ hvol.ne', one_mul, sub_self]

set_option maxHeartbeats 800000 in
private lemma ss_centered_cell_mean (hPDE : ClassicalEllipticPDE)
    {L : ℝ} (hL : 0 < L) {B : Euc 2 → Mat 2} (hB : ssMedium L B)
    (j : Fin 2) {φ : Euc 2 → ℝ} (hφ : ssCellSol L B (ssE j) φ) :
    (∫ z in hexCell L, ssCellFlux B (ssE j) φ z -
      (Matrix.toEuclideanLin (homMatrix hPDE L B)) (ssE j)) = 0 := by
  have hg := (ss_cell_flux_smooth hB.1 hφ.1 (ssE j)).continuous
  apply ss_centered_integral hL hg
  intro i
  exact (ss_basis_image (homMatrix hPDE L B) i j).trans
    (ss_cell_mean hPDE hL (B := B) (φ := φ) hB i j hφ)

set_option maxHeartbeats 1600000 in
private lemma ss_stream_family (hPDE : ClassicalEllipticPDE)
    {L : ℝ} (hL : 0 < L)
    {A N : Euc 2 → Mat 2} {η : ℝ}
    (hs : IsSmoothMat A) (hn : IsSmoothParamMat N)
    (hB : ∀ p : Euc 2, ssMedium L (fun z => A z + η • N p))
    (hχ : ∀ ξ : Euc 2,
      ∃ χ : Euc 2 × Euc 2 → ℝ, ContDiff ℝ ∞ χ ∧
        ∀ p : Euc 2, IsHexPeriodic L (fun z => χ (p, z)) ∧
          (∫ z in hexCell L, χ (p, z)) = 0 ∧
          ∀ z : Euc 2, divVec (fun w => (Matrix.toEuclideanLin (A w + η • N p))
            (ξ + gradVec (fun u => χ (p, u)) w)) z = 0)
    (hM : IsSmoothMat (fun p => homMatrix hPDE L (fun z => A z + η • N p))) :
    ssStreams L A N (fun p => homMatrix hPDE L (fun z => A z + η • N p)) η := by
  let M := fun p => homMatrix hPDE L (fun z => A z + η • N p)
  intro j
  obtain ⟨χ, hc, hc'⟩ := hχ (ssE j)
  let G := ssFamilyFlux A N η j χ
  let V := fun p => (Matrix.toEuclideanLin (M p)) (ssE j)
  let Q := fun q : Euc 2 × Euc 2 => G q - V q.1
  have hG : ContDiff ℝ ∞ G := ss_family_flux_smooth hs hn η j hc
  have hV : ContDiff ℝ ∞ V := by
    apply ss_smooth_vec.mpr
    intro i
    have he : (fun p => V p i) = fun p => M p i j :=
      funext fun p => ss_basis_image _ _ _
    rw [he]
    exact hM i j
  have hQ : ContDiff ℝ ∞ Q := hG.sub (hV.comp contDiff_fst)
  have hcell (p : Euc 2) :
      ssCellSol L (fun z => A z + η • N p) (ssE j) (fun z => χ (p, z)) :=
    ⟨hc.comp (contDiff_const.prodMk contDiff_id), (hc' p).1, (hc' p).2.2⟩
  have hper (p : Euc 2) : IsHexPeriodic L (fun z => Q (p, z)) := by
    intro z n m
    have ht := ss_cell_flux_periodic (hB p).2.1 (hcell p).1
      (hcell p).2.1 (ssE j) z n m
    exact congrArg (fun v : Euc 2 => v - V p) ht
  have hdiv (p z : Euc 2) : divVec (fun w => Q (p, w)) z = 0 := by
    have hg : ContDiff ℝ ∞ (fun w => G (p, w)) :=
      hG.comp (contDiff_const.prodMk contDiff_id)
    have he : divVec (fun w => Q (p, w)) z = divVec (fun w => G (p, w)) z := by
      unfold divVec
      apply Finset.sum_congr rfl
      intro i _
      have hd := ((ss_smooth_vec.mp hg i).differentiable (by simp) z).hasFDerivAt
      change fderiv ℝ (fun w => G (p, w) i - V p i) z (ssE i) =
        fderiv ℝ (fun w => G (p, w) i) z (ssE i)
      rw [(hd.sub_const (V p i)).fderiv]
    rw [he]
    exact (hcell p).2.2 z
  have hmean (p : Euc 2) : (∫ z in hexCell L, Q (p, z)) = 0 := by
    have ht := ss_centered_cell_mean hPDE hL
      (B := fun z => A z + η • N p) (φ := fun z => χ (p, z))
      (hB p) j (hcell p)
    simpa only [Q, G, V, M, ssFamilyFlux] using ht
  obtain ⟨ψ, hψ, hpψ, _, heψ⟩ :=
    hPDE.torus_stream_exists L hL 2 Q hQ hper hdiv hmean
  exact ⟨χ, ψ, hc, hψ, fun p => (hc' p).1, hpψ, heψ⟩

private noncomputable def ssDisk : Set (Euc 2) :=
  Metric.closedBall 0 1

private noncomputable def ssBall : Set (Euc 2) :=
  Metric.ball 0 1

private noncomputable def ssSlab : Set (Euc 2 × Euc 2) :=
  ssDisk ×ˢ Set.univ

private lemma ss_disk_compact : IsCompact ssDisk :=
  isCompact_closedBall _ _

private lemma ss_ball_open : IsOpen ssBall :=
  Metric.isOpen_ball

private lemma ss_ball_disk : ssBall ⊆ ssDisk :=
  Metric.ball_subset_closedBall

private lemma ss_disk_nhds {x : Euc 2} (hx : x ∈ ssBall) :
    ssDisk ∈ 𝓝 x :=
  mem_of_superset (ss_ball_open.mem_nhds hx) ss_ball_disk

private lemma ss_disk_unique : UniqueDiffOn ℝ ssDisk := by
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  exact ⟨0, mem_interior_iff_mem_nhds.mpr
    (ss_disk_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1)))⟩

private lemma ss_slab_nhds {x z : Euc 2} (hx : x ∈ ssBall) :
    ssSlab ∈ 𝓝 (x, z) := by
  exact prod_mem_nhds (ss_disk_nhds hx) univ_mem

private lemma ss_slab_unique : UniqueDiffOn ℝ ssSlab := by
  apply uniqueDiffOn_convex ((convex_closedBall _ _).prod convex_univ)
  exact ⟨(0, 0), mem_interior_iff_mem_nhds.mpr
    (ss_slab_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1)))⟩

private noncomputable def ssGrad (u : Euc 2 → ℝ) (x : Euc 2) : Euc 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i =>
    fderivWithin ℝ u ssDisk x (ssE i)

private lemma ss_grad_disk {u : Euc 2 → ℝ}
    (hu : ContDiffOn ℝ ∞ u ssDisk) :
    ContDiffOn ℝ ∞ (ssGrad u) ssDisk := by
  apply ss_smoothOn_vec.mpr
  intro i
  change ContDiffOn ℝ ∞
    (fun x => fderivWithin ℝ u ssDisk x (ssE i)) ssDisk
  exact (hu.fderivWithin ss_disk_unique
    (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffOn_const

private lemma ss_grad_eq (u : Euc 2 → ℝ) {x : Euc 2} (hx : x ∈ ssBall) :
    ssGrad u x = gradVec u x := by
  ext i
  change fderivWithin ℝ u ssDisk x (ssE i) = fderiv ℝ u x (ssE i)
  rw [fderivWithin_of_mem_nhds (ss_disk_nhds hx)]

private noncomputable def ssTurn : Euc 2 →ₗ[ℝ] Euc 2 where
  toFun v := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-v 1, v 0]
  map_add' := by
    intro x y
    ext i
    rcases ss_fin i with rfl | rfl
    · change -(x 1 + y 1) = -x 1 + -y 1
      ring
    · rfl
  map_smul' := by
    intro c x
    ext i
    rcases ss_fin i with rfl | rfl
    · change -(c * x 1) = c * -x 1
      ring
    · rfl

private lemma ss_turn_grad (u : Euc 2 → ℝ) (x : Euc 2) :
    ssTurn (gradVec u x) = perpGrad u x := rfl

private lemma ss_act_smooth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {B : E → Mat 2} {g : E → Euc 2}
    (hB : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun x => B x i j) s)
    (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x => (Matrix.toEuclideanLin (B x)) (g x)) s := by
  apply ss_smoothOn_vec.mpr
  intro i
  change ContDiffOn ℝ ∞
    (fun x => ∑ j : Fin 2, B x i j * g x j) s
  simp only [Fin.sum_univ_two]
  exact ((hB i 0).mul (ss_smoothOn_vec.mp hg 0)).add
    ((hB i 1).mul (ss_smoothOn_vec.mp hg 1))

private noncomputable def ssDiskFlux (B : Euc 2 → Mat 2)
    (u : Euc 2 → ℝ) (x : Euc 2) : Euc 2 :=
  (Matrix.toEuclideanLin (B x)) (ssGrad u x)

private lemma ss_disk_flux_smooth {B : Euc 2 → Mat 2}
    (hB : IsSmoothMat B) {u : Euc 2 → ℝ}
    (hu : ContDiffOn ℝ ∞ u ssDisk) :
    ContDiffOn ℝ ∞ (ssDiskFlux B u) ssDisk :=
  ss_act_smooth (fun i j => (hB i j).contDiffOn) (ss_grad_disk hu)

private lemma ss_disk_flux_eq (B : Euc 2 → Mat 2) (u : Euc 2 → ℝ)
    {x : Euc 2} (hx : x ∈ ssBall) :
    ssDiskFlux B u x = fluxVec B u x := by
  unfold ssDiskFlux fluxVec
  rw [ss_grad_eq u hx]

private noncomputable def ssPart (H : Euc 2 × Euc 2 → ℝ)
    (d : Fin 2 → Euc 2 × Euc 2) (q : Euc 2 × Euc 2) : Euc 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i =>
    fderivWithin ℝ H ssSlab q (d i)

private noncomputable def ssX (H : Euc 2 × Euc 2 → ℝ) :=
  ssPart H (fun i => (ssE i, 0))

private noncomputable def ssZ (H : Euc 2 × Euc 2 → ℝ) :=
  ssPart H (fun i => (0, ssE i))

private lemma ss_part_smooth {H : Euc 2 × Euc 2 → ℝ}
    (hH : ContDiffOn ℝ ∞ H ssSlab) (d : Fin 2 → Euc 2 × Euc 2) :
    ContDiffOn ℝ ∞ (ssPart H d) ssSlab := by
  apply ss_smoothOn_vec.mpr
  intro i
  change ContDiffOn ℝ ∞
    (fun q => fderivWithin ℝ H ssSlab q (d i)) ssSlab
  exact (hH.fderivWithin ss_slab_unique
    (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffOn_const

private lemma ss_z_eq {H : Euc 2 × Euc 2 → ℝ}
    (hH : ContDiffOn ℝ ∞ H ssSlab)
    {x : Euc 2} (hx : x ∈ ssBall) (z : Euc 2) :
    ssZ H (x, z) = gradVec (fun w => H (x, w)) z := by
  have hi : HasFDerivAt (fun w : Euc 2 => (x, w))
      (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)) z :=
    (hasFDerivAt_const x z).prodMk (hasFDerivAt_id z)
  have hd := ((hH.contDiffAt (ss_slab_nhds (z := z) hx)).differentiableAt
    (by simp)).hasFDerivAt.comp z hi
  ext i
  change fderivWithin ℝ H ssSlab (x, z) (0, ssE i) =
    fderiv ℝ (H ∘ fun w => (x, w)) z (ssE i)
  rw [fderivWithin_of_mem_nhds (ss_slab_nhds hx), hd.fderiv]
  rfl

private noncomputable def ssCombine (f g : Euc 2 × Euc 2 → ℝ)
    (v : Euc 2 → ℝ) (q : Euc 2 × Euc 2) : ℝ :=
  ssGrad v q.1 0 * f q + ssGrad v q.1 1 * g q

private lemma ss_combine_smooth {f g : Euc 2 × Euc 2 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {v : Euc 2 → ℝ} (hv : ContDiffOn ℝ ∞ v ssDisk) :
    ContDiffOn ℝ ∞ (ssCombine f g v) ssSlab := by
  have h (i : Fin 2) :
      ContDiffOn ℝ ∞ (fun q : Euc 2 × Euc 2 => ssGrad v q.1 i) ssSlab :=
    (ss_smoothOn_vec.mp (ss_grad_disk hv) i).comp
      contDiff_fst.contDiffOn (fun _ hq => hq.1)
  exact ((h 0).mul hf.contDiffOn).add ((h 1).mul hg.contDiffOn)

private lemma ss_combine_periodic {L : ℝ} {f g : Euc 2 × Euc 2 → ℝ}
    (hf : ∀ p, IsHexPeriodic L (fun z => f (p, z)))
    (hg : ∀ p, IsHexPeriodic L (fun z => g (p, z)))
    (v : Euc 2 → ℝ) :
    ∀ p, IsHexPeriodic L (fun z => ssCombine f g v (p, z)) := by
  intro p z n m
  change ssGrad v p 0 * f (p, z + L • hexLatticeVec n m) +
    ssGrad v p 1 * g (p, z + L • hexLatticeVec n m) =
    ssGrad v p 0 * f (p, z) + ssGrad v p 1 * g (p, z)
  have hf' : f (p, z + L • hexLatticeVec n m) = f (p, z) :=
    hf p z n m
  have hg' : g (p, z + L • hexLatticeVec n m) = g (p, z) :=
    hg p z n m
  rw [hf', hg']

private lemma ss_grad_combination {f g : Euc 2 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (a b : ℝ) (z : Euc 2) :
    gradVec (fun w => a * f w + b * g w) z =
      a • gradVec f z + b • gradVec g z := by
  have hd : HasFDerivAt (fun w => a * f w + b * g w)
      (a • fderiv ℝ f z + b • fderiv ℝ g z) z :=
    (((hf.differentiable (by simp) z).hasFDerivAt.const_smul a).add
      ((hg.differentiable (by simp) z).hasFDerivAt.const_smul b))
  ext i
  change fderiv ℝ (fun w => a * f w + b * g w) z (ssE i) =
    a * fderiv ℝ f z (ssE i) + b * fderiv ℝ g z (ssE i)
  rw [hd.fderiv]
  rfl

private lemma ss_combine_z {f g : Euc 2 × Euc 2 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {v : Euc 2 → ℝ} (hv : ContDiffOn ℝ ∞ v ssDisk)
    {x : Euc 2} (hx : x ∈ ssBall) (z : Euc 2) :
    ssZ (ssCombine f g v) (x, z) =
      ssGrad v x 0 • gradVec (fun w => f (x, w)) z +
      ssGrad v x 1 • gradVec (fun w => g (x, w)) z := by
  rw [ss_z_eq (ss_combine_smooth hf hg hv) hx]
  have hf' : ContDiff ℝ ∞ (fun w : Euc 2 => f (x, w)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  have hg' : ContDiff ℝ ∞ (fun w : Euc 2 => g (x, w)) :=
    hg.comp (contDiff_const.prodMk contDiff_id)
  change gradVec (fun w => ssGrad v x 0 * f (x, w) +
    ssGrad v x 1 * g (x, w)) z = _
  exact ss_grad_combination hf' hg' (ssGrad v x 0) (ssGrad v x 1) z

private lemma ss_basis_sum (v : Euc 2) :
    v 0 • ssE 0 + v 1 • ssE 1 = v := by
  ext i
  change v 0 * ssE 0 i + v 1 * ssE 1 i = v i
  rcases ss_fin i with rfl | rfl <;> simp [ss_E_apply]

private lemma ss_combine_flux (B M : Mat 2) (v f g p q : Euc 2)
    (h0 : ssTurn p = (Matrix.toEuclideanLin B) (ssE 0 + f) -
      (Matrix.toEuclideanLin M) (ssE 0))
    (h1 : ssTurn q = (Matrix.toEuclideanLin B) (ssE 1 + g) -
      (Matrix.toEuclideanLin M) (ssE 1)) :
    (Matrix.toEuclideanLin B) (v + (v 0 • f + v 1 • g)) =
      (Matrix.toEuclideanLin M) v + ssTurn (v 0 • p + v 1 • q) := by
  have hB : (Matrix.toEuclideanLin B) v =
      v 0 • (Matrix.toEuclideanLin B) (ssE 0) +
        v 1 • (Matrix.toEuclideanLin B) (ssE 1) := by
    rw [← map_smul, ← map_smul, ← map_add, ss_basis_sum]
  have hM : (Matrix.toEuclideanLin M) v =
      v 0 • (Matrix.toEuclideanLin M) (ssE 0) +
        v 1 • (Matrix.toEuclideanLin M) (ssE 1) := by
    rw [← map_smul, ← map_smul, ← map_add, ss_basis_sum]
  rw [map_add, hB, hM, map_add, map_smul, map_smul,
    map_add, map_smul, map_smul, h0, h1]
  simp only [map_add, smul_add, smul_sub]
  abel

private def ssProfiles (L : ℝ) (A N M : Euc 2 → Mat 2) (η : ℝ)
    (v : Euc 2 → ℝ) (P Q : Euc 2 × Euc 2 → ℝ) : Prop :=
  ContDiffOn ℝ ∞ P ssSlab ∧ ContDiffOn ℝ ∞ Q ssSlab ∧
  (∀ x, IsHexPeriodic L (fun z => P (x, z))) ∧
  (∀ x, IsHexPeriodic L (fun z => Q (x, z))) ∧
  ∀ x ∈ ssBall, ∀ z : Euc 2,
    (Matrix.toEuclideanLin (A z + η • N x)) (ssGrad v x + ssZ P (x, z)) =
      (Matrix.toEuclideanLin (M x)) (ssGrad v x) + ssTurn (ssZ Q (x, z))

set_option maxHeartbeats 600000 in
private lemma ss_make_profiles {L η : ℝ} {A N M : Euc 2 → Mat 2}
    (hs : ssStreams L A N M η)
    {v : Euc 2 → ℝ} (hv : ContDiffOn ℝ ∞ v ssDisk) :
    ∃ P Q, ssProfiles L A N M η v P Q := by
  obtain ⟨f, p, hf, hp, hfp, hpp, h0⟩ := hs 0
  obtain ⟨g, q, hg, hq, hgp, hqp, h1⟩ := hs 1
  refine ⟨ssCombine f g v, ssCombine p q v,
    ss_combine_smooth hf hg hv, ss_combine_smooth hp hq hv,
    ss_combine_periodic hfp hgp v, ss_combine_periodic hpp hqp v, ?_⟩
  intro x hx z
  rw [ss_combine_z hf hg hv hx, ss_combine_z hp hq hv hx]
  apply ss_combine_flux
  · rw [ss_turn_grad]
    exact h0 x z
  · rw [ss_turn_grad]
    exact h1 x z

private noncomputable def ssRho (x : Euc 2) : ℝ :=
  1 - ‖x‖ ^ 2

private lemma ss_rho_smooth : ContDiff ℝ ∞ ssRho := by
  have he : ssRho = fun x : Euc 2 => 1 - (x 0 ^ 2 + x 1 ^ 2) := by
    funext x
    unfold ssRho
    rw [ss_norm_sq]
  rw [he]
  exact contDiff_const.sub
    (((ss_coord_smooth 0).pow 2).add ((ss_coord_smooth 1).pow 2))

private noncomputable def ssCut (R : ℝ) (H : Euc 2 × Euc 2 → ℝ)
    (x : Euc 2) : ℝ :=
  R⁻¹ * (zeta0 (R * ssRho x) * H (x, R • x))

private lemma ss_cut_boundary (R : ℝ) (H : Euc 2 × Euc 2 → ℝ)
    (x : Euc 2) (hx : x ∈ Metric.sphere (0 : Euc 2) 1) :
    ssCut R H x = 0 := by
  rw [Metric.mem_sphere, dist_zero_right] at hx
  have hz : zeta0 (R * ssRho x) = 0 :=
    zeta0_props.2.2.1 _ (by simp [ssRho, hx])
  simp [ssCut, hz]

private lemma ss_cut_smooth {R : ℝ} (hR : 0 < R)
    {H : Euc 2 × Euc 2 → ℝ} (hH : ContDiffOn ℝ ∞ H ssSlab) :
    ContDiff ℝ ∞ (ssCut R H) := by
  have hr : ContDiff ℝ ∞ (fun x => R * ssRho x) :=
    contDiff_const.mul ss_rho_smooth
  have hscale : ContDiff ℝ ∞ (fun x : Euc 2 => R • x) :=
    (show ContDiff ℝ ∞ (fun _ : Euc 2 => R) from contDiff_const).smul
      (show ContDiff ℝ ∞ (fun x : Euc 2 => x) from contDiff_id)
  have hd : ContDiff ℝ ∞ (fun x : Euc 2 => (x, R • x)) :=
    contDiff_id.prodMk hscale
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ ssBall
  · have hh : ContDiffAt ℝ ∞ (fun y => H (y, R • y)) x :=
      (hH.contDiffAt (ss_slab_nhds (z := R • x) hx)).comp x hd.contDiffAt
    exact contDiffAt_const.mul
      ((zeta0_props.1.comp hr).contDiffAt.mul hh)
  · have hn : 1 ≤ ‖x‖ := by
      change x ∉ Metric.ball (0 : Euc 2) 1 at hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact le_of_not_gt hx
    have ht : R * ssRho x < 1 := by
      have hρ : ssRho x ≤ 0 := by
        unfold ssRho
        nlinarith
      exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hR.le hρ)
        (by norm_num)
    have hc : ContDiffAt ℝ ∞ (fun _ : Euc 2 => (0 : ℝ)) x := contDiffAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [hr.continuous.continuousAt.eventually
      (gt_mem_nhds ht)] with y hy
    simp only [ssCut, zeta0_props.2.2.1 _ hy.le, zero_mul, mul_zero]

private lemma ss_zeta_deriv_bound :
    ∃ W : ℝ, 0 < W ∧ ∀ s : ℝ, 0 ≤ s → |deriv zeta0 s| ≤ W := by
  have hc : ContDiff ℝ ∞ (fun s => fderiv ℝ zeta0 s (1 : ℝ)) :=
    (ss_fderiv_smooth zeta0_props.1).clm_apply contDiff_const
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuous.continuousOn
  refine ⟨|K| + 1, by positivity, ?_⟩
  intro s hs
  by_cases h : s ≤ 2
  · have ht := hK s ⟨hs, h⟩
    rw [Real.norm_eq_abs] at ht
    change |fderiv ℝ zeta0 s (1 : ℝ)| ≤ _
    linarith [le_abs_self K]
  · have he : zeta0 =ᶠ[𝓝 s] (fun _ => (1 : ℝ)) := by
      filter_upwards [lt_mem_nhds (lt_of_not_ge h)] with t ht
      exact zeta0_props.2.2.2 t ht.le
    change |fderiv ℝ zeta0 s (1 : ℝ)| ≤ _
    rw [he.fderiv_eq]
    simp
    <;> positivity

private lemma ss_zeta_deriv_zero {s : ℝ} (hs : 2 < s) :
    deriv zeta0 s = 0 := by
  have he : zeta0 =ᶠ[𝓝 s] (fun _ => (1 : ℝ)) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact zeta0_props.2.2.2 t ht.le
  change fderiv ℝ zeta0 s (1 : ℝ) = 0
  rw [he.fderiv_eq]
  simp

private lemma ss_fast_reduce {L : ℝ} (hL : 0 < L) (y : Euc 2) :
    ∃ n m : ℤ, ‖y - L • hexLatticeVec n m‖ ≤ L := by
  obtain ⟨n, m, h⟩ := hexLattice_covering (L⁻¹ • y)
  refine ⟨n, m, ?_⟩
  have he : y - L • hexLatticeVec n m =
      L • (L⁻¹ • y - hexLatticeVec n m) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hL]
  apply mul_le_of_le_one_right hL.le
  apply h.trans
  have hs : 1 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  exact (div_le_iff₀ (by linarith : 0 < Real.sqrt 3)).mpr (by linarith)

private lemma ss_cut_grad_aux {R : ℝ} (hR : 0 < R)
    {H : Euc 2 × Euc 2 → ℝ} (hH : ContDiffOn ℝ ∞ H ssSlab)
    {x : Euc 2} (hx : x ∈ ssBall) (d : Euc 2)
    (he : ∀ y, H (y, R • y) = H (y, R • y - d)) :
    let q := (x, R • x - d)
    let a := zeta0 (R * ssRho x)
    let b := deriv zeta0 (R * ssRho x)
    gradVec (ssCut R H) x =
      (R⁻¹ * a) • ssX H q + a • ssZ H q +
        b • (H q • gradVec ssRho x) := by
  intro q a b
  let T : Euc 2 →L[ℝ] Euc 2 × Euc 2 :=
    (ContinuousLinearMap.id ℝ (Euc 2)).prod
      (R • ContinuousLinearMap.id ℝ (Euc 2))
  have ht : HasFDerivAt (fun y : Euc 2 => (y, R • y - d)) T x :=
    (hasFDerivAt_id x).prodMk
      (((hasFDerivAt_id x).const_smul R).sub_const d)
  have hh : HasFDerivAt (fun y => H (y, R • y - d))
      ((fderiv ℝ H q).comp T) x :=
    ((hH.contDiffAt (ss_slab_nhds (z := R • x - d) hx)).differentiableAt
      (by simp)).hasFDerivAt.comp x ht
  have hr : HasFDerivAt (fun y => R * ssRho y)
      (R • fderiv ℝ ssRho x) x :=
    (ss_rho_smooth.differentiable (by simp) x).hasFDerivAt.const_smul R
  have hz : HasFDerivAt (fun y => zeta0 (R * ssRho y))
      ((fderiv ℝ zeta0 (R * ssRho x)).comp (R • fderiv ℝ ssRho x)) x :=
    (zeta0_props.1.differentiable (by simp) _).hasFDerivAt.comp x hr
  have hd := (hz.mul hh).const_smul R⁻¹
  have ef : ssCut R H = fun y =>
      R⁻¹ * (zeta0 (R * ssRho y) * H (y, R • y - d)) := by
    funext y
    unfold ssCut
    rw [he y]
  have hlin (c : ℝ) : fderiv ℝ zeta0 (R * ssRho x) c = c * b := by
    change fderiv ℝ zeta0 (R * ssRho x) c =
      c * fderiv ℝ zeta0 (R * ssRho x) (1 : ℝ)
    simpa only [smul_eq_mul, mul_one] using
      (fderiv ℝ zeta0 (R * ssRho x)).map_smul c (1 : ℝ)
  have hT (i : Fin 2) : T (ssE i) =
      (ssE i, (0 : Euc 2)) + R • ((0 : Euc 2), ssE i) := by
    ext j
    · change ssE i j = ssE i j + R * (0 : Euc 2) j
      simp
    · change R * ssE i j = (0 : Euc 2) j + R * ssE i j
      simp
  ext i
  change fderiv ℝ (ssCut R H) x (ssE i) =
    R⁻¹ * a * fderivWithin ℝ H ssSlab q (ssE i, 0) +
      a * fderivWithin ℝ H ssSlab q (0, ssE i) +
      b * (H q * fderiv ℝ ssRho x (ssE i))
  have hn : ssSlab ∈ 𝓝 q := ss_slab_nhds hx
  rw [ef, fderivWithin_of_mem_nhds hn]
  refine (congrArg (fun U : Euc 2 →L[ℝ] ℝ => U (ssE i))
    hd.fderiv).trans ?_
  change R⁻¹ * (a * fderiv ℝ H q (T (ssE i)) +
      H q * fderiv ℝ zeta0 (R * ssRho x)
        (R * fderiv ℝ ssRho x (ssE i))) = _
  rw [hT i, map_add, map_smul, smul_eq_mul, hlin]
  field_simp
  <;> ring

private lemma ss_cut_grad {L R : ℝ} (hR : 0 < R)
    {H : Euc 2 × Euc 2 → ℝ} (hH : ContDiffOn ℝ ∞ H ssSlab)
    (hp : ∀ y, IsHexPeriodic L (fun z => H (y, z)))
    {x : Euc 2} (hx : x ∈ ssBall) (n m : ℤ) :
    let q := (x, R • x - L • hexLatticeVec n m)
    let a := zeta0 (R * ssRho x)
    let b := deriv zeta0 (R * ssRho x)
    gradVec (ssCut R H) x =
      (R⁻¹ * a) • ssX H q + a • ssZ H q +
        b • (H q • gradVec ssRho x) := by
  apply ss_cut_grad_aux hR hH hx
  intro y
  have ht := hp y (R • y - L • hexLatticeVec n m) n m
  simpa only [sub_add_cancel] using ht

private noncomputable def ssDiffFlux (B M : Euc 2 → Mat 2)
    (u v q : Euc 2 → ℝ) (x : Euc 2) : Euc 2 :=
  ssDiskFlux B u x - (ssDiskFlux M v x + perpGrad q x)

private lemma ss_perp_smooth {q : Euc 2 → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (perpGrad q) := by
  have hg : ContDiff ℝ ∞ (gradVec q) :=
    ss_smooth_vec.mpr (ss_grad_coord_smooth hq)
  exact ssTurn.toContinuousLinearMap.contDiff.comp hg

private lemma ss_diff_flux_smooth {B M : Euc 2 → Mat 2}
    (hB : IsSmoothMat B) (hM : IsSmoothMat M)
    {u v q : Euc 2 → ℝ}
    (hu : ContDiffOn ℝ ∞ u ssDisk)
    (hv : ContDiffOn ℝ ∞ v ssDisk) (hq : ContDiff ℝ ∞ q) :
    ContDiffOn ℝ ∞ (ssDiffFlux B M u v q) ssDisk :=
  (ss_disk_flux_smooth hB hu).sub
    ((ss_disk_flux_smooth hM hv).add (ss_perp_smooth hq).contDiffOn)

private lemma ss_div_linear_vec {F G H : Euc 2 → Euc 2}
    (hF : ContDiffOn ℝ ∞ F ssDisk)
    (hG : ContDiffOn ℝ ∞ G ssDisk)
    (hH : ContDiffOn ℝ ∞ H ssDisk)
    {x : Euc 2} (hx : x ∈ ssBall) :
    divVec (fun y => F y - (G y + H y)) x =
      divVec F x - (divVec G x + divVec H x) := by
  unfold divVec
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have df := ((ss_smoothOn_vec.mp hF i).contDiffAt
    (ss_disk_nhds hx)).differentiableAt (by simp)
  have dg := ((ss_smoothOn_vec.mp hG i).contDiffAt
    (ss_disk_nhds hx)).differentiableAt (by simp)
  have dh := ((ss_smoothOn_vec.mp hH i).contDiffAt
    (ss_disk_nhds hx)).differentiableAt (by simp)
  have hd := df.hasFDerivAt.sub (dg.hasFDerivAt.add dh.hasFDerivAt)
  exact congrArg (fun T : Euc 2 →L[ℝ] ℝ => T (ssE i)) hd.fderiv

private lemma ss_disk_div (B : Euc 2 → Mat 2) (u : Euc 2 → ℝ)
    {x : Euc 2} (hx : x ∈ ssBall) :
    divVec (ssDiskFlux B u) x = divVec (fluxVec B u) x := by
  unfold divVec
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun y => ssDiskFlux B u y i) =ᶠ[𝓝 x]
      (fun y => fluxVec B u y i) := by
    filter_upwards [ss_ball_open.mem_nhds hx] with y hy
    rw [ss_disk_flux_eq B u hy]
  rw [he.fderiv_eq]

private lemma ss_diff_flux_div {B M : Euc 2 → Mat 2}
    (hB : IsSmoothMat B) (hM : IsSmoothMat M)
    {u v q : Euc 2 → ℝ}
    (hu : ContDiffOn ℝ ∞ u ssDisk)
    (hv : ContDiffOn ℝ ∞ v ssDisk) (hq : ContDiff ℝ ∞ q)
    (hus : IsClassicalEllipticSol B ssBall u)
    (hvs : IsClassicalEllipticSol M ssBall v) :
    ∀ x ∈ ssBall, divVec (ssDiffFlux B M u v q) x = 0 := by
  intro x hx
  unfold ssDiffFlux
  rw [ss_div_linear_vec (ss_disk_flux_smooth hB hu)
    (ss_disk_flux_smooth hM hv) (ss_perp_smooth hq).contDiffOn hx,
    ss_disk_div B u hx, ss_disk_div M v hx, hus.2 x hx, hvs.2 x hx,
    divVec_perpGrad_eq_zero (hq.of_le (by simp))]
  ring

private lemma ss_grad_error {u v p : Euc 2 → ℝ}
    (hu : ContDiffOn ℝ ∞ u ssDisk) (hv : ContDiffOn ℝ ∞ v ssDisk)
    (hp : ContDiff ℝ ∞ p) {x : Euc 2} (hx : x ∈ ssBall) :
    gradVec (fun y => u y - (v y + p y)) x =
      gradVec u x - (gradVec v x + gradVec p x) := by
  have du := (hu.contDiffAt (ss_disk_nhds hx)).differentiableAt (by simp)
  have dv := (hv.contDiffAt (ss_disk_nhds hx)).differentiableAt (by simp)
  have dp := hp.differentiable (by simp) x
  have hd := du.hasFDerivAt.sub (dv.hasFDerivAt.add dp.hasFDerivAt)
  ext i
  exact congrArg (fun T : Euc 2 →L[ℝ] ℝ => T (ssE i)) hd.fderiv

private lemma ss_residual_identity {B M : Euc 2 → Mat 2}
    {u v p q : Euc 2 → ℝ}
    (hu : ContDiffOn ℝ ∞ u ssDisk) (hv : ContDiffOn ℝ ∞ v ssDisk)
    (hp : ContDiff ℝ ∞ p) {x : Euc 2} (hx : x ∈ ssBall) :
    fluxVec B (fun y => u y - (v y + p y)) x -
      ssDiffFlux B M u v q x =
      (Matrix.toEuclideanLin (M x)) (ssGrad v x) + ssTurn (gradVec q x) -
        (Matrix.toEuclideanLin (B x)) (ssGrad v x + gradVec p x) := by
  unfold ssDiffFlux
  rw [ss_disk_flux_eq B u hx, ss_disk_flux_eq M v hx,
    ss_grad_eq v hx, ss_turn_grad]
  unfold fluxVec
  rw [ss_grad_error hu hv hp hx, map_sub]
  abel

private lemma ss_residual_integrable {B : Euc 2 → Mat 2}
    (hB : IsSmoothMat B) {w p : Euc 2 → ℝ} {F : Euc 2 → Euc 2}
    (hw : ContDiffOn ℝ ∞ w ssDisk)
    (hp : ContDiffOn ℝ ∞ p ssDisk)
    (hF : ContDiffOn ℝ ∞ F ssDisk) :
    IntegrableOn (fun x => inner ℝ (F x) (gradVec w x)) ssBall volume ∧
    IntegrableOn (ssResidual B w p F) ssBall volume := by
  have hg := (ss_grad_disk hw).continuousOn
  have hf := (ss_disk_flux_smooth hB hw).continuousOn
  have hi : IntegrableOn (fun x => inner ℝ (F x) (ssGrad w x)) ssBall volume :=
    ((hF.continuousOn.inner hg).integrableOn_compact
      ss_disk_compact).mono_set ss_ball_disk
  have ht : IntegrableOn
      (fun x => (p x) ^ 2 + ‖ssDiskFlux B w x - F x‖ ^ 2) ssBall volume :=
    (((hp.continuousOn.pow 2).add
      ((hf.sub hF.continuousOn).norm.pow 2)).integrableOn_compact
        ss_disk_compact).mono_set ss_ball_disk
  have hae : ∀ᵐ x ∂volume.restrict ssBall, x ∈ ssBall :=
    ae_restrict_mem ss_ball_open.measurableSet
  constructor
  · apply hi.congr
    filter_upwards [hae] with x hx
    rw [ss_grad_eq w hx]
  · apply ht.congr
    filter_upwards [hae] with x hx
    unfold ssResidual
    rw [ss_disk_flux_eq B w hx]

private lemma ss_elliptic_inner {B : Euc 2 → Mat 2}
    (hB : ∀ x ξ, (1 / 2 : ℝ) * ‖ξ‖ ^ 2 ≤ quadForm (B x) ξ)
    (w : Euc 2 → ℝ) (x : Euc 2) :
    (1 / 2 : ℝ) * ‖gradVec w x‖ ^ 2 ≤
      inner ℝ (fluxVec B w x) (gradVec w x) := by
  have h := hB x (gradVec w x)
  rw [ss_quad_inner] at h
  exact h.trans_eq (real_inner_comm _ _)

private noncomputable def ssBulk (A N : Euc 2 → Mat 2) (η : ℝ)
    (P Q : Euc 2 × Euc 2 → ℝ) (q : Euc 2 × Euc 2) : Euc 2 :=
  ssTurn (ssX Q q) -
    (Matrix.toEuclideanLin (A q.2 + η • N q.1)) (ssX P q)

private noncomputable def ssMismatch (A N M : Euc 2 → Mat 2) (η : ℝ)
    (v : Euc 2 → ℝ) (q : Euc 2 × Euc 2) : Euc 2 :=
  (Matrix.toEuclideanLin (M q.1)) (ssGrad v q.1) -
    (Matrix.toEuclideanLin (A q.2 + η • N q.1)) (ssGrad v q.1)

private noncomputable def ssLayer (A N : Euc 2 → Mat 2) (η : ℝ)
    (P Q : Euc 2 × Euc 2 → ℝ) (q : Euc 2 × Euc 2) : Euc 2 :=
  ssTurn (Q q • gradVec ssRho q.1) -
    (Matrix.toEuclideanLin (A q.2 + η • N q.1)) (P q • gradVec ssRho q.1)

private noncomputable def ssCost (A N M : Euc 2 → Mat 2) (η W : ℝ)
    (v : Euc 2 → ℝ) (P Q : Euc 2 × Euc 2 → ℝ) (q : Euc 2 × Euc 2) : ℝ :=
  (P q) ^ 2 +
    (‖ssBulk A N η P Q q‖ + ‖ssMismatch A N M η v q‖ +
      W * ‖ssLayer A N η P Q q‖) ^ 2

private lemma ss_profile_bound {L η : ℝ} {A N M : Euc 2 → Mat 2}
    (hs : IsSmoothMat A) (hn : IsSmoothParamMat N) (hm : IsSmoothMat M)
    {v : Euc 2 → ℝ} (hv : ContDiffOn ℝ ∞ v ssDisk)
    {P Q : Euc 2 × Euc 2 → ℝ} (hp : ssProfiles L A N M η v P Q)
    (W : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ ssDisk, ∀ z : Euc 2, ‖z‖ ≤ L →
      ssCost A N M η W v P Q (x, z) ≤ C := by
  let B := fun q : Euc 2 × Euc 2 => A q.2 + η • N q.1
  have hB (i j : Fin 2) :
      ContDiffOn ℝ ∞ (fun q => B q i j) ssSlab := by
    change ContDiffOn ℝ ∞
      (fun q : Euc 2 × Euc 2 => A q.2 i j + η * N q.1 i j) ssSlab
    exact (((hs i j).comp contDiff_snd).add
      (contDiff_const.mul ((hn i j).comp contDiff_fst))).contDiffOn
  have hM (i j : Fin 2) :
      ContDiffOn ℝ ∞ (fun q : Euc 2 × Euc 2 => M q.1 i j) ssSlab :=
    ((hm i j).comp contDiff_fst).contDiffOn
  have hg : ContDiffOn ℝ ∞ (fun q : Euc 2 × Euc 2 => ssGrad v q.1) ssSlab :=
    (ss_grad_disk hv).comp contDiff_fst.contDiffOn (fun _ h => h.1)
  have hr : ContDiffOn ℝ ∞
      (fun q : Euc 2 × Euc 2 => gradVec ssRho q.1) ssSlab := by
    have hg' : ContDiff ℝ ∞ (gradVec ssRho) :=
      ss_smooth_vec.mpr (ss_grad_coord_smooth ss_rho_smooth)
    exact (hg'.comp contDiff_fst).contDiffOn
  have ht {f : Euc 2 × Euc 2 → Euc 2} (hf : ContDiffOn ℝ ∞ f ssSlab) :
      ContDiffOn ℝ ∞ (fun q => ssTurn (f q)) ssSlab :=
    ssTurn.toContinuousLinearMap.contDiff.comp_contDiffOn hf
  have hxP : ContDiffOn ℝ ∞ (ssX P) ssSlab :=
    ss_part_smooth hp.1 _
  have hxQ : ContDiffOn ℝ ∞ (ssX Q) ssSlab :=
    ss_part_smooth hp.2.1 _
  have he : ContDiffOn ℝ ∞ (ssBulk A N η P Q) ssSlab :=
    (ht hxQ).sub (ss_act_smooth hB hxP)
  have hd : ContDiffOn ℝ ∞ (ssMismatch A N M η v) ssSlab :=
    (ss_act_smooth hM hg).sub (ss_act_smooth hB hg)
  have hf : ContDiffOn ℝ ∞ (ssLayer A N η P Q) ssSlab :=
    (ht (hp.2.1.smul hr)).sub (ss_act_smooth hB (hp.1.smul hr))
  have hc : ContinuousOn (ssCost A N M η W v P Q) ssSlab :=
    (hp.1.continuousOn.pow 2).add
      (((he.continuousOn.norm.add hd.continuousOn.norm).add
        (continuousOn_const.mul hf.continuousOn.norm)).pow 2)
  let S := ssDisk ×ˢ Metric.closedBall (0 : Euc 2) L
  have hS : IsCompact S := ss_disk_compact.prod (isCompact_closedBall _ _)
  have hsub : S ⊆ ssSlab := fun _ h => ⟨h.1, Set.mem_univ _⟩
  obtain ⟨K, hK⟩ := hS.exists_bound_of_continuousOn (hc.mono hsub)
  refine ⟨|K| + 1, by positivity, ?_⟩
  intro x hx z hz
  have hzc : z ∈ Metric.closedBall (0 : Euc 2) L := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have h := hK (x, z) ⟨hx, hzc⟩
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (by linarith [le_abs_self K]))

private lemma ss_flux_algebra (B M : Mat 2) (g X Y Z T p q : Euc 2)
    (a b t : ℝ)
    (hc : (Matrix.toEuclideanLin B) (g + Z) =
      (Matrix.toEuclideanLin M) g + ssTurn T) :
    (Matrix.toEuclideanLin M) g +
        ssTurn ((t * a) • Y + a • T + b • q) -
        (Matrix.toEuclideanLin B) (g + ((t * a) • X + a • Z + b • p)) =
      (t * a) • (ssTurn Y - (Matrix.toEuclideanLin B) X) +
        (1 - a) • ((Matrix.toEuclideanLin M) g - (Matrix.toEuclideanLin B) g) +
        b • (ssTurn q - (Matrix.toEuclideanLin B) p) := by
  rw [map_add] at hc
  have ht : ssTurn T = (Matrix.toEuclideanLin B) g +
      (Matrix.toEuclideanLin B) Z - (Matrix.toEuclideanLin M) g := by
    rw [hc]
    abel
  simp only [map_add, map_smul, ht, smul_sub, smul_add, sub_smul, one_smul]
  abel

private lemma ss_cost_inequality (E D G : Euc 2)
    {a b t W : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : |b| ≤ W)
    (p : ℝ) :
    (t * (a * p)) ^ 2 +
      ‖(t * a) • E + (1 - a) • D + b • G‖ ^ 2 ≤
      p ^ 2 + (‖E‖ + ‖D‖ + W * ‖G‖) ^ 2 := by
  have hta : 0 ≤ t * a := mul_nonneg ht ha
  have hta' : t * a ≤ 1 := (mul_le_of_le_one_right ht ha').trans ht'
  have h1 : ‖(t * a) • E‖ ≤ ‖E‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hta]
    exact mul_le_of_le_one_left (norm_nonneg _) hta'
  have h2 : ‖(1 - a) • D‖ ≤ ‖D‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - a)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have h3 : ‖b • G‖ ≤ W * ‖G‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have ht0 : |t * (a * p)| ≤ |p| := by
    rw [← mul_assoc, abs_mul, abs_of_nonneg hta]
    exact mul_le_of_le_one_left (abs_nonneg _) hta'
  have ht1 := pow_le_pow_left₀ (abs_nonneg _) ht0 2
  rw [sq_abs, sq_abs] at ht1
  apply add_le_add ht1
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)

private lemma ss_cost_interior (E D G : Euc 2)
    {t W : ℝ} (hW : 0 ≤ W) (p : ℝ) :
    (t * (1 * p)) ^ 2 +
      ‖(t * 1) • E + (1 - (1 : ℝ)) • D + (0 : ℝ) • G‖ ^ 2 ≤
      t ^ 2 * (p ^ 2 + (‖E‖ + ‖D‖ + W * ‖G‖) ^ 2) := by
  simp only [one_mul, mul_one, sub_self, zero_smul, add_zero,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_add]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  linarith [norm_nonneg D, mul_nonneg hW (norm_nonneg G)]

private lemma ss_residual_formula {L R η : ℝ}
    {A N M : Euc 2 → Mat 2} (hR : 0 < R)
    (hA : IsHexPeriodic L A)
    {u v : Euc 2 → ℝ}
    (hu : ContDiffOn ℝ ∞ u ssDisk) (hv : ContDiffOn ℝ ∞ v ssDisk)
    {P Q : Euc 2 × Euc 2 → ℝ} (h : ssProfiles L A N M η v P Q)
    {x : Euc 2} (hx : x ∈ ssBall) (n m : ℤ) :
    let z := R • x - L • hexLatticeVec n m
    let k := (x, z)
    let a := zeta0 (R * ssRho x)
    let b := deriv zeta0 (R * ssRho x)
    let B := fun y : Euc 2 => A (R • y) + η • N y
    let p := ssCut R P
    let q := ssCut R Q
    let w := fun y => u y - (v y + p y)
    ssResidual B w p (ssDiffFlux B M u v q) x =
      (R⁻¹ * (a * P k)) ^ 2 +
      ‖(R⁻¹ * a) • ssBulk A N η P Q k +
        (1 - a) • ssMismatch A N M η v k +
        b • ssLayer A N η P Q k‖ ^ 2 := by
  intro z k a b B p q w
  have ha : A (R • x) = A z := by
    have ht := hA z n m
    simpa only [z, sub_add_cancel] using ht
  have hb : B x = A z + η • N x := by
    unfold B
    rw [ha]
  have hp : p x = R⁻¹ * (a * P k) := by
    have ht := h.2.2.1 x z n m
    have he : P (x, R • x) = P k := by
      simpa only [k, z, sub_add_cancel] using ht
    change R⁻¹ * (a * P (x, R • x)) = _
    rw [he]
  have hgp : gradVec p x =
      (R⁻¹ * a) • ssX P k + a • ssZ P k +
        b • (P k • gradVec ssRho x) :=
    ss_cut_grad hR h.1 h.2.2.1 hx n m
  have hgq : gradVec q x =
      (R⁻¹ * a) • ssX Q k + a • ssZ Q k +
        b • (Q k • gradVec ssRho x) :=
    ss_cut_grad hR h.2.1 h.2.2.2.1 hx n m
  have he := ss_residual_identity (B := B) (M := M) (q := q)
    hu hv (ss_cut_smooth hR h.1) hx
  change fluxVec B w x - ssDiffFlux B M u v q x =
    (Matrix.toEuclideanLin (M x)) (ssGrad v x) + ssTurn (gradVec q x) -
      (Matrix.toEuclideanLin (B x)) (ssGrad v x + gradVec p x) at he
  rw [hgp, hgq, hb] at he
  have hc := h.2.2.2.2 x hx z
  have halg := ss_flux_algebra (A z + η • N x) (M x) (ssGrad v x)
    (ssX P k) (ssX Q k) (ssZ P k) (ssZ Q k)
    (P k • gradVec ssRho x) (Q k • gradVec ssRho x) a b R⁻¹ hc
  unfold ssResidual
  rw [hp, he, halg]
  rfl

private lemma ss_strip_inside {R : ℝ} (hR : 4 < R)
    {x : Euc 2} (hx : x ∈ Metric.ball (0 : Euc 2) (1 - 2 * R⁻¹)) :
    2 < R * ssRho x := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hr : 0 < R := by linarith
  have hi : 0 < R⁻¹ := inv_pos.mpr hr
  have hn : ‖x‖ < 1 := by linarith
  have hsq : ‖x‖ ^ 2 ≤ ‖x‖ := by
    nlinarith [norm_nonneg x]
  have ht : 2 * R⁻¹ < ssRho x := by
    unfold ssRho
    linarith
  have hh := mul_lt_mul_of_pos_left ht hr
  rwa [show R * (2 * R⁻¹) = 2 by
    rw [mul_left_comm, mul_inv_cancel₀ hr.ne', mul_one]] at hh

private lemma ss_residual_bounds {L R η W C : ℝ}
    {A N M : Euc 2 → Mat 2}
    (hL : 1 ≤ L) (hR : 4 * L < R)
    (hA : IsHexPeriodic L A)
    {u v : Euc 2 → ℝ}
    (hu : ContDiffOn ℝ ∞ u ssDisk) (hv : ContDiffOn ℝ ∞ v ssDisk)
    {P Q : Euc 2 × Euc 2 → ℝ} (h : ssProfiles L A N M η v P Q)
    (hW : 0 < W) (hw : ∀ s : ℝ, 0 ≤ s → |deriv zeta0 s| ≤ W)
    (hc : ∀ x ∈ ssDisk, ∀ z : Euc 2, ‖z‖ ≤ L →
      ssCost A N M η W v P Q (x, z) ≤ C) :
    let B := fun y : Euc 2 => A (R • y) + η • N y
    let p := ssCut R P
    let q := ssCut R Q
    let w := fun y => u y - (v y + p y)
    let T := ssResidual B w p (ssDiffFlux B M u v q)
    ∀ x ∈ ssBall, T x ≤ C ∧
      (x ∈ Metric.ball (0 : Euc 2) (1 - 2 * R⁻¹) → T x ≤ R⁻¹ ^ 2 * C) := by
  intro B p q w T x hx
  have hR4 : 4 < R := by linarith
  have hr : 0 < R := by linarith
  have ht : 0 ≤ R⁻¹ := (inv_pos.mpr hr).le
  have ht' : R⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hr]
    linarith
  obtain ⟨n, m, hz⟩ := ss_fast_reduce (by linarith : 0 < L) (R • x)
  let z := R • x - L • hexLatticeVec n m
  let k := (x, z)
  let E := ssBulk A N η P Q k
  let D := ssMismatch A N M η v k
  let G := ssLayer A N η P Q k
  let a := zeta0 (R * ssRho x)
  let b := deriv zeta0 (R * ssRho x)
  have hc' : (P k) ^ 2 + (‖E‖ + ‖D‖ + W * ‖G‖) ^ 2 ≤ C :=
    hc x (ss_ball_disk hx) z hz
  have he : T x = (R⁻¹ * (a * P k)) ^ 2 +
      ‖(R⁻¹ * a) • E + (1 - a) • D + b • G‖ ^ 2 :=
    ss_residual_formula hr hA hu hv h hx n m
  have ha := zeta0_props.2.1 (R * ssRho x)
  have hρ : 0 ≤ ssRho x := by
    have hn : ‖x‖ < 1 := by
      change x ∈ Metric.ball (0 : Euc 2) 1 at hx
      rwa [Metric.mem_ball, dist_zero_right] at hx
    unfold ssRho
    nlinarith [norm_nonneg x]
  have hb : |b| ≤ W := hw _ (mul_nonneg hr.le hρ)
  rw [he]
  constructor
  · exact (ss_cost_inequality E D G ht ht' ha.1 ha.2 hb (P k)).trans hc'
  · intro hi
    have hs := ss_strip_inside hR4 hi
    have ha1 : a = 1 := zeta0_props.2.2.2 _ hs.le
    have hb0 : b = 0 := ss_zeta_deriv_zero hs
    rw [ha1, hb0]
    exact (ss_cost_interior E D G hW.le (P k)).trans
      (mul_le_mul_of_nonneg_left hc' (sq_nonneg _))

private lemma ss_ball_volume (r : ℝ) (hr : 0 < r) :
    (volume (Metric.ball (0 : Euc 2) r)).toReal =
      r ^ 2 * (volume ssBall).toReal := by
  unfold ssBall
  rw [Measure.addHaar_ball]
  · simp [finrank_euclideanSpace, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal, hr.le, pow_nonneg hr.le]
  all_goals positivity

private lemma ss_integral_split {U V : Set (Euc 2)}
    (hV : MeasurableSet V) (hsub : V ⊆ U)
    {f : Euc 2 → ℝ} (hf : IntegrableOn f U volume) :
    (∫ x in U, f x) = (∫ x in U \ V, f x) + ∫ x in V, f x := by
  have hd : Disjoint (U \ V) V := disjoint_sdiff_left
  have he : U \ V ∪ V = U := by
    ext x
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hsub h
    · intro hx
      by_cases h : x ∈ V
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
  have hi := setIntegral_union hd hV
    (hf.mono_set (show U \ V ⊆ U from fun _ hx => hx.1))
    (hf.mono_set hsub)
  rw [he] at hi
  exact hi

private lemma ss_strip_integral {R C : ℝ} (hR : 4 < R) (hC : 0 < C)
    {T : Euc 2 → ℝ} (hi : IntegrableOn T ssBall volume)
    (hb : ∀ x ∈ ssBall, T x ≤ C ∧
      (x ∈ Metric.ball (0 : Euc 2) (1 - 2 * R⁻¹) → T x ≤ R⁻¹ ^ 2 * C)) :
    (∫ x in ssBall, T x) ≤ 5 * C * (volume ssBall).toReal * R⁻¹ := by
  let t := R⁻¹
  let V := Metric.ball (0 : Euc 2) (1 - 2 * t)
  let S := ssBall \ V
  let μ := (volume ssBall).toReal
  have hr : 0 < R := by linarith
  have ht : 0 < t := inv_pos.mpr hr
  have ht4 : t < 1 / 4 := by
    change R⁻¹ < 1 / 4
    rw [← one_div, div_lt_div_iff₀ hr (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hμ : 0 ≤ μ := ENNReal.toReal_nonneg
  have hV : MeasurableSet V := measurableSet_ball
  have hS : MeasurableSet S := ss_ball_open.measurableSet.diff hV
  have hv : V ⊆ ssBall := by
    intro x hx
    change x ∈ Metric.ball (0 : Euc 2) (1 - 2 * t) at hx
    change x ∈ Metric.ball (0 : Euc 2) 1
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    linarith
  have hs : S ⊆ ssBall := fun _ h => h.1
  have hfin : volume ssBall ≠ ⊤ := measure_ball_lt_top.ne
  have h1 : IntegrableOn (fun _ : Euc 2 => (1 : ℝ)) ssBall volume :=
    integrableOn_const hfin
  have hvol : μ = (volume S).toReal + (volume V).toReal := by
    have h := ss_integral_split hV hv h1
    simpa only [setIntegral_const, Measure.real, smul_eq_mul, mul_one,
      S, μ] using h
  have hvvol : (volume V).toReal = (1 - 2 * t) ^ 2 * μ :=
    ss_ball_volume _ (by linarith)
  have hsvol : (volume S).toReal ≤ 4 * t * μ := by
    rw [hvvol] at hvol
    linarith only [hvol, mul_nonneg (sq_nonneg t) hμ]
  have hvvol' : (volume V).toReal ≤ μ := by
    linarith [show 0 ≤ (volume S).toReal from ENNReal.toReal_nonneg]
  have hcs : IntegrableOn (fun _ : Euc 2 => C) S volume :=
    (show IntegrableOn (fun _ : Euc 2 => C) ssBall volume from
      integrableOn_const hfin).mono_set hs
  have hcv : IntegrableOn (fun _ : Euc 2 => t ^ 2 * C) V volume :=
    (show IntegrableOn (fun _ : Euc 2 => t ^ 2 * C) ssBall volume from
      integrableOn_const hfin).mono_set hv
  have hsi : (∫ x in S, T x) ≤ (volume S).toReal * C := by
    have h := setIntegral_mono_on (hi.mono_set hs) hcs hS
      (fun x hx => (hb x (hs hx)).1)
    simpa only [setIntegral_const, Measure.real, smul_eq_mul] using h
  have hvi : (∫ x in V, T x) ≤ (volume V).toReal * (t ^ 2 * C) := by
    have h := setIntegral_mono_on (hi.mono_set hv) hcv hV
      (fun x hx => (hb x (hv hx)).2 hx)
    simpa only [setIntegral_const, Measure.real, smul_eq_mul] using h
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have hs' := hsi.trans (mul_le_mul_of_nonneg_right hsvol hC.le)
  have hv' := hvi.trans (mul_le_mul hvvol'
    (mul_le_mul_of_nonneg_right ht2 hC.le) (by positivity) hμ)
  rw [ss_integral_split hV hv hi]
  change (∫ x in S, T x) + (∫ x in V, T x) ≤ 5 * C * μ * t
  linarith only [hs', hv']

private lemma ss_residual_constant {L C : ℝ} (hL : 1 ≤ L) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 4 * L < R →
      5 * C * (volume ssBall).toReal * R⁻¹ ≤ K ^ 2 * (L / R) := by
  let d := 5 * C * (volume ssBall).toReal
  have hd : 0 ≤ d := by
    unfold d
    positivity
  refine ⟨d + 1, by positivity, ?_⟩
  intro R hR
  have hr : 0 < R := by linarith
  have h1 : d ≤ (d + 1) ^ 2 := by nlinarith
  have h2 : d ≤ (d + 1) ^ 2 * L :=
    h1.trans (le_mul_of_one_le_right (sq_nonneg _) hL)
  rw [div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (inv_pos.mpr hr).le

set_option maxHeartbeats 1600000 in
private lemma ss_expansion_with_streams
    {L : ℝ} (hL : 1 ≤ L)
    {A N M : Euc 2 → Mat 2} {η : ℝ}
    (hs : IsSmoothMat A) (hn : IsSmoothParamMat N)
    (hM : IsSmoothMat M)
    (hB : ∀ p : Euc 2, ssMedium L (fun z => A z + η • N p))
    (hstream : ssStreams L A N M η) :
    ssApproximation L A η N M := by
  intro v hv hvs _
  obtain ⟨P, Q, hprof⟩ := ss_make_profiles hstream hv
  obtain ⟨W, hW, hw⟩ := ss_zeta_deriv_bound
  obtain ⟨C, hC, hc⟩ := ss_profile_bound hs hn hM hv hprof W
  obtain ⟨K, hK, hk⟩ := ss_residual_constant hL hC
  have hAper : IsHexPeriodic L A := by
    intro z n m
    have h := (hB 0).2.1 z n m
    exact add_right_cancel h
  refine ⟨K, hK, ?_⟩
  intro R hR B u hu hus _
  have hR4 : 4 < R := by linarith
  have hr : 0 < R := by linarith
  let p := ssCut R P
  let q := ssCut R Q
  let w : Euc 2 → ℝ := fun y => u y - (v y + p y)
  let F := ssDiffFlux B M u v q
  have hp : ContDiff ℝ ∞ p := ss_cut_smooth hr hprof.1
  have hq : ContDiff ℝ ∞ q := ss_cut_smooth hr hprof.2.1
  have hBs : IsSmoothMat B := by
    intro i j
    change ContDiff ℝ ∞
      (fun x : Euc 2 => A (R • x) i j + η * N x i j)
    have hscale : ContDiff ℝ ∞ (fun x : Euc 2 => R • x) :=
      (show ContDiff ℝ ∞ (fun _ : Euc 2 => R) from contDiff_const).smul
        (show ContDiff ℝ ∞ (fun x : Euc 2 => x) from contDiff_id)
    exact ((hs i j).comp hscale).add (contDiff_const.mul (hn i j))
  have hBe : ∀ x ξ, (1 / 2 : ℝ) * ‖ξ‖ ^ 2 ≤ quadForm (B x) ξ := by
    intro x ξ
    exact ((hB x).2.2.2 (R • x) ξ).1
  have hF : ContDiffOn ℝ ∞ F ssDisk :=
    ss_diff_flux_smooth hBs hM hu hv hq
  have hdiv : ∀ x ∈ ssBall, divVec F x = 0 :=
    ss_diff_flux_div hBs hM hu hv hq hus hvs
  have hws : ContDiffOn ℝ ∞ w ssDisk :=
    hu.sub (hv.add hp.contDiffOn)
  obtain ⟨hi, hres⟩ := ss_residual_integrable hBs hws hp.contDiffOn hF
  have hb : ∀ x ∈ ssBall, ssResidual B w p F x ≤ C ∧
      (x ∈ Metric.ball (0 : Euc 2) (1 - 2 * R⁻¹) →
        ssResidual B w p F x ≤ R⁻¹ ^ 2 * C) :=
    ss_residual_bounds hL hR hAper hu hv hprof hW hw hc
  have hbound : (∫ x in ssBall, ssResidual B w p F x) ≤ K ^ 2 * (L / R) :=
    (ss_strip_integral hR4 hC hres hb).trans (hk R hR)
  refine ⟨p, F, hp.contDiffOn, ss_cut_boundary R P, hF, hdiv,
    ?_, hi, hres, hbound⟩
  intro x _
  exact ss_elliptic_inner hBe w x

private lemma ss_periodic_expansion (hPDE : ClassicalEllipticPDE)
    {L : ℝ} (hL : 1 ≤ L)
    {A N : Euc 2 → Mat 2} {η : ℝ}
    (hs : IsSmoothMat A) (hn : IsSmoothParamMat N)
    (hB : ∀ p : Euc 2, ssMedium L (fun z => A z + η • N p))
    (hχ : ∀ ξ : Euc 2,
      ∃ χ : Euc 2 × Euc 2 → ℝ, ContDiff ℝ ∞ χ ∧
        ∀ p : Euc 2, IsHexPeriodic L (fun z => χ (p, z)) ∧
          (∫ z in hexCell L, χ (p, z)) = 0 ∧
          ∀ z : Euc 2, divVec (fun w => (Matrix.toEuclideanLin (A w + η • N p))
            (ξ + gradVec (fun u => χ (p, u)) w)) z = 0) :
    let M : Euc 2 → Mat 2 := fun x =>
      homMatrix hPDE L (fun z => A z + η • N x)
    IsSmoothMat M ∧ ssApproximation L A η N M := by
  have hL0 : 0 < L := by linarith
  have hM := ss_hom_smooth hPDE hL0 hs hn hB hχ
  have hstream := ss_stream_family hPDE hL0 hs hn hB hχ hM
  exact ⟨hM, ss_expansion_with_streams hL hs hn hM hB hstream⟩

private lemma ss_cell_estimates (hPDE : ClassicalEllipticPDE)
    {L : ℝ} (hL : 1 ≤ L)
    {A : Euc 2 → Mat 2} (hs : IsSmoothMat A) (hp : IsHexPeriodic L A)
    (hsym : ∀ z, (A z).IsSymm) (hd : ∀ z, matOpNorm (A z - 1) ≤ 1 / 8)
    {N : Euc 2 → Mat 2} (hn : IsSmoothParamMat N)
    (hns : ∀ p, (N p).IsSymm) (hnb : ∀ p, matOpNorm (N p) ≤ 1)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8)
    (hχ : ∀ ξ : Euc 2,
      ∃ χ : Euc 2 × Euc 2 → ℝ, ContDiff ℝ ∞ χ ∧
        ∀ p : Euc 2, IsHexPeriodic L (fun z => χ (p, z)) ∧
          (∫ z in hexCell L, χ (p, z)) = 0 ∧
          ∀ z : Euc 2, divVec (fun w => (Matrix.toEuclideanLin (A w + η • N p))
            (ξ + gradVec (fun u => χ (p, u)) w)) z = 0) :
    let M : Euc 2 → Mat 2 := fun x =>
      homMatrix hPDE L (fun z => A z + η • N x)
    IsSmoothMat M ∧ IsSymmElliptic M (1 / 2) 2 ∧ ssApproximation L A η N M := by
  have hL0 : 0 < L := by linarith
  have hB (p : Euc 2) : ssMedium L (fun z => A z + η • N p) :=
    ss_shift_medium hs hp hsym hd (hns p) (hnb p) hη hη'
  obtain ⟨hM, ha⟩ := ss_periodic_expansion hPDE hL hs hn hB hχ
  refine ⟨hM, ⟨?_, ?_⟩, ha⟩
  · intro x
    exact (ss_hom_elliptic hPDE hL0 (hB x)).1
  · intro x ξ
    exact (ss_hom_elliptic hPDE hL0 (hB x)).2 ξ

private lemma ss_approximation_error
    {L : ℝ} (hL : 1 ≤ L)
    {A N M : Euc 2 → Mat 2} {η : ℝ}
    (ha : ssApproximation L A η N M)
    {v : Euc 2 → ℝ}
    (hv : ContDiffOn ℝ ∞ v (Metric.closedBall (0 : Euc 2) 1))
    (hsol : IsClassicalEllipticSol M (Metric.ball (0 : Euc 2) 1) v)
    (hbd : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, v x = x 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 4 * L < R →
      let B : Euc 2 → Mat 2 := fun x => A (R • x) + η • N x
      ∀ u : Euc 2 → ℝ,
        ContDiffOn ℝ ∞ u (Metric.closedBall (0 : Euc 2) 1) →
        IsClassicalEllipticSol B (Metric.ball (0 : Euc 2) 1) u →
        (∀ x ∈ Metric.sphere (0 : Euc 2) 1, u x = x 0) →
        ballL2Norm 1 (fun x => u x - v x) ≤ C * Real.sqrt (L / R) := by
  obtain ⟨K, hK, hk⟩ := ha v hv hsol hbd
  refine ⟨6 * K, by positivity, ?_⟩
  intro R hR B u hu hus hub
  have hL' : 0 < L := by linarith
  have hR' : 0 < R := by linarith
  obtain ⟨p, F, hp, hpb, hF, hdiv, he, hi, hres, hb⟩ :=
    hk R hR u hu hus hub
  apply ss_energy_estimate (A := B) (p := p) (F := F) hK
    (div_pos hL' hR') hu hv hp _ hF hdiv he hi hres hb
  intro x hx
  rw [hub x hx, hbd x hx, hpb x hx]
  ring

private lemma ss_r_small {r : ℝ} (hr : r < (2 : ℝ) ^ (-(100 : ℤ))) :
    r < 1 / 1024 := by
  apply lt_trans hr
  norm_num

/-- **Proposition 6.1 (`prop:single-scale`)**: Direct single-scale homogenization and
maximum-principle barrier on the unit disk `B_1(0) ⊆ ℝ²`. -/
theorem prop_single_scale (hPDE : ClassicalEllipticPDE) :
    ∃ η_ss : ℝ, 0 < η_ss ∧ η_ss < 1 / 8 ∧
    ∀ (L₀ : ℝ), 1 ≤ L₀ →
    ∀ (A₀ : Euc 2 → Mat 2),
      IsSmoothMat A₀ → IsHexPeriodic L₀ A₀ → IsD6Invariant A₀ →
      (∀ z, (A₀ z).IsSymm) → (∀ z, matOpNorm (A₀ z - 1) ≤ 1 / 8) →
    ∀ (η r₀ : ℝ), 0 < η → η ≤ η_ss → 0 < r₀ → r₀ < (2 : ℝ) ^ (-(100 : ℤ)) →
      ∃ (α_pos : ℝ) (v_hom : Euc 2 → ℝ) (C' : ℝ),
        ContDiffOn ℝ ∞ v_hom (Metric.closedBall (0 : Euc 2) 1) ∧
        (1 / 2 : ℝ) * η ≤ 1 - α_pos ∧ 1 - α_pos ≤ 2 * η ∧ 0 < C' ∧
        (2 : ℝ) ^ (-(9 : ℤ)) * r₀ ^ α_pos ≤
          Real.sqrt ((volume (Metric.ball (0 : Euc 2) (32 * r₀))).toReal⁻¹ *
            (∫ x in Metric.ball (0 : Euc 2) (32 * r₀), (v_hom x) ^ 2)) ∧
        ∀ (R : ℝ), 4 * L₀ < R →
          let A_per : Euc 2 → Mat 2 :=
            fun x => A₀ (R • x) + η • (zetaBump r₀ (‖x‖ / 2) • radialMatVec x)
          ∀ (v_per : Euc 2 → ℝ),
            ContDiffOn ℝ ∞ v_per (Metric.closedBall (0 : Euc 2) 1) →
            IsClassicalEllipticSol A_per (Metric.ball (0 : Euc 2) 1) v_per →
            (∀ x ∈ Metric.sphere (0 : Euc 2) 1, v_per x = x 0) →
            ballL2Norm 1 (fun x => v_per x - v_hom x) ≤ C' * Real.sqrt (L₀ / R) := by
  obtain ⟨C, hC, hom⟩ := hom_perturbation_D6 hPDE
  obtain ⟨t, D, ht, ht', hD, modes⟩ :=
    exists_scale_invariant_modes (200 * C) (by positivity)
  obtain ⟨s, hs, outer⟩ := ss_outer_uniform hPDE
  let ηss := min t (min s (1 / 16 : ℝ))
  have hηss : 0 < ηss := lt_min ht (lt_min hs (by norm_num))
  have hηss' : ηss < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) ht'
  refine ⟨ηss, hηss, hηss', ?_⟩
  intro L hL A hAs hAp hAd hAsym hAb η r hη hη' hr hr'
  have hL0 : 0 < L := by linarith
  have hηt : η ≤ t := le_trans hη' (min_le_left _ _)
  have hηs : η ≤ s :=
    le_trans hη' (le_trans (min_le_right _ _) (min_le_left _ _))
  have hη16 : η ≤ 1 / 16 :=
    le_trans hη' (le_trans (min_le_right _ _) (min_le_right _ _))
  have hη8 : η ≤ 1 / 8 := by linarith
  have habs : |η| ≤ 1 / 8 := by rwa [abs_of_pos hη]
  have hr1024 := ss_r_small hr'
  have hr16 : r < 1 / 16 := by linarith
  obtain ⟨a, c, ha, hc, hhom, hpert, hang⟩ :=
    hom L hL0 A hAs hAp hAd hAsym (1 / 8) (by norm_num) le_rfl hAb
  have ha' : a ∈ Set.Icc (7 / 8 : ℝ) (9 / 8) := by
    constructor <;> linarith [ha.1, ha.2]
  have hc' : c ∈ Set.Icc (15 / 16 : ℝ) (17 / 16) := by
    constructor <;> linarith [hc.1, hc.2]
  have hflip : ∀ q : ℝ, |q| ≤ 1 / 8 → ∀ θ : ℝ,
      reflS * ssBar hPDE L A q θ * reflS.transpose =
        ssBar hPDE L A q (-θ) := by
    intro q hq
    exact ss_bar_reflection hPDE L A q (hang q hq).2.2.2.1
  let B := ssBar hPDE L A η
  have hBs : ∀ i j : Fin 2, ContDiff ℝ ∞ (fun θ => B θ i j) :=
    (hang η habs).1
  have hBsym : ∀ θ, (B θ).IsSymm :=
    (hang η habs).2.1
  have hBper : ∀ θ, B (θ + 2 * Real.pi) = B θ :=
    (hang η habs).2.2.1
  have hBpi : ∀ θ, B (Real.pi - θ) = B (-θ) := by
    intro θ
    unfold B ssBar
    rw [ss_radial_pi_sub]
  obtain ⟨hrr, hrt, htt, hrrp, http, hrtp, hbds⟩ :=
    ss_polar_estimates hC (B := B) (a := a) (c := c) (η := η)
      hBs hBper (hflip η habs) hBpi (hang η habs).2.2.2.2
  obtain ⟨m⟩ := modes (ssRR B) (ssRT B) (ssTT B) a c η
    ha' hc' ⟨hη, hηt⟩ hrr hrt htt hrrp http hrtp hbds
  have hmode := ss_positive_mode hBs hBsym hBper m
  have hαl : 4 / 5 ≤ m.α_pos := by linarith [m.hα_pos_gap.2]
  have hαu : m.α_pos ≤ 1 := by linarith [m.hα_pos_gap.1]
  obtain ⟨hn, hns, hnb⟩ := ss_N_props hr hr16
  have hχ := ss_cell_family hPDE hL0 hAs hAp hAsym hAb hn hns hnb hη hη8
  obtain ⟨hMs, hMe, hMapprox⟩ :=
    ss_cell_estimates hPDE hL hAs hAp hAsym hAb hn hns hnb hη hη8 hχ
  let M := ssMac hPDE L A η r
  have hMs' : IsSmoothMat M := hMs
  have hMe' : IsSymmElliptic M (1 / 2) 2 := hMe
  have hMref := ss_mac_reflection hPDE L A hη hη8 hr hr16 hflip
  obtain ⟨v, hv, hsol, hbd⟩ :=
    hPDE.dirichlet_ball_exists 1 (by norm_num) M hMs' hMe' 1
  have hbd' : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, v x = x 0 := by
    simpa only [one_mul] using hbd
  have hout := outer L hL0 A hAs hAp hAd hAsym hAb η hη hηs hη8
  have havg := ss_barrier_average hPDE (L := L) (A := A) (η := η)
    hr hr1024 hMs' hMe' hMref hv hsol hbd' hout hαl hαu m.hψ_pos_cmp hmode
  obtain ⟨K, hK, herr⟩ :=
    ss_approximation_error hL hMapprox hv hsol hbd'
  exact ⟨m.α_pos, v, K, hv, m.hα_pos_gap.1, m.hα_pos_gap.2, hK, havg, herr⟩

end AlmostPeriodicLipschitzFailure
