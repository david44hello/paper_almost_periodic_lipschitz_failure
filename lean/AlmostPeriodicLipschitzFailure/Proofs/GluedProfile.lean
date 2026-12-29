module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import AlmostPeriodicLipschitzFailure.Defs.Basic
public import AlmostPeriodicLipschitzFailure.Proofs.Dyadic
public import AlmostPeriodicLipschitzFailure.Proofs.HexMedia
public import AlmostPeriodicLipschitzFailure.Proofs.IBPAndPoincare
public import AlmostPeriodicLipschitzFailure.Proofs.MaxPrinciple
public import AlmostPeriodicLipschitzFailure.Proofs.HomPert
public import AlmostPeriodicLipschitzFailure.Proofs.Modes
public import AlmostPeriodicLipschitzFailure.Proofs.AnnularAvg
public import AlmostPeriodicLipschitzFailure.Proofs.Correctors
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

open scoped ContDiff RealInnerProductSpace
open Filter MeasureTheory Set Topology

namespace AlmostPeriodicLipschitzFailure

/-!
# Lemma 4.3: Explicitly Glued Two-Scale Profile and Summable Dyadic Residual
-/

private abbrev GPScalar := Euc 2 → ℝ
private abbrev GPVector := Euc 2 → Euc 2
private abbrev GPMatrix := Euc 2 → Mat 2

private def GPTest (R : ℝ) (φ : GPScalar) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ Metric.ball (0 : Euc 2) R

private noncomputable def gpWork (R : ℝ) (A : GPMatrix) (u φ : GPScalar) : ℝ :=
  ∫ y in Metric.ball (0 : Euc 2) R, inner ℝ (fluxVec A u y) (gradVec φ y)

private noncomputable def gpShellWork (r : ℝ) (F : GPVector) (φ : GPScalar) : ℝ :=
  ∫ y in closedAnnulus r (2 * r), inner ℝ (F y) (gradVec φ y)

private noncomputable def gpMass (r : ℝ) (F : GPVector) : ℝ :=
  Real.sqrt ((volume (closedAnnulus r (2 * r))).toReal⁻¹ *
    (∫ y in closedAnnulus r (2 * r), ‖F y‖ ^ 2))

private def GPGood (s R r : ℝ) (F : GPVector) : Prop :=
  s ≤ r ∧ 2 * r ≤ R ∧
  AEStronglyMeasurable F (volume.restrict (closedAnnulus r (2 * r))) ∧
  IntegrableOn (fun y => ‖F y‖ ^ 2) (closedAnnulus r (2 * r)) volume ∧
  ∀ y, y ∉ closedAnnulus r (2 * r) → F y = 0

private def GPResidual (s R M : ℝ) (P : GPScalar → ℝ) : Prop :=
  ∃ (N : ℕ) (ρ : Fin N → ℝ) (F : Fin N → GPVector),
    (∀ m, GPGood s R (ρ m) (F m)) ∧
    (∀ φ, GPTest R φ → P φ = ∑ m : Fin N, gpShellWork (ρ m) (F m) φ) ∧
    (∑ m : Fin N, gpMass (ρ m) (F m)) ≤ M

private lemma gpGood_smul {s t R r : ℝ} {F : GPVector}
    (h : GPGood t R r F) (hst : s ≤ t) (c : ℝ) :
    GPGood s R r (fun y => c • F y) := by
  obtain ⟨hr, hR, hm, hi, hs⟩ := h
  refine ⟨hst.trans hr, hR, ?_, ?_, ?_⟩
  · exact hm.const_smul c
  · simp only [norm_smul, mul_pow]
    exact hi.const_mul (‖c‖ ^ 2)
  · intro y hy
    change c • F y = 0
    rw [hs y hy, smul_zero]

private lemma gpShellWork_smul (r c : ℝ) (F : GPVector) (φ : GPScalar) :
    gpShellWork r (fun y => c • F y) φ = c * gpShellWork r F φ := by
  unfold gpShellWork
  simp only [real_inner_smul_left, integral_const_mul]

private lemma gpMass_smul (r c : ℝ) (hc : 0 ≤ c) (F : GPVector) :
    gpMass r (fun y => c • F y) = c * gpMass r F := by
  unfold gpMass
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow,
    integral_const_mul]
  rw [mul_left_comm, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma gpResidual_zero {s R M : ℝ} {P : GPScalar → ℝ}
    (hP : ∀ φ, GPTest R φ → P φ = 0) (hM : 0 ≤ M) :
    GPResidual s R M P := by
  refine ⟨0, Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro φ hφ
    simpa using hP φ hφ
  · simpa using hM

private lemma gpResidual_combine
    {s t R M₁ M₂ M c : ℝ} {P Q W : GPScalar → ℝ}
    (hp : GPResidual s R M₁ P) (hq : GPResidual t R M₂ Q)
    (hst : s ≤ t) (hc : 0 ≤ c)
    (hw : ∀ φ, GPTest R φ → W φ = P φ + c * Q φ)
    (hM : M₁ + c * M₂ ≤ M) :
    GPResidual s R M W := by
  obtain ⟨n, a, F, hf, hp', h₁⟩ := hp
  obtain ⟨m, b, G, hg, hq', h₂⟩ := hq
  let H : Fin m → GPVector := fun i y => c • G i y
  refine ⟨n + m, Fin.append a b, Fin.append F H, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i =>
      simpa using hf i
    | right i =>
      simpa [H] using gpGood_smul (hg i) hst c
  · intro φ hφ
    rw [hw φ hφ, hp' φ hφ, hq' φ hφ, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, H, gpShellWork_smul,
      Finset.mul_sum]
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, H, gpMass_smul _ _ hc,
      ← Finset.mul_sum]
    exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hc)).trans hM

private lemma gpContinuous_vec {f : GPVector}
    (h : ∀ i : Fin 2, Continuous (fun y => f y i)) : Continuous f := by
  have hp : Continuous (fun y : Euc 2 => fun i : Fin 2 => f y i) :=
    continuous_pi h
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hp

private lemma gpContinuous_grad {u : GPScalar} (hu : ContDiff ℝ ∞ u) :
    Continuous (gradVec u) := by
  apply gpContinuous_vec
  intro i
  change Continuous (fun y => fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ)))
  exact (hu.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma gpContinuous_flux {A : GPMatrix} {u : GPScalar}
    (hA : IsSmoothMat A) (hu : ContDiff ℝ ∞ u) :
    Continuous (fluxVec A u) := by
  apply gpContinuous_vec
  intro i
  change Continuous (fun y => ∑ j : Fin 2, A y i j * gradVec u y j)
  apply continuous_finsetSum
  intro j _
  exact (hA i j).continuous.mul
    ((EuclideanSpace.proj j : Euc 2 →L[ℝ] ℝ).continuous.comp (gpContinuous_grad hu))

private lemma gpIntegrable_ball {f : GPScalar} (hf : Continuous f) (R : ℝ) :
    IntegrableOn f (Metric.ball (0 : Euc 2) R) volume :=
  (hf.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Euc 2) R)).mono_set Metric.ball_subset_closedBall

private lemma gpIntegrable_work {A : GPMatrix} {u φ : GPScalar}
    (hA : IsSmoothMat A) (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ)
    (R : ℝ) :
    IntegrableOn (fun y => inner ℝ (fluxVec A u y) (gradVec φ y))
      (Metric.ball (0 : Euc 2) R) volume :=
  gpIntegrable_ball ((gpContinuous_flux hA hu).inner (gpContinuous_grad hφ)) R

private noncomputable def gpJoin (u v b : GPScalar) (c : ℝ) : GPScalar :=
  fun y => u y + c * (v y - b y)

private lemma gpJoin_smooth {u v b : GPScalar} (c : ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (gpJoin u v b c) :=
  hu.add (contDiff_const.mul (hv.sub hb))

private lemma gpGrad_join {u v b : GPScalar} (c : ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hb : ContDiff ℝ ∞ b)
    (y : Euc 2) :
    gradVec (gpJoin u v b c) y =
      gradVec u y + c • (gradVec v y - gradVec b y) := by
  have hdu := (hu.differentiable (by simp) y).hasFDerivAt
  have hdv := (hv.differentiable (by simp) y).hasFDerivAt
  have hdb := (hb.differentiable (by simp) y).hasFDerivAt
  have hd : HasFDerivAt (gpJoin u v b c)
      (fderiv ℝ u y + c • (fderiv ℝ v y - fderiv ℝ b y)) y :=
    hdu.add ((hdv.sub hdb).const_smul c)
  unfold gradVec
  rw [hd.fderiv]
  rfl

private lemma gpGrad_eq_of_eventuallyEq {u v : GPScalar} {y : Euc 2}
    (h : u =ᶠ[𝓝 y] v) : gradVec u y = gradVec v y := by
  have he : fderiv ℝ u y = fderiv ℝ v y := h.fderiv_eq
  unfold gradVec
  rw [he]

private lemma gpGrad_smul_of_eventuallyEq {u b : GPScalar} {y : Euc 2}
    {c : ℝ} (hb : ContDiff ℝ ∞ b)
    (h : u =ᶠ[𝓝 y] fun z => c * b z) :
    gradVec u y = c • gradVec b y := by
  rw [gpGrad_eq_of_eventuallyEq h]
  have hd : HasFDerivAt (fun z => c * b z) (c • fderiv ℝ b y) y :=
    ((hb.differentiable (by simp) y).hasFDerivAt.const_smul c)
  unfold gradVec
  rw [hd.fderiv]
  rfl

private lemma gpWork_join {A B : GPMatrix} {u v b φ : GPScalar}
    {R c : ℝ} (hA : IsSmoothMat A) (hB : IsSmoothMat B)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hb : ContDiff ℝ ∞ b)
    (hφ : ContDiff ℝ ∞ φ)
    (hagree : ∀ y : Euc 2, A y = B y ∨ gradVec u y = c • gradVec b y) :
    gpWork R A (gpJoin u v b c) φ =
      gpWork R B u φ + c * (gpWork R A v φ - gpWork R B b φ) := by
  have hiu := gpIntegrable_work hB hu hφ R
  have hiv := gpIntegrable_work hA hv hφ R
  have hib := gpIntegrable_work hB hb hφ R
  have his : Integrable
      (fun y => c * (inner ℝ (fluxVec A v y) (gradVec φ y) -
        inner ℝ (fluxVec B b y) (gradVec φ y)))
      (volume.restrict (Metric.ball (0 : Euc 2) R)) :=
    (hiv.sub hib).const_mul c
  unfold gpWork
  rw [← integral_sub hiv hib, ← integral_const_mul, ← integral_add hiu his]
  apply integral_congr_ae
  filter_upwards with y
  simp only [fluxVec, gpGrad_join c hu hv hb]
  rcases hagree y with he | he
  · rw [he]
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_sub_left,
      real_inner_smul_left]
  · rw [he]
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_sub_left,
      real_inner_smul_left]
    ring

private def GPCell (L : ℝ) (A : GPMatrix) (b : GPScalar) : Prop :=
  ContDiff ℝ ∞ b ∧
  (∃ χ : GPScalar, ContDiff ℝ ∞ χ ∧ IsHexPeriodic L χ ∧
    (∫ z in hexCell L, χ z) = 0 ∧ b = fun y => y 0 + χ y) ∧
  ∀ y, divVec (fluxVec A b) y = 0

private lemma gpCell_exists (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : GPMatrix} (hL : 0 < L) (hA : IsSmoothMat A)
    (hp : IsHexPeriodic L A) (he : IsSymmElliptic A (1 / 2) 2) :
    ∃ b, GPCell L A b := by
  obtain ⟨χ, hχ, hper, hmean, hsol⟩ :=
    hPDE.periodic_cell_exists L hL A hA hp he (EuclideanSpace.single 0 1)
  let p : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let b : GPScalar := fun y => y 0 + χ y
  have hb : ContDiff ℝ ∞ b := p.contDiff.add hχ
  have hg : ∀ y, gradVec b y = EuclideanSpace.single 0 1 + gradVec χ y := by
    intro y
    have hd : HasFDerivAt b (p + fderiv ℝ χ y) y :=
      p.hasFDerivAt.add (hχ.differentiable (by simp) y).hasFDerivAt
    ext i
    unfold gradVec
    rw [hd.fderiv]
    change (EuclideanSpace.single i (1 : ℝ)) (0 : Fin 2) +
        fderiv ℝ χ y (EuclideanSpace.single i 1) =
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) i +
        fderiv ℝ χ y (EuclideanSpace.single i 1)
    simp [eq_comm]
  refine ⟨b, hb, ⟨χ, hχ, hper, hmean, rfl⟩, ?_⟩
  have hf : fluxVec A b = fun y =>
      Matrix.toEuclideanLin (A y) (EuclideanSpace.single 0 1 + gradVec χ y) := by
    funext y
    unfold fluxVec
    rw [hg]
  rw [hf]
  exact hsol

private lemma gpCell_work {L R : ℝ} {A : GPMatrix} {b : GPScalar}
    (hR : 0 < R) (hA : IsSmoothMat A) (hb : GPCell L A b) :
    ∀ φ, GPTest R φ → gpWork R A b φ = 0 := by
  have hsol : IsClassicalEllipticSol A (Metric.ball (0 : Euc 2) R) b :=
    ⟨hb.1.contDiffOn, fun y _ => hb.2.2 y⟩
  have hi : IntegrableOn (fun y => b y ^ 2 + ‖gradVec b y‖ ^ 2)
      (Metric.ball (0 : Euc 2) R) volume :=
    gpIntegrable_ball ((hb.1.continuous.pow 2).add
      ((gpContinuous_grad hb.1).norm.pow 2)) R
  have hw := classical_to_weak_elliptic_sol hR hA hsol hi
  intro φ hφ
  exact hw.2 φ hφ.1 hφ.2.1 hφ.2.2

private lemma gpCell_drift {L : ℝ} {A : GPMatrix} {b : GPScalar}
    (hb : GPCell L A b) (x : Euc 2) :
    b (x + L • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = b x + L := by
  obtain ⟨χ, _, hp, _, rfl⟩ := hb.2.1
  have he : hexLatticeVec 1 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    simp only [hexLatticeVec, Int.cast_one, Int.cast_zero, one_smul,
      zero_smul, add_zero]
    ext i
    change (![1, 0] : Fin 2 → ℝ) i =
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) i
    fin_cases i <;> simp
  have h := hp x 1 0
  rw [he] at h
  have he₀ : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by
    simp
  simp only [h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀]
  ring

private lemma gpCell_segment {L : ℝ} {A : GPMatrix} {b : GPScalar}
    (hL : 0 < L) (hb : GPCell L A b) (x : Euc 2) :
    L ≤ ∫ t in Set.Ioc (0 : ℝ) L,
      ‖gradVec b (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ ^ 2 := by
  let e : Euc 2 := EuclideanSpace.single 0 1
  let p : ℝ → Euc 2 := fun t => x + t • e
  let D : ℝ → ℝ := fun t => fderiv ℝ b (p t) e
  have hp : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
  have hD : Continuous D :=
    ((hb.1.continuous_fderiv (by simp)).comp hp).clm_apply continuous_const
  have hd : ∀ t : ℝ, HasDerivAt (fun s => b (p s)) (D t) t := by
    intro t
    have hd₁ : HasDerivAt p e t := by
      simpa [p] using (((hasDerivAt_id' t).smul_const e).const_add x)
    exact (hb.1.differentiable (by simp) (p t)).hasFDerivAt.comp_hasDerivAt t hd₁
  have hI : (∫ t in (0 : ℝ)..L, D t) = L := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hD.intervalIntegrable _ _)]
    simp only [p, zero_smul, add_zero, e, gpCell_drift hb]
    ring
  rw [intervalIntegral.integral_of_le hL.le] at hI
  have hvol : volume.real (Set.Ioc (0 : ℝ) L) = L := by
    simp [Measure.real, Real.volume_Ioc, hL.le]
  have hiD : IntegrableOn D (Set.Ioc (0 : ℝ) L) volume :=
    (hD.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hi1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc (0 : ℝ) L) volume :=
    ((show Continuous (fun _ : ℝ => (1 : ℝ)) from continuous_const).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hg : Continuous (fun t => ‖gradVec b (p t)‖ ^ 2) :=
    ((gpContinuous_grad hb.1).comp hp).norm.pow 2
  have hig : IntegrableOn (fun t => ‖gradVec b (p t)‖ ^ 2)
      (Set.Ioc (0 : ℝ) L) volume :=
    (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  calc
    L = ∫ t in Set.Ioc (0 : ℝ) L, 2 * D t - 1 := by
      rw [integral_sub (hiD.const_mul 2) hi1, integral_const_mul,
        hI, setIntegral_const, hvol, smul_eq_mul]
      ring
    _ ≤ ∫ t in Set.Ioc (0 : ℝ) L, ‖gradVec b (p t)‖ ^ 2 := by
      apply integral_mono ((hiD.const_mul 2).sub hi1) hig
      intro t
      have hcoord : ‖gradVec b (p t) 0‖ ≤ ‖gradVec b (p t)‖ :=
        PiLp.norm_apply_le _ _
      have hle : D t ≤ ‖gradVec b (p t)‖ := by
        change gradVec b (p t) 0 ≤ _
        exact (le_abs_self _).trans hcoord
      change 2 * D t - 1 ≤ ‖gradVec b (p t)‖ ^ 2
      nlinarith [sq_nonneg (‖gradVec b (p t)‖ - 1)]

private lemma gpTranslated_ball {r R : ℝ} {g : GPScalar}
    (hg : Continuous g) (hgn : ∀ x, 0 ≤ g x)
    (v : Euc 2) (hv : r + ‖v‖ ≤ R) :
    (∫ x in Metric.ball (0 : Euc 2) r, g (x + v)) ≤
      ∫ x in Metric.ball (0 : Euc 2) R, g x := by
  have hsub : Metric.ball (0 : Euc 2) r ⊆ Metric.ball (-v) R := by
    intro x hx
    have hx' : ‖x‖ < r := by simpa [Metric.mem_ball] using hx
    rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]
    exact (norm_add_le x v).trans_lt (by linarith)
  have hc : Continuous (fun x => g (x + v)) :=
    hg.comp (continuous_id.add continuous_const)
  have hi : IntegrableOn (fun x => g (x + v)) (Metric.ball (-v) R) volume :=
    (hc.continuousOn.integrableOn_compact
      (isCompact_closedBall (-v) R)).mono_set Metric.ball_subset_closedBall
  calc
    (∫ x in Metric.ball (0 : Euc 2) r, g (x + v)) ≤
        ∫ x in Metric.ball (-v) R, g (x + v) := by
      apply setIntegral_mono_set hi
      · exact Filter.Eventually.of_forall fun x => hgn (x + v)
      · exact Filter.Eventually.of_forall fun _ hx => hsub hx
    _ = ∫ x in Metric.ball (0 : Euc 2) R, g x := by
      rw [← integral_indicator measurableSet_ball,
        ← integral_indicator measurableSet_ball]
      trans ∫ x, (Metric.ball (0 : Euc 2) R).indicator g (x + v)
      · apply integral_congr_ae
        filter_upwards with x
        simp [Set.indicator, Metric.mem_ball, dist_eq_norm]
      · rw [integral_add_right_eq_self]

private lemma gpSliding_volume (R : ℝ) :
    volume.real (Metric.ball (0 : Euc 2) ((3 / 4 : ℝ) * R)) =
      (3 / 4 : ℝ) ^ 2 * (volume (Metric.ball (0 : Euc 2) R)).toReal := by
  unfold Measure.real
  rw [Measure.addHaar_ball_mul_of_pos]
  · norm_num [ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4),
      finrank_euclideanSpace]
  · norm_num

private lemma gpSliding_ball {L R : ℝ} (hL : 0 < L) (hR : 16 * L ≤ R)
    {g : GPScalar} (hg : Continuous g) (hgn : ∀ x, 0 ≤ g x)
    (hseg : ∀ x : Euc 2, L ≤ ∫ t in Set.Ioc (0 : ℝ) L,
      g (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) :
    (3 / 4 : ℝ) ^ 2 * (volume (Metric.ball (0 : Euc 2) R)).toReal ≤
      ∫ x in Metric.ball (0 : Euc 2) R, g x := by
  let e : Euc 2 := EuclideanSpace.single 0 1
  let r : ℝ := (3 / 4 : ℝ) * R
  let B := Metric.ball (0 : Euc 2) r
  let I := Set.Ioc (0 : ℝ) L
  let f : Euc 2 → ℝ → ℝ := fun x t => g (x + t • e)
  let M := ∫ x in Metric.ball (0 : Euc 2) R, g x
  have he : ‖e‖ = 1 := by simp [e]
  have hf : Continuous (Function.uncurry f) := by
    change Continuous (fun p : Euc 2 × ℝ => g (p.1 + p.2 • e))
    exact hg.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict B).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict]
    have hc := (isCompact_closedBall (0 : Euc 2) r).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := L))
    exact (hf.continuousOn.integrableOn_compact hc).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Set.Ioc_subset_Icc_self)
  have hi₁ : Integrable (fun x => ∫ t in I, f x t) (volume.restrict B) := by
    first
    | exact hi.integral_prod_left
    | exact hi.integral_prod_right
    | exact hi.swap.integral_prod_left
  have hi₂ : Integrable (fun t => ∫ x in B, f x t) (volume.restrict I) := by
    first
    | exact hi.integral_prod_left
    | exact hi.integral_prod_right
    | exact hi.swap.integral_prod_left
  have hiL : Integrable (fun _ : Euc 2 => L) (volume.restrict B) :=
    gpIntegrable_ball continuous_const r
  have hiM : Integrable (fun _ : ℝ => M) (volume.restrict I) :=
    ((show Continuous (fun _ : ℝ => M) from continuous_const).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hshift : ∀ t ∈ I, (∫ x in B, f x t) ≤ M := by
    intro t ht
    have ht' : 0 < t ∧ t ≤ L := ht
    apply gpTranslated_ball hg hgn (t • e)
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ht'.1]
    unfold r
    linarith [ht'.2]
  have hvolI : volume.real I = L := by
    simp [I, Real.volume_real_Ioc_of_le hL.le]
  have hvolB : volume.real B =
      (3 / 4 : ℝ) ^ 2 * (volume (Metric.ball (0 : Euc 2) R)).toReal :=
    gpSliding_volume R
  apply le_of_mul_le_mul_right _ hL
  calc
    (3 / 4 : ℝ) ^ 2 * (volume (Metric.ball (0 : Euc 2) R)).toReal * L =
        ∫ _x in B, L := by
      rw [setIntegral_const, hvolB, smul_eq_mul]
    _ ≤ ∫ x in B, ∫ t in I, f x t := by
      apply integral_mono hiL hi₁
      intro x
      exact hseg x
    _ = ∫ t in I, ∫ x in B, f x t :=
      integral_integral_swap (f := f) hi
    _ ≤ ∫ _t in I, M := by
      apply integral_mono_ae hi₂ hiM
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hshift t ht
    _ = M * L := by
      rw [setIntegral_const, hvolI, smul_eq_mul, mul_comm]

private lemma gpCell_core {L R : ℝ} {A : GPMatrix} {b u : GPScalar}
    (hL : 0 < L) (hR : 16 * L ≤ R) (hb : GPCell L A b)
    (hu : ∀ y : Euc 2, ‖y‖ < R → u y = b y) :
    (3 / 4 : ℝ) ≤ ballL2GradAvg R u := by
  have hR0 : 0 < R := by linarith
  have he : ∀ y ∈ Metric.ball (0 : Euc 2) R, gradVec u y = gradVec b y := by
    intro y hy
    apply gpGrad_eq_of_eventuallyEq
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    exact hu z (by simpa [Metric.mem_ball] using hz)
  have hi : (∫ y in Metric.ball (0 : Euc 2) R, ‖gradVec u y‖ ^ 2) =
      ∫ y in Metric.ball (0 : Euc 2) R, ‖gradVec b y‖ ^ 2 := by
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    change ‖gradVec u y‖ ^ 2 = ‖gradVec b y‖ ^ 2
    rw [he y hy]
  have hvol : 0 < (volume (Metric.ball (0 : Euc 2) R)).toReal := by
    apply ENNReal.toReal_pos
    · exact (Metric.isOpen_ball.measure_pos volume
        (Metric.nonempty_ball.mpr hR0)).ne'
    · exact measure_ball_lt_top.ne
  have hlow := gpSliding_ball hL hR ((gpContinuous_grad hb.1).norm.pow 2)
    (fun x => sq_nonneg _) (gpCell_segment hL hb)
  unfold ballL2GradAvg
  rw [hi]
  apply Real.le_sqrt_of_sq_le
  rw [inv_mul_eq_div, le_div_iff₀ hvol]
  exact hlow

private def GPMedium (L : ℕ) (A : GPMatrix) : Prop :=
  IsSmoothMat A ∧ (∀ y, (A y).IsSymm) ∧
  IsHexPeriodic (L : ℝ) A ∧ IsD6Invariant A ∧
  (∀ y, matOpNorm (A y - 1) ≤ 1 / 8) ∧ IsSymmElliptic A (1 / 2) 2

private def GPLayerData (l L : ℕ) (r η : ℝ) (B D : GPMatrix)
    (b b' : GPScalar) : Prop :=
  0 < l ∧ 0 < L ∧ l ∣ L ∧
  0 < r ∧ r < 1 / 64 ∧ 16 * (l : ℝ) ≤ r * (L : ℝ) ∧
  0 < η ∧ η ≤ 1 / 16 ∧
  GPMedium l B ∧ GPMedium L D ∧
  (∀ y, D y = B y + η • hexBump r ((L : ℝ)⁻¹ • y)) ∧
  GPCell (l : ℝ) B b ∧ GPCell (L : ℝ) D b'

private noncomputable def gpTail (R T : ℝ) (B D : GPMatrix)
    (b φ : GPScalar) : ℝ :=
  ∫ y in Metric.ball (0 : Euc 2) R \ Metric.ball (0 : Euc 2) T,
    inner ℝ (fluxVec D b y - fluxVec B b y) (gradVec φ y)

private noncomputable def gpFactor (a c η s T : ℝ) : ℝ :=
  Real.exp (-(c / a) * η * Real.log (T / s))

private lemma gpFactor_bounds {a c η s T : ℝ}
    (ha : a ∈ Set.Icc (7 / 8 : ℝ) (9 / 8))
    (hc : c ∈ Set.Icc (15 / 16 : ℝ) (17 / 16))
    (hη : 0 < η) (hs : 0 < s) (hst : s ≤ T) :
    0 < gpFactor a c η s T ∧ gpFactor a c η s T ≤ 1 ∧
    gpFactor a c η s T * Real.exp ((1 / 2 : ℝ) * (η * Real.log (T / s))) ≤ 1 := by
  have ha0 : 0 < a := by linarith [ha.1]
  have hca : 1 / 2 ≤ c / a := (le_div_iff₀ ha0).mpr (by linarith [ha.2, hc.1])
  have hlog : 0 ≤ Real.log (T / s) := Real.log_nonneg ((one_le_div hs).mpr hst)
  have hx : 0 ≤ η * Real.log (T / s) := mul_nonneg hη.le hlog
  have hcx := mul_le_mul_of_nonneg_right hca hx
  unfold gpFactor
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · rw [Real.exp_le_one_iff]
    linarith
  · rw [← Real.exp_add, Real.exp_le_one_iff]
    linarith

private lemma gpFactor_drop {a c η s x : ℝ}
    (ha : a ∈ Set.Icc (7 / 8 : ℝ) (9 / 8))
    (hc : c ∈ Set.Icc (15 / 16 : ℝ) (17 / 16))
    (hη : 0 < η) (hη' : η ≤ 1 / 16) (hs : 0 < s) (hx : 0 < x) :
    η ^ 2 * gpFactor a c η s x ≤
      8 * η * (gpFactor a c η s x - gpFactor a c η s (2 * x)) := by
  have ha0 : 0 < a := by linarith [ha.1]
  have hca : 1 / 2 ≤ c / a :=
    (le_div_iff₀ ha0).mpr (by linarith [ha.2, hc.1])
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hp : (1 / 4 : ℝ) ≤ c / a * Real.log 2 := by
    have h := mul_le_mul hca hlog (by norm_num) (by linarith)
    linarith
  have hexp : η / 4 + 1 ≤ Real.exp (c / a * η * Real.log 2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    linarith [mul_le_mul_of_nonneg_right hp hη.le]
  have hpos : 0 < gpFactor a c η s (2 * x) := Real.exp_pos _
  have hstep : (η / 4 + 1) * gpFactor a c η s (2 * x) ≤
      gpFactor a c η s x := by
    calc
      _ ≤ Real.exp (c / a * η * Real.log 2) *
          gpFactor a c η s (2 * x) :=
        mul_le_mul_of_nonneg_right hexp hpos.le
      _ = gpFactor a c η s x := by
        unfold gpFactor
        rw [← Real.exp_add, show 2 * x / s = 2 * (x / s) by ring,
          Real.log_mul (by norm_num) (div_pos hx hs).ne']
        congr 1
        ring
  have hmono : gpFactor a c η s (2 * x) ≤ gpFactor a c η s x := by
    linarith [mul_nonneg hη.le hpos.le]
  have hsmall := mul_nonneg (show 0 ≤ 1 - η by linarith)
    (sub_nonneg.mpr hmono)
  have hd : η * gpFactor a c η s x ≤
      8 * (gpFactor a c η s x - gpFactor a c η s (2 * x)) := by
    linarith
  linarith [mul_le_mul_of_nonneg_left hd hη.le]

private lemma gpResidual_dyadic {a c η s T R C l : ℝ}
    (ha : a ∈ Set.Icc (7 / 8 : ℝ) (9 / 8))
    (hc : c ∈ Set.Icc (15 / 16 : ℝ) (17 / 16))
    (hη : 0 < η) (hη' : η ≤ 1 / 16)
    (hs : 0 < s) (hst : s < T) (hC : 0 < C) (hl : 0 ≤ l)
    (P : ℝ → GPScalar → ℝ)
    (hlocal : ∀ x : ℝ, s ≤ x → x < T →
      GPResidual x R (C * (η ^ 2 * gpFactor a c η s x + l / x))
        (fun φ => P (min (2 * x) T) φ - P x φ)) :
    GPResidual s R (C * (8 * η + 2 * (l / s)))
      (fun φ => P T φ - P s φ) := by
  let W : ℝ → ℝ := fun x =>
    C * (8 * η * gpFactor a c η s x + 2 * (l / x))
  have aux : ∀ n : ℕ, ∀ x : ℝ, s ≤ x → x < T → T ≤ (2 : ℝ) ^ n * x →
      GPResidual x R (W x) (fun φ => P T φ - P x φ) := by
    intro n
    induction n with
    | zero =>
      intro x _ hx hn
      simp only [pow_zero, one_mul] at hn
      exact (not_le.mpr hx hn).elim
    | succ n ih =>
      intro x hsx hxt hn
      have hx := hs.trans_le hsx
      have hfirst := hlocal x hsx hxt
      have hlx := div_nonneg hl hx.le
      by_cases htwo : 2 * x < T
      · rw [min_eq_left htwo.le] at hfirst
        have hn' : T ≤ (2 : ℝ) ^ n * (2 * x) := by
          rw [pow_succ] at hn
          linarith
        have hnext := ih (2 * x) (by linarith) htwo hn'
        refine gpResidual_combine hfirst hnext (by linarith)
          (show (0 : ℝ) ≤ 1 by norm_num) ?_ ?_
        · intro φ _
          ring
        · unfold W
          rw [one_mul, ← mul_add]
          apply mul_le_mul_of_nonneg_left _ hC.le
          have hhalf : 2 * (l / (2 * x)) = l / x := by
            field_simp
            <;> ring
          linarith [gpFactor_drop ha hc hη hη' hs hx]
      · rw [min_eq_right (le_of_not_gt htwo)] at hfirst
        obtain ⟨N, ρ, F, hf, hw, hm⟩ := hfirst
        refine ⟨N, ρ, F, hf, hw, hm.trans ?_⟩
        unfold W
        apply mul_le_mul_of_nonneg_left _ hC.le
        have hpos : 0 < gpFactor a c η s x := Real.exp_pos _
        have he : η ^ 2 ≤ 8 * η := by nlinarith
        linarith [mul_le_mul_of_nonneg_right he hpos.le]
  obtain ⟨n, hn₀⟩ := exists_nat_gt (T / s)
  have hn₁ : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    clear hn₀
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := k)]
  have hn := hn₀.trans_le hn₁
  have h := aux n s le_rfl hst ((div_lt_iff₀ hs).mp hn).le
  have he : gpFactor a c η s s = 1 := by
    simp [gpFactor, div_self hs.ne']
  simpa only [W, he, mul_one] using h

private noncomputable def gpPair (R : ℝ) (F : GPVector) (φ : GPScalar) : ℝ :=
  ∫ y in Metric.ball (0 : Euc 2) R, inner ℝ (F y) (gradVec φ y)

private noncomputable def gpPiece (s t : ℝ) (F : GPVector) : GPVector :=
  (Metric.ball (0 : Euc 2) t \ Metric.ball (0 : Euc 2) s).indicator F

private noncomputable def gpError (A : GPMatrix) (u p : GPScalar) : GPVector :=
  fun y => fluxVec A u y - perpGrad p y

private lemma gpAnnulus_meas (x : ℝ) :
    MeasurableSet (closedAnnulus x (2 * x)) := by
  change MeasurableSet {y : Euc 2 | x ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * x}
  exact (isClosed_le continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet

private lemma gpAnnulus_compact (x : ℝ) :
    IsCompact (closedAnnulus x (2 * x)) := by
  have hclosed : IsClosed (closedAnnulus x (2 * x)) :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  apply (isCompact_closedBall (0 : Euc 2) (2 * x)).of_isClosed_subset hclosed
  intro y hy
  simpa [Metric.mem_closedBall] using hy.2

private lemma gpPair_sub {F G : GPVector} (hF : Continuous F) (hG : Continuous G)
    {φ : GPScalar} (hφ : ContDiff ℝ ∞ φ) (R : ℝ) :
    gpPair R (fun y => F y - G y) φ = gpPair R F φ - gpPair R G φ := by
  unfold gpPair
  simp only [inner_sub_left]
  exact integral_sub
    (gpIntegrable_ball (hF.inner (gpContinuous_grad hφ)) R)
    (gpIntegrable_ball (hG.inner (gpContinuous_grad hφ)) R)

private lemma gpPair_diff {F : GPVector} (hF : Continuous F)
    {φ : GPScalar} (hφ : ContDiff ℝ ∞ φ) {s t : ℝ} (hst : s ≤ t) :
    gpPair t F φ - gpPair s F φ =
      ∫ y in Metric.ball (0 : Euc 2) t \ Metric.ball (0 : Euc 2) s,
        inner ℝ (F y) (gradVec φ y) := by
  unfold gpPair
  exact (setIntegral_sdiff measurableSet_ball
    (gpIntegrable_ball (hF.inner (gpContinuous_grad hφ)) t)
    (Metric.ball_subset_ball hst)).symm

private lemma gpPair_congr {F G : GPVector} {R : ℝ}
    (h : ∀ y : Euc 2, ‖y‖ < R → F y = G y) (φ : GPScalar) :
    gpPair R F φ = gpPair R G φ := by
  unfold gpPair
  apply setIntegral_congr_fun measurableSet_ball
  intro y hy
  have he := h y (by simpa [Metric.mem_ball] using hy)
  simp only [he]

private lemma gpPair_zero {F : GPVector} {R : ℝ}
    (h : ∀ y : Euc 2, ‖y‖ < R → F y = 0) (φ : GPScalar) :
    gpPair R F φ = 0 := by
  rw [gpPair_congr (G := fun _ => 0) h]
  simp [gpPair]

private lemma gpPair_stable {F : GPVector} (hF : Continuous F)
    {φ : GPScalar} (hφ : ContDiff ℝ ∞ φ) {s t : ℝ} (hst : s ≤ t)
    (hz : ∀ y : Euc 2, s ≤ ‖y‖ → F y = 0) :
    gpPair t F φ = gpPair s F φ := by
  apply sub_eq_zero.mp
  rw [gpPair_diff hF hφ hst]
  have he : ∀ y ∈ Metric.ball (0 : Euc 2) t \ Metric.ball (0 : Euc 2) s,
      inner ℝ (F y) (gradVec φ y) = 0 := by
    intro y hy
    have hy' : s ≤ ‖y‖ := by
      simpa [Metric.mem_ball] using hy.2
    rw [hz y hy', inner_zero_left]
  exact setIntegral_eq_zero_of_forall_eq_zero he

private lemma gpSmooth_perp {p : GPScalar} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (perpGrad p) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ p) := hp.fderiv_right (by simp)
  have h : ContDiff ℝ ∞ (fun y : Euc 2 => fun i : Fin 2 => perpGrad p y i) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · change ContDiff ℝ ∞
        (fun y => -(fderiv ℝ p y (EuclideanSpace.single 1 (1 : ℝ))))
      exact (hd.clm_apply contDiff_const).neg
    · change ContDiff ℝ ∞
        (fun y => fderiv ℝ p y (EuclideanSpace.single 0 (1 : ℝ)))
      exact hd.clm_apply contDiff_const
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp h

private lemma gpError_cont {A : GPMatrix} {u p : GPScalar}
    (hA : IsSmoothMat A) (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) :
    Continuous (gpError A u p) :=
  (gpContinuous_flux hA hu).sub (gpSmooth_perp hp).continuous

private lemma gpPair_perp {p φ : GPScalar} {R : ℝ} (hR : 0 < R)
    (hp : ContDiff ℝ ∞ p) (hφ : GPTest R φ) :
    gpPair R (perpGrad p) φ = 0 := by
  have hbd : ∀ y ∈ Metric.sphere (0 : Euc 2) R, φ y = 0 := by
    intro y hy
    by_contra hne
    have hs : y ∈ Function.support φ := hne
    have ht : y ∈ tsupport φ := subset_closure hs
    have hi := hφ.2.2 ht
    rw [Metric.mem_ball] at hi
    rw [Metric.mem_sphere] at hy
    exact (ne_of_lt hi) hy
  have hi := ibp_ball2 hR (gpSmooth_perp hp).contDiffOn hφ.1.contDiffOn hbd
  have hp₂ : ContDiff ℝ 2 p := hp.of_le (by simp)
  simp only [divVec_perpGrad_eq_zero hp₂, zero_mul, integral_zero] at hi
  unfold gpPair
  exact neg_eq_zero.mp hi.symm

private lemma gpPair_error {A : GPMatrix} {u p φ : GPScalar} {R : ℝ}
    (hR : 0 < R) (hA : IsSmoothMat A) (hu : ContDiff ℝ ∞ u)
    (hp : ContDiff ℝ ∞ p) (hφ : GPTest R φ) :
    gpPair R (gpError A u p) φ = gpWork R A u φ := by
  unfold gpError
  rw [gpPair_sub (gpContinuous_flux hA hu) (gpSmooth_perp hp).continuous hφ.1,
    gpPair_perp hR hp hφ, sub_zero]
  rfl

private lemma gpPiece_subset {x t : ℝ} (ht : t ≤ 2 * x) :
    Metric.ball (0 : Euc 2) t \ Metric.ball (0 : Euc 2) x ⊆
      closedAnnulus x (2 * x) := by
  intro y hy
  have h₁ : x ≤ ‖y‖ := by simpa [Metric.mem_ball] using hy.2
  have h₂ : ‖y‖ < t := by simpa [Metric.mem_ball] using hy.1
  exact ⟨h₁, h₂.le.trans ht⟩

private lemma gpPiece_good {x t R : ℝ} {F : GPVector}
    (ht : t ≤ 2 * x) (hR : 2 * x ≤ R) (hF : Continuous F) :
    GPGood x R x (gpPiece x t F) := by
  let U := Metric.ball (0 : Euc 2) t \ Metric.ball (0 : Euc 2) x
  have hm : MeasurableSet U := measurableSet_ball.diff measurableSet_ball
  have hi : IntegrableOn (fun y => ‖F y‖ ^ 2) (closedAnnulus x (2 * x)) volume :=
    (hF.norm.pow 2).continuousOn.integrableOn_compact (gpAnnulus_compact x)
  refine ⟨le_rfl, hR, hF.aestronglyMeasurable.indicator hm, ?_, ?_⟩
  · have he : (fun y => ‖gpPiece x t F y‖ ^ 2) =
        U.indicator (fun y => ‖F y‖ ^ 2) := by
      funext y
      by_cases hy : y ∈ U
      · simp [gpPiece, U, Set.indicator, show y ∈
          Metric.ball (0 : Euc 2) t \ Metric.ball (0 : Euc 2) x from hy]
      · have hy' : y ∉ Metric.ball (0 : Euc 2) t \ Metric.ball (0 : Euc 2) x := hy
        simp [gpPiece, Set.indicator, hy, hy']
    rw [he]
    exact hi.indicator hm
  · intro y hy
    exact Set.indicator_of_notMem (fun hmem => hy (gpPiece_subset ht hmem)) F

private lemma gpPiece_mass_le {x t : ℝ} {F : GPVector}
    (ht : t ≤ 2 * x) (hF : Continuous F) :
    gpMass x (gpPiece x t F) ≤ gpMass x F := by
  have hi : IntegrableOn (fun y => ‖F y‖ ^ 2) (closedAnnulus x (2 * x)) volume :=
    (hF.norm.pow 2).continuousOn.integrableOn_compact (gpAnnulus_compact x)
  have hi' := (gpPiece_good ht le_rfl hF).2.2.2.1
  unfold gpMass
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono hi' hi
  intro y
  change ‖gpPiece x t F y‖ ^ 2 ≤ ‖F y‖ ^ 2
  unfold gpPiece
  by_cases hy : y ∈ Metric.ball (0 : Euc 2) t \ Metric.ball (0 : Euc 2) x
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

private lemma gpResidual_piece {x t R M : ℝ} {F : GPVector}
    (hxt : x ≤ t) (ht : t ≤ 2 * x) (hR : 2 * x ≤ R)
    (hF : Continuous F) (hm : gpMass x (gpPiece x t F) ≤ M) :
    GPResidual x R M (fun φ => gpPair t F φ - gpPair x F φ) := by
  let U := Metric.ball (0 : Euc 2) t \ Metric.ball (0 : Euc 2) x
  have hU : MeasurableSet U := measurableSet_ball.diff measurableSet_ball
  have hsub : U ⊆ closedAnnulus x (2 * x) := gpPiece_subset ht
  refine ⟨1, fun _ => x, fun _ => gpPiece x t F, fun _ => gpPiece_good ht hR hF,
    ?_, ?_⟩
  · intro φ hφ
    simp only [Fin.sum_univ_one, gpShellWork]
    rw [gpPair_diff hF hφ.1 hxt]
    change (∫ y in U, inner ℝ (F y) (gradVec φ y)) =
      ∫ y in closedAnnulus x (2 * x), inner ℝ (U.indicator F y) (gradVec φ y)
    rw [← integral_indicator hU, ← integral_indicator (gpAnnulus_meas x)]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ U
    · simp [Set.indicator, hy, hsub hy]
    · simp [Set.indicator, hy]
  · simpa using hm

private lemma gpResidual_shell {x R M : ℝ} {F : GPVector}
    (hx : 0 ≤ x) (hR : 2 * x ≤ R)
    (hF : Continuous F) (hm : gpMass x F ≤ M) :
    GPResidual x R M (fun φ => gpPair (2 * x) F φ - gpPair x F φ) :=
  gpResidual_piece (by linarith) le_rfl hR hF
    ((gpPiece_mass_le le_rfl hF).trans hm)

private lemma gpResidual_congr {s R M M' : ℝ} {P Q : GPScalar → ℝ}
    (h : GPResidual s R M P)
    (he : ∀ φ, GPTest R φ → Q φ = P φ) (hm : M ≤ M') :
    GPResidual s R M' Q := by
  obtain ⟨N, ρ, F, hg, hw, hmass⟩ := h
  exact ⟨N, ρ, F, hg, fun φ hφ => (he φ hφ).trans (hw φ hφ), hmass.trans hm⟩

private lemma gpResidual_chain {s t u R M₁ M₂ : ℝ} {F : GPVector}
    (hst : s ≤ t)
    (h₁ : GPResidual s R M₁ (fun φ => gpPair t F φ - gpPair s F φ))
    (h₂ : GPResidual t R M₂ (fun φ => gpPair u F φ - gpPair t F φ)) :
    GPResidual s R (M₁ + M₂) (fun φ => gpPair u F φ - gpPair s F φ) := by
  refine gpResidual_combine h₁ h₂ hst (show (0 : ℝ) ≤ 1 by norm_num) ?_ ?_
  · intro φ _
    ring
  · simp

private lemma gpMass_on_annulus {x : ℝ} {F G : GPVector}
    (h : ∀ y ∈ closedAnnulus x (2 * x), F y = G y) :
    gpMass x F = gpMass x G := by
  have he : (∫ y in closedAnnulus x (2 * x), ‖F y‖ ^ 2) =
      ∫ y in closedAnnulus x (2 * x), ‖G y‖ ^ 2 := by
    apply setIntegral_congr_fun (gpAnnulus_meas x)
    intro y hy
    change ‖F y‖ ^ 2 = ‖G y‖ ^ 2
    rw [h y hy]
  unfold gpMass
  rw [he]

private lemma gpPiece_on_region {x t : ℝ} {F G : GPVector}
    (h : ∀ y : Euc 2, x ≤ ‖y‖ → ‖y‖ < t → F y = G y) :
    gpPiece x t F = gpPiece x t G := by
  funext y
  unfold gpPiece
  by_cases hy : y ∈ Metric.ball (0 : Euc 2) t \ Metric.ball (0 : Euc 2) x
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    exact h y (by simpa [Metric.mem_ball] using hy.2)
      (by simpa [Metric.mem_ball] using hy.1)
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]

private lemma gpError_local {D : GPMatrix} {u v p q : GPScalar} {y : Euc 2}
    (hu : u =ᶠ[𝓝 y] v) (hp : p =ᶠ[𝓝 y] q) :
    gpError D u p y = gpError D v q y := by
  unfold gpError fluxVec perpGrad
  rw [gpGrad_eq_of_eventuallyEq hu, hp.fderiv_eq]

private lemma gpError_scale {D : GPMatrix} {u p : GPScalar}
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) (d : ℝ) (y : Euc 2) :
    gpError D (fun z => d * u z) (fun z => d * p z) y =
      d • gpError D u p y := by
  have hg : gradVec (fun z => d * u z) y = d • gradVec u y :=
    gpGrad_smul_of_eventuallyEq hu (Filter.EventuallyEq.refl _ _)
  have hd : HasFDerivAt (fun z => d * p z) (d • fderiv ℝ p y) y :=
    (hp.differentiable (by simp) y).hasFDerivAt.const_smul d
  have he : perpGrad (fun z => d * p z) y = d • perpGrad p y := by
    unfold perpGrad
    rw [hd.fderiv]
    ext i
    fin_cases i
    · change -(d * fderiv ℝ p y (EuclideanSpace.single 1 1)) =
        d * -(fderiv ℝ p y (EuclideanSpace.single 1 1))
      ring
    · rfl
  unfold gpError fluxVec
  rw [hg, he, map_smul, smul_sub]

private lemma gpFactor_mono {a c η s x y : ℝ}
    (ha : a ∈ Set.Icc (7 / 8 : ℝ) (9 / 8))
    (hc : c ∈ Set.Icc (15 / 16 : ℝ) (17 / 16))
    (hη : 0 < η) (hs : 0 < s) (hx : 0 < x) (hxy : x ≤ y) :
    gpFactor a c η s y ≤ gpFactor a c η s x := by
  have ha₀ : 0 < a := by linarith [ha.1]
  have hc₀ : 0 < c := by linarith [hc.1]
  have hlog : Real.log (x / s) ≤ Real.log (y / s) :=
    Real.log_le_log (div_pos hx hs) (div_le_div_of_nonneg_right hxy hs.le)
  unfold gpFactor
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left hlog
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos hc₀ ha₀).le) hη.le)

private lemma gpFactor_near {a c η s x y : ℝ}
    (ha : a ∈ Set.Icc (7 / 8 : ℝ) (9 / 8))
    (hc : c ∈ Set.Icc (15 / 16 : ℝ) (17 / 16))
    (hη : 0 < η) (hs : 0 < s) (hsx : s ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 2 * x) :
    |gpFactor a c η s x - gpFactor a c η s y| ≤
      2 * η * gpFactor a c η s x := by
  have hx := hs.trans_le hsx
  have hy₀ := hx.trans_le hxy
  have ha₀ : 0 < a := by linarith [ha.1]
  have hc₀ : 0 < c := by linarith [hc.1]
  have hca : c / a ≤ 2 := (div_le_iff₀ ha₀).mpr (by linarith [ha.1, hc.2])
  have hlog₀ : 0 ≤ Real.log (y / x) :=
    Real.log_nonneg ((one_le_div hx).mpr hxy)
  have hlog₁ : Real.log (y / x) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy₀ hx)
    have h' : y / x ≤ 2 := (div_le_iff₀ hx).mpr hy
    linarith
  have hcoeff : c / a * Real.log (y / x) ≤ 2 := by
    exact (mul_le_mul hca hlog₁ hlog₀ (by norm_num)).trans (by norm_num)
  have hlow : 1 - 2 * η ≤ Real.exp (-(c / a) * η * Real.log (y / x)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    linarith [mul_le_mul_of_nonneg_right hcoeff hη.le]
  have he : gpFactor a c η s y =
      gpFactor a c η s x * Real.exp (-(c / a) * η * Real.log (y / x)) := by
    unfold gpFactor
    rw [← Real.exp_add, Real.log_div hy₀.ne' hs.ne',
      Real.log_div hx.ne' hs.ne', Real.log_div hy₀.ne' hx.ne']
    congr 1
    ring
  have hmono := gpFactor_mono ha hc hη hs hx hxy
  rw [abs_of_nonneg (sub_nonneg.mpr hmono), he]
  have hpos : 0 < gpFactor a c η s x := Real.exp_pos _
  linarith [mul_le_mul_of_nonneg_left hlow hpos.le]

private lemma gpMode_matrix_remainder
    {H M : Mat 2} {a c η : ℝ}
    (h : matOpNorm (H - (a • 1 + (c * η) • M)) ≤ 64 * η ^ 2)
    (v : Euc 2) :
    ‖Matrix.toEuclideanLin H v -
      (a • v + (c * η) • Matrix.toEuclideanLin M v)‖ ≤
      64 * η ^ 2 * ‖v‖ := by
  let N := H - (a • 1 + (c * η) • M)
  have hb : ‖Matrix.toEuclideanLin N v‖ ≤ matOpNorm N * ‖v‖ :=
    (Matrix.toEuclideanLin N).toContinuousLinearMap.le_opNorm v
  have he : Matrix.toEuclideanLin N v =
      Matrix.toEuclideanLin H v -
        (a • v + (c * η) • Matrix.toEuclideanLin M v) := by
    unfold N
    rw [map_sub, map_add, map_smul, map_smul, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
    simp
  rw [← he]
  exact hb.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

private lemma gpMode_frozen_difference
    {B M H : Mat 2} {a c η : ℝ}
    {e w t p q : Euc 2}
    (hη : 0 < η) (hM : matOpNorm M ≤ 1)
    (hH : matOpNorm (H - (a • 1 + (c * η) • M)) ≤ 64 * η ^ 2)
    (hp : Matrix.toEuclideanLin B w - a • e = p)
    (hq : Matrix.toEuclideanLin (B + η • M) (w + t) -
      Matrix.toEuclideanLin H e = q) :
    ‖Matrix.toEuclideanLin B t + η • Matrix.toEuclideanLin M w -
      (q - p) - (c * η) • Matrix.toEuclideanLin M e‖ ≤
      64 * η ^ 2 * ‖e‖ + η * ‖t‖ := by
  have hrem := gpMode_matrix_remainder hH e
  have hMt : ‖Matrix.toEuclideanLin M t‖ ≤ ‖t‖ := by
    have h : ‖Matrix.toEuclideanLin M t‖ ≤ matOpNorm M * ‖t‖ :=
      (Matrix.toEuclideanLin M).toContinuousLinearMap.le_opNorm t
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hM)
  have he :
      Matrix.toEuclideanLin B t + η • Matrix.toEuclideanLin M w -
        (q - p) - (c * η) • Matrix.toEuclideanLin M e =
      (Matrix.toEuclideanLin H e -
        (a • e + (c * η) • Matrix.toEuclideanLin M e)) -
        η • Matrix.toEuclideanLin M t := by
    rw [← hq, ← hp]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_add]
    abel
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη]
  exact add_le_add hrem (mul_le_mul_of_nonneg_left hMt hη.le)

private lemma gpMode_linearized_error
    {B M : Mat 2} {η d : ℝ} {w t z p q : Euc 2}
    {G : ℝ} (hη : 0 < η) (hd : 0 ≤ d)
    (hM : matOpNorm M ≤ 1)
    (herr : ‖Matrix.toEuclideanLin B t + η • Matrix.toEuclideanLin M w -
      q‖ ≤ η ^ 2 * G)
    (ht : ‖t‖ ≤ η * G) (hz : ‖z‖ ≤ η * G)
    (hp : p = Matrix.toEuclideanLin B (w - z)) :
    ‖Matrix.toEuclideanLin (B + η • M) (d • (w - z + t)) -
      d • (p + q)‖ ≤ 3 * (η ^ 2 * d) * G := by
  have hMt : ‖Matrix.toEuclideanLin M (t - z)‖ ≤ ‖t - z‖ := by
    have h : ‖Matrix.toEuclideanLin M (t - z)‖ ≤
        matOpNorm M * ‖t - z‖ :=
      (Matrix.toEuclideanLin M).toContinuousLinearMap.le_opNorm _
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hM)
  have he :
      Matrix.toEuclideanLin (B + η • M) (d • (w - z + t)) -
        d • (p + q) =
      d • ((Matrix.toEuclideanLin B t + η • Matrix.toEuclideanLin M w - q) +
        η • Matrix.toEuclideanLin M (t - z)) := by
    rw [hp, map_smul, ← smul_sub]
    congr 1
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_add, smul_sub]
    abel
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
  have hs : ‖t - z‖ ≤ 2 * (η * G) := by
    linarith [norm_sub_le t z]
  have hm : ‖η • Matrix.toEuclideanLin M (t - z)‖ ≤
      η * (2 * (η * G)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη]
    exact mul_le_mul_of_nonneg_left (hMt.trans hs) hη.le
  calc
    _ ≤ d * (η ^ 2 * G + η * (2 * (η * G))) :=
      mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add herr hm)) hd
    _ = _ := by ring

private noncomputable def gpSplice (q : ℝ) (u v : GPScalar) : GPScalar :=
  fun y => u y + zeta0 (‖y‖ ^ 2 / q ^ 2) * (v y - u y)

private lemma gpSplice_props {q : ℝ} (hq : 0 < q)
    {u v : GPScalar} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (gpSplice q u v) ∧
    (∀ y : Euc 2, ‖y‖ ≤ q → gpSplice q u v y = u y) ∧
    (∀ y : Euc 2, 2 * q ≤ ‖y‖ → gpSplice q u v y = v y) := by
  have hn : ContDiff ℝ ∞ (fun y : Euc 2 => ‖y‖ ^ 2) :=
    contDiff_norm_sq (𝕜 := ℝ)
  have hz : ContDiff ℝ ∞ (fun y : Euc 2 => zeta0 (‖y‖ ^ 2 / q ^ 2)) :=
    zeta0_props.1.comp (hn.div_const _)
  refine ⟨hu.add (hz.mul (hv.sub hu)), ?_, ?_⟩
  · intro y hy
    have ht : ‖y‖ ^ 2 / q ^ 2 ≤ 1 := by
      rw [div_le_iff₀ (sq_pos_of_pos hq)]
      nlinarith [norm_nonneg y]
    unfold gpSplice
    rw [zeta0_props.2.2.1 _ ht, zero_mul, add_zero]
  · intro y hy
    have ht : 2 ≤ ‖y‖ ^ 2 / q ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hq)]
      nlinarith [sq_nonneg q]
    unfold gpSplice
    rw [zeta0_props.2.2.2 _ ht]
    ring

private lemma gpPerp_eq_of_eventuallyEq {p q : GPScalar} {y : Euc 2}
    (h : p =ᶠ[𝓝 y] q) : perpGrad p y = perpGrad q y := by
  unfold perpGrad
  rw [h.fderiv_eq]

private lemma gpSplice_inner {q : ℝ} (hq : 0 < q)
    {u v : GPScalar} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    {y : Euc 2} (hy : ‖y‖ < q) :
    gpSplice q u v =ᶠ[𝓝 y] u := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
  exact (gpSplice_props hq hu hv).2.1 z (le_of_lt hz)

private lemma gpSplice_outer {q : ℝ} (hq : 0 < q)
    (u v : GPScalar) {y : Euc 2} (hy : 2 * q ≤ ‖y‖) :
    gpSplice q u v =ᶠ[𝓝 y] v := by
  have ht : 2 < ‖y‖ ^ 2 / q ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hq)]
    nlinarith [sq_pos_of_pos hq]
  have hc : Continuous (fun z : Euc 2 => ‖z‖ ^ 2 / q ^ 2) :=
    (continuous_norm.pow 2).div_const _
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds ht] with z hz
  unfold gpSplice
  rw [zeta0_props.2.2.2 _ (le_of_lt hz)]
  ring

private lemma gpOuter_identity
    {T q R : ℝ} {B D : GPMatrix} {b w p p' : GPScalar}
    (hT : 0 < T) (hTq : T ≤ q) (hTR : T ≤ R)
    (hB : IsSmoothMat B) (hD : IsSmoothMat D)
    (hb : ContDiff ℝ ∞ b) (hw : ContDiff ℝ ∞ w)
    (hp : ContDiff ℝ ∞ p) (hp' : ContDiff ℝ ∞ p')
    (hflux : ∀ y, perpGrad p y = fluxVec B b y)
    {φ : GPScalar} (hφ : GPTest R φ) :
    gpWork R D (gpSplice q b w) φ - gpWork R D b φ + gpTail R T B D b φ =
      gpPair R (gpError D (gpSplice q b w) (gpSplice q p p')) φ -
        gpPair T (fun y => fluxVec D b y - fluxVec B b y) φ := by
  have hq := hT.trans_le hTq
  have hR := hT.trans_le hTR
  have hv := (gpSplice_props hq hb hw).1
  have hψ := (gpSplice_props hq hp hp').1
  have hF := (gpContinuous_flux hD hb).sub (gpContinuous_flux hB hb)
  have hdiff : gpPair R (fun y => fluxVec D b y - fluxVec B b y) φ -
      gpPair T (fun y => fluxVec D b y - fluxVec B b y) φ =
      gpTail R T B D b φ :=
    gpPair_diff hF hφ.1 hTR
  have hBzero : gpPair R (fluxVec B b) φ = 0 := by
    rw [show fluxVec B b = perpGrad p from funext fun y => (hflux y).symm]
    exact gpPair_perp hR hp hφ
  rw [gpPair_sub (gpContinuous_flux hD hb) (gpContinuous_flux hB hb) hφ.1,
    hBzero, sub_zero] at hdiff
  rw [gpPair_error hR hD hv hψ hφ]
  change gpPair R (fluxVec D (gpSplice q b w)) φ -
      gpPair R (fluxVec D b) φ + gpTail R T B D b φ =
    gpPair R (fluxVec D (gpSplice q b w)) φ -
      gpPair T (fun y => fluxVec D b y - fluxVec B b y) φ
  linarith

private lemma gpOuter_inner_pair
    {q : ℝ} {B D : GPMatrix} {b w p p' : GPScalar}
    (hq : 0 < q) (hb : ContDiff ℝ ∞ b) (hw : ContDiff ℝ ∞ w)
    (hp : ContDiff ℝ ∞ p) (hp' : ContDiff ℝ ∞ p')
    (hflux : ∀ y, perpGrad p y = fluxVec B b y)
    (φ : GPScalar) :
    gpPair q (gpError D (gpSplice q b w) (gpSplice q p p')) φ =
      gpPair q (fun y => fluxVec D b y - fluxVec B b y) φ := by
  apply gpPair_congr
  intro y hy
  have he₁ := gpGrad_eq_of_eventuallyEq (gpSplice_inner hq hb hw hy)
  have he₂ := gpPerp_eq_of_eventuallyEq (gpSplice_inner hq hp hp' hy)
  unfold gpError
  rw [he₂, hflux]
  unfold fluxVec
  rw [he₁]

private lemma gpOuter_vanish
    {q : ℝ} {D : GPMatrix} {b w p p' : GPScalar}
    (hq : 0 < q) (hflux : ∀ y, perpGrad p' y = fluxVec D w y)
    (y : Euc 2) (hy : 2 * q ≤ ‖y‖) :
    gpError D (gpSplice q b w) (gpSplice q p p') y = 0 := by
  have he₁ := gpGrad_eq_of_eventuallyEq (gpSplice_outer hq b w hy)
  have he₂ := gpPerp_eq_of_eventuallyEq (gpSplice_outer hq p p' hy)
  unfold gpError
  rw [he₂, hflux]
  unfold fluxVec
  rw [he₁, sub_self]

private lemma gpResidual_three_shells {T R M : ℝ} {F : GPVector}
    (hT : 0 < T) (hR : 8 * T ≤ R) (hF : Continuous F)
    (hm : ∀ x : ℝ, T ≤ x → x ≤ 4 * T → gpMass x F ≤ M) :
    GPResidual T R (3 * M) (fun φ => gpPair (8 * T) F φ - gpPair T F φ) := by
  have h₁ := gpResidual_shell hT.le (show 2 * T ≤ R by linarith)
    hF (hm T le_rfl (by linarith))
  have h₂ := gpResidual_shell (show 0 ≤ 2 * T by linarith)
    (show 2 * (2 * T) ≤ R by linarith) hF
    (hm (2 * T) (by linarith) (by linarith))
  have h₃ := gpResidual_shell (show 0 ≤ 4 * T by linarith)
    (show 2 * (4 * T) ≤ R by linarith) hF
    (hm (4 * T) (by linarith) le_rfl)
  rw [show 2 * (2 * T) = 4 * T by ring] at h₂
  rw [show 2 * (4 * T) = 8 * T by ring] at h₃
  have h₁₂ := gpResidual_chain (show T ≤ 2 * T by linarith) h₁ h₂
  have hall := gpResidual_chain (show T ≤ 4 * T by linarith) h₁₂ h₃
  exact gpResidual_congr hall (fun _ _ => rfl) (by linarith)

private noncomputable def gpCut (q : ℝ) : GPScalar :=
  fun y => zeta0 (‖y‖ ^ 2 / q ^ 2)

private lemma gpCut_smooth (q : ℝ) : ContDiff ℝ ∞ (gpCut q) := by
  have hn : ContDiff ℝ ∞ (fun y : Euc 2 => ‖y‖ ^ 2) :=
    contDiff_norm_sq (𝕜 := ℝ)
  exact zeta0_props.1.comp (hn.div_const _)

private lemma gpCut_grad_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ q : ℝ, 0 < q →
      ∀ y ∈ closedAnnulus q (2 * q), ‖gradVec (gpCut q) y‖ ≤ K / q := by
  have hc := gpContinuous_grad (gpCut_smooth 1)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Euc 2) 2).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro q hq y hy
  let f : Euc 2 →L[ℝ] Euc 2 := q⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)
  have hf : ∀ z, f z = q⁻¹ • z := fun _ => rfl
  have he : gpCut q = fun z => gpCut 1 (f z) := by
    funext z
    unfold gpCut
    rw [hf, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq)]
    congr 1
    field_simp
  have hd := ((gpCut_smooth 1).differentiable (by simp) (f y)).hasFDerivAt.comp
    y f.hasFDerivAt
  have hg : gradVec (gpCut q) y = q⁻¹ • gradVec (gpCut 1) (f y) := by
    rw [he]
    ext i
    change fderiv ℝ (gpCut 1 ∘ f) y (EuclideanSpace.single i 1) =
      q⁻¹ * fderiv ℝ (gpCut 1) (f y) (EuclideanSpace.single i 1)
    rw [hd.fderiv, ContinuousLinearMap.comp_apply,
      hf (EuclideanSpace.single i 1), map_smul, smul_eq_mul]
  have hfy : f y ∈ Metric.closedBall (0 : Euc 2) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, hf, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq), inv_mul_eq_div,
      div_le_iff₀ hq]
    exact hy.2
  rw [hg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((hK _ hfy).trans (le_max_left _ _)) hq.le

private lemma gpSplice_grad {q : ℝ} {u v : GPScalar}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (y : Euc 2) :
    gradVec (gpSplice q u v) y =
      gradVec u y + (gpCut q y • (gradVec v y - gradVec u y) +
        (v y - u y) • gradVec (gpCut q) y) := by
  have hd₁ := (hu.differentiable (by simp) y).hasFDerivAt
  have hd₂ := (hv.differentiable (by simp) y).hasFDerivAt
  have hd₃ := ((gpCut_smooth q).differentiable (by simp) y).hasFDerivAt
  have hd : HasFDerivAt (gpSplice q u v)
      (fderiv ℝ u y + (gpCut q y • (fderiv ℝ v y - fderiv ℝ u y) +
        (v y - u y) • fderiv ℝ (gpCut q) y)) y :=
    hd₁.add (hd₃.mul (hd₂.sub hd₁))
  unfold gradVec
  rw [hd.fderiv]
  rfl

private lemma gpSplice_perp {q : ℝ} {u v : GPScalar}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (y : Euc 2) :
    perpGrad (gpSplice q u v) y =
      perpGrad u y + (gpCut q y • (perpGrad v y - perpGrad u y) +
        (v y - u y) • perpGrad (gpCut q) y) := by
  have hg := gpSplice_grad (q := q) hu hv y
  ext i
  fin_cases i
  · change -(gradVec (gpSplice q u v) y 1) =
      -(gradVec u y 1) + (gpCut q y * (-(gradVec v y 1) - -(gradVec u y 1)) +
        (v y - u y) * -(gradVec (gpCut q) y 1))
    rw [hg]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · change gradVec (gpSplice q u v) y 0 =
      gradVec u y 0 + (gpCut q y * (gradVec v y 0 - gradVec u y 0) +
        (v y - u y) * gradVec (gpCut q) y 0)
    rw [hg]
    rfl

private lemma gpSplice_error {q : ℝ} {D : GPMatrix} {b w p p' : GPScalar}
    (hb : ContDiff ℝ ∞ b) (hw : ContDiff ℝ ∞ w)
    (hp : ContDiff ℝ ∞ p) (hp' : ContDiff ℝ ∞ p') (y : Euc 2) :
    gpError D (gpSplice q b w) (gpSplice q p p') y =
      gpError D b p y +
      gpCut q y • (gpError D w p' y - gpError D b p y) +
      ((w y - b y) • fluxVec D (gpCut q) y -
        (p' y - p y) • perpGrad (gpCut q) y) := by
  unfold gpError fluxVec
  rw [gpSplice_grad hb hw, gpSplice_perp hp hp']
  simp only [map_add, map_smul, map_sub, smul_sub]
  abel

private lemma gpMat_bound (M : Mat 2) (z : Euc 2) :
    ‖Matrix.toEuclideanLin M z‖ ≤ matOpNorm M * ‖z‖ :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap.le_opNorm z

private lemma gpMedium_action {L : ℕ} {D : GPMatrix} (hD : GPMedium L D)
    (y z : Euc 2) : ‖Matrix.toEuclideanLin (D y) z‖ ≤ 2 * ‖z‖ := by
  have h := gpMat_bound (D y - 1) z
  have he : Matrix.toEuclideanLin (D y - 1) z =
      Matrix.toEuclideanLin (D y) z - z := by
    rw [map_sub, LinearMap.sub_apply]
    simp
  rw [he] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right (hD.2.2.2.2.1 y) (norm_nonneg z))
  have ha := norm_add_le (Matrix.toEuclideanLin (D y) z - z) z
  rw [sub_add_cancel] at ha
  linarith [norm_nonneg z]

private lemma gpLayer_flux_diff {l L : ℕ} {r η : ℝ}
    {B D : GPMatrix} {b b' : GPScalar} (h : GPLayerData l L r η B D b b')
    (y : Euc 2) :
    ‖fluxVec D b y - fluxVec B b y‖ ≤ η * ‖gradVec b y‖ := by
  obtain ⟨_, _, _, hr, hr', _, hη, _, _, _, he, _⟩ := h
  let M := hexBump r ((L : ℝ)⁻¹ • y)
  have hM : matOpNorm M ≤ 1 :=
    (hexBump_props hr (by linarith)).2.2.2.2.1 _
  have hact := gpMat_bound M (gradVec b y)
  have he' : fluxVec D b y - fluxVec B b y =
      η • Matrix.toEuclideanLin M (gradVec b y) := by
    unfold fluxVec
    rw [he, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    change Matrix.toEuclideanLin (B y) (gradVec b y) +
        η • Matrix.toEuclideanLin M (gradVec b y) -
        Matrix.toEuclideanLin (B y) (gradVec b y) = _
    abel
  rw [he', norm_smul, Real.norm_eq_abs, abs_of_pos hη]
  apply mul_le_mul_of_nonneg_left _ hη.le
  exact hact.trans (mul_le_of_le_one_left (norm_nonneg _) hM)

private lemma gpOuter_pointwise {L : ℕ} {q K : ℝ} {D : GPMatrix}
    {b w p p' : GPScalar} (hD : GPMedium L D)
    (hb : ContDiff ℝ ∞ b) (hw : ContDiff ℝ ∞ w)
    (hp : ContDiff ℝ ∞ p) (hp' : ContDiff ℝ ∞ p')
    (y : Euc 2) (hK : ‖gradVec (gpCut q) y‖ ≤ K / q) :
    ‖gpError D (gpSplice q b w) (gpSplice q p p') y‖ ≤
      2 * ‖gpError D b p y‖ + ‖gpError D w p' y‖ +
        (2 * |w y - b y| + |p' y - p y|) * (K / q) := by
  let f := gpError D b p y
  let g := gpError D w p' y
  let h := (w y - b y) • fluxVec D (gpCut q) y -
    (p' y - p y) • perpGrad (gpCut q) y
  have hz : ‖gpCut q y‖ ≤ 1 := by
    unfold gpCut
    rw [Real.norm_eq_abs, abs_of_nonneg (zeta0_props.2.1 _).1]
    exact (zeta0_props.2.1 _).2
  have ha : ‖gpCut q y • (g - f)‖ ≤ ‖g‖ + ‖f‖ := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (norm_sub_le _ _)
  have hh : ‖h‖ ≤ (2 * |w y - b y| + |p' y - p y|) * (K / q) := by
    unfold h
    apply (norm_sub_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      norm_perpGrad_eq_norm_gradVec]
    have hD' : ‖fluxVec D (gpCut q) y‖ ≤ 2 * (K / q) :=
      (gpMedium_action hD y _).trans (by linarith)
    linarith [mul_le_mul_of_nonneg_left hD' (abs_nonneg (w y - b y)),
      mul_le_mul_of_nonneg_left hK (abs_nonneg (p' y - p y))]
  rw [gpSplice_error hb hw hp hp']
  change ‖f + gpCut q y • (g - f) + h‖ ≤
    2 * ‖f‖ + ‖g‖ + (2 * |w y - b y| + |p' y - p y|) * (K / q)
  linarith [norm_add_le (f + gpCut q y • (g - f)) h,
    norm_add_le f (gpCut q y • (g - f))]

private noncomputable def gpMeanSq (x : ℝ) (g : GPScalar) : ℝ :=
  (volume (closedAnnulus x (2 * x))).toReal⁻¹ *
    (∫ y in closedAnnulus x (2 * x), g y ^ 2)

private lemma gpMass_control {x a b G H : ℝ} {F : GPVector} {g h : GPScalar}
    (hF : Continuous F) (hg : Continuous g) (hh : Continuous h)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hg' : gpMeanSq x g ≤ G ^ 2) (hh' : gpMeanSq x h ≤ H ^ 2)
    (he : ∀ y ∈ closedAnnulus x (2 * x), ‖F y‖ ≤ a * g y + b * h y) :
    gpMass x F ≤ 2 * (a * G + b * H) := by
  let U := closedAnnulus x (2 * x)
  let V := (volume U).toReal⁻¹
  have hV : 0 ≤ V := by unfold V; positivity
  have hiF : IntegrableOn (fun y => ‖F y‖ ^ 2) U volume :=
    (hF.norm.pow 2).continuousOn.integrableOn_compact (gpAnnulus_compact x)
  have hig : IntegrableOn (fun y => g y ^ 2) U volume :=
    (hg.pow 2).continuousOn.integrableOn_compact (gpAnnulus_compact x)
  have hih : IntegrableOn (fun y => h y ^ 2) U volume :=
    (hh.pow 2).continuousOn.integrableOn_compact (gpAnnulus_compact x)
  have hi : (∫ y in U, ‖F y‖ ^ 2) ≤
      ∫ y in U, 2 * a ^ 2 * g y ^ 2 + 2 * b ^ 2 * h y ^ 2 := by
    apply integral_mono_ae hiF
      ((hig.const_mul (2 * a ^ 2)).add (hih.const_mul (2 * b ^ 2)))
    filter_upwards [ae_restrict_mem (gpAnnulus_meas x)] with y hy
    have hs := pow_le_pow_left₀ (norm_nonneg _) (he y hy) 2
    change ‖F y‖ ^ 2 ≤ 2 * a ^ 2 * g y ^ 2 + 2 * b ^ 2 * h y ^ 2
    nlinarith [sq_nonneg (a * g y - b * h y)]
  rw [integral_add (hig.const_mul (2 * a ^ 2)) (hih.const_mul (2 * b ^ 2)),
    integral_const_mul, integral_const_mul] at hi
  have h₁ := mul_le_mul_of_nonneg_left hi hV
  have h₂ := mul_le_mul_of_nonneg_left hg' (show 0 ≤ 2 * a ^ 2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hh' (show 0 ≤ 2 * b ^ 2 by positivity)
  change 2 * a ^ 2 * (V * (∫ y in U, g y ^ 2)) ≤ 2 * a ^ 2 * G ^ 2 at h₂
  change 2 * b ^ 2 * (V * (∫ y in U, h y ^ 2)) ≤ 2 * b ^ 2 * H ^ 2 at h₃
  change Real.sqrt (V * (∫ y in U, ‖F y‖ ^ 2)) ≤ 2 * (a * G + b * H)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hab : 0 ≤ a * G * (b * H) := by positivity
  linarith [sq_nonneg (a * G), sq_nonneg (b * H)]

private noncomputable def gpBaseSize (T : ℝ) (b : GPScalar) : GPScalar :=
  fun y => 1 + ‖gradVec b y‖ + |y 0 - b y| / T

private noncomputable def gpChangeSize (L : ℝ) (b b' p p' : GPScalar) : GPScalar :=
  fun y => (2 * |b' y - b y| + |p' y - p y|) / L

private noncomputable def gpHexRms (L : ℝ) (f : GPScalar) : ℝ :=
  Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, f z ^ 2))

private lemma gpHexRms_nonneg (L : ℝ) (f : GPScalar) :
    0 ≤ gpHexRms L f :=
  Real.sqrt_nonneg _

private lemma gpHex_integrable {f : GPScalar} (hf : Continuous f) (L : ℝ) :
    IntegrableOn f (hexCell L) volume := by
  let v : ℝ × ℝ → Euc 2 := fun p =>
    (L * p.1) • vHex1 + (L * p.2) • vHex2
  have hv : Continuous v :=
    ((continuous_const.mul continuous_fst).smul continuous_const).add
      ((continuous_const.mul continuous_snd).smul continuous_const)
  have hk := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  apply (hf.continuousOn.integrableOn_compact (hk.image hv)).mono_set
  rintro y ⟨s, hs, t, ht, rfl⟩
  exact ⟨(s, t), ⟨Set.Ico_subset_Icc_self hs, Set.Ico_subset_Icc_self ht⟩, rfl⟩

private lemma gpGrad_coord_smooth {u : GPScalar} (hu : ContDiff ℝ ∞ u)
    (i : Fin 2) : ContDiff ℝ ∞ (fun y => gradVec u y i) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  exact hd.clm_apply contDiff_const

private lemma gpSmooth_flux {A : GPMatrix} {u : GPScalar}
    (hA : IsSmoothMat A) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fluxVec A u) := by
  have h : ContDiff ℝ ∞ (fun y : Euc 2 => fun i : Fin 2 => fluxVec A u y i) := by
    apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ ∞ (fun y => ∑ j : Fin 2, A y i j * gradVec u y j)
    simp only [Fin.sum_univ_two]
    exact ((hA i 0).mul (gpGrad_coord_smooth hu 0)).add
      ((hA i 1).mul (gpGrad_coord_smooth hu 1))
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp h

private lemma gpGrad_periodic {L : ℝ} {u : GPScalar}
    (hu : ContDiff ℝ ∞ u) (hp : IsHexPeriodic L u) :
    IsHexPeriodic L (gradVec u) := by
  intro y m n
  let v := L • hexLatticeVec m n
  let f : Euc 2 → Euc 2 := fun z => z + v
  have hf : HasFDerivAt f (ContinuousLinearMap.id ℝ (Euc 2)) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).add_const v
  have he : u ∘ f = u := funext fun z => hp z m n
  have hd := (hu.differentiable (by simp) (f y)).hasFDerivAt.comp y hf
  rw [he] at hd
  have hder : fderiv ℝ u y = fderiv ℝ u (f y) := by
    simpa using hd.fderiv
  change gradVec u (f y) = gradVec u y
  unfold gradVec
  rw [hder]

private lemma gpGrad_add_coord {χ : GPScalar} (hχ : ContDiff ℝ ∞ χ)
    (y : Euc 2) :
    gradVec (fun z => z 0 + χ z) y =
      EuclideanSpace.single 0 1 + gradVec χ y := by
  let p : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hd : HasFDerivAt (fun z : Euc 2 => z 0 + χ z)
      (p + fderiv ℝ χ y) y :=
    p.hasFDerivAt.add (hχ.differentiable (by simp) y).hasFDerivAt
  ext i
  unfold gradVec
  rw [hd.fderiv]
  change (EuclideanSpace.single i (1 : ℝ)) (0 : Fin 2) +
      fderiv ℝ χ y (EuclideanSpace.single i 1) =
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) i +
      fderiv ℝ χ y (EuclideanSpace.single i 1)
  simp [eq_comm]

private lemma gpGrad_sub {u v : GPScalar}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (y : Euc 2) :
    gradVec (fun z => u z - v z) y = gradVec u y - gradVec v y := by
  have hd : HasFDerivAt (fun z => u z - v z)
      (fderiv ℝ u y - fderiv ℝ v y) y :=
    (hu.differentiable (by simp) y).hasFDerivAt.sub
      (hv.differentiable (by simp) y).hasFDerivAt
  unfold gradVec
  rw [hd.fderiv]
  rfl

private lemma gpDiv_sub {F G : GPVector}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (y : Euc 2) :
    divVec (fun z => F z - G z) y = divVec F y - divVec G y := by
  unfold divVec
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let p : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hf : DifferentiableAt ℝ (fun z => F z i) y :=
    (p.contDiff.comp hF).differentiable (by simp) y
  have hg : DifferentiableAt ℝ (fun z => G z i) y :=
    (p.contDiff.comp hG).differentiable (by simp) y
  have hd : HasFDerivAt (fun z => F z i - G z i)
      (fderiv ℝ (fun z => F z i) y - fderiv ℝ (fun z => G z i) y) y :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  change fderiv ℝ (fun z => F z i - G z i) y (EuclideanSpace.single i 1) = _
  rw [hd.fderiv]
  rfl

private lemma gpInner_quad (M : Mat 2) (v : Euc 2) :
    inner ℝ (Matrix.toEuclideanLin M v) v = quadForm M v := by
  change (∑ i : Fin 2, v i * (∑ j : Fin 2, M i j * v j)) =
    ∑ i : Fin 2, ∑ j : Fin 2, M i j * v i * v j
  simp only [Fin.sum_univ_two]
  ring

private lemma gpHexRms_grad_coord {L : ℝ} {u : GPScalar}
    (hu : ContDiff ℝ ∞ u) (i : Fin 2) :
    gpHexRms L (fun y => gradVec u y i) ≤
      gpHexRms L (fun y => ‖gradVec u y‖) := by
  unfold gpHexRms
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono
    (gpHex_integrable ((gpGrad_coord_smooth hu i).continuous.pow 2) L)
    (gpHex_integrable ((gpContinuous_grad hu).norm.pow 2) L)
  intro y
  have h : ‖gradVec u y i‖ ≤ ‖gradVec u y‖ := PiLp.norm_apply_le _ _
  change (gradVec u y i) ^ 2 ≤ ‖gradVec u y‖ ^ 2
  simpa only [Real.norm_eq_abs, sq_abs] using
    (pow_le_pow_left₀ (norm_nonneg _) h 2)

private def GPPeriodicAvg (K : ℝ) : Prop :=
  ∀ {L x : ℝ} {f : GPScalar}, 0 < L → 4 * L ≤ x →
    ContDiff ℝ ∞ f → IsHexPeriodic L f →
      gpMeanSq x f ≤ (K * gpHexRms L f) ^ 2

private lemma gpPeriodic_avg_exists :
    ∃ K : ℝ, 0 < K ∧ GPPeriodicAvg K := by
  obtain ⟨K, hK, havg⟩ := annular_avg_bound
  refine ⟨K, hK, ?_⟩
  intro L x f hL hx hf hp
  have h := havg L x hL hx (fun z _ => f z) (gpHexRms L f)
    (gpHexRms_nonneg _ _) (fun _ => hf) (fun _ => contDiff_const)
    ((hf.comp contDiff_fst).of_le (by simp))
    (fun _ => hp) (fun _ _ => rfl) (by
      intro θ
      simp [gpHexRms])
  exact (Real.sqrt_le_iff.mp h.2).2

private lemma gpHex_one_norm : ‖vHex1‖ = 1 := by
  have he : vHex1 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i
    change (![1, 0] : Fin 2 → ℝ) i =
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) i
    fin_cases i <;> simp
  rw [he]
  simp

private lemma gpHex_shift {L : ℝ} {f : GPScalar} (hp : IsHexPeriodic L f)
    (y : Euc 2) (n : ℤ) :
    f (y + ((n : ℝ) * L) • vHex1) = f y := by
  have h := hp y n 0
  simp only [hexLatticeVec, Int.cast_zero, zero_smul, add_zero, smul_smul] at h
  rw [mul_comm (n : ℝ) L]
  exact h

private lemma gpMeanSq_zero_inside {x : ℝ} {f : GPScalar}
    (hf : Continuous f) (h : gpMeanSq x f ≤ 0)
    (y : Euc 2) (hy : x < ‖y‖) (hy' : ‖y‖ < 2 * x) :
    f y = 0 := by
  by_contra hne
  let U := closedAnnulus x (2 * x)
  let V := {z : Euc 2 | x < ‖z‖ ∧ ‖z‖ < 2 * x ∧ 0 < f z ^ 2}
  have ho : IsOpen V :=
    (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const (hf.pow 2)))
  have hpos : 0 < volume V :=
    ho.measure_pos volume ⟨y, hy, hy', sq_pos_of_ne_zero hne⟩
  have hsub : V ⊆ U := fun _ hz => ⟨hz.1.le, hz.2.1.le⟩
  have hvol : 0 < (volume U).toReal :=
    ENNReal.toReal_pos (hpos.trans_le (measure_mono hsub)).ne'
      (gpAnnulus_compact x).measure_lt_top.ne
  have hi : IntegrableOn (fun z => f z ^ 2) U volume :=
    (hf.pow 2).continuousOn.integrableOn_compact (gpAnnulus_compact x)
  have he : (∫ z in U, f z ^ 2) = 0 := by
    apply le_antisymm _ (integral_nonneg fun z => sq_nonneg _)
    change (volume U).toReal⁻¹ * (∫ z in U, f z ^ 2) ≤ 0 at h
    exact nonpos_of_mul_nonpos_right h (inv_pos.mpr hvol)
  have hae : (fun z => f z ^ 2) =ᵐ[volume.restrict U] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hi).mp he
  have hz : (volume.restrict U) V = 0 := by
    apply measure_mono_null _ (ae_iff.mp hae)
    intro z hz
    exact ne_of_gt hz.2.2
  rw [Measure.restrict_apply ho.measurableSet, Set.inter_eq_self_of_subset_left hsub] at hz
  exact hpos.ne' hz

private lemma gpHexRms_zero {L : ℝ} {f : GPScalar}
    (hL : 0 < L) (hf : ContDiff ℝ ∞ f) (hp : IsHexPeriodic L f)
    (hz : gpHexRms L f = 0) :
    ∀ y, f y = 0 := by
  obtain ⟨K, _, havg⟩ := gpPeriodic_avg_exists
  have hfar : ∀ y : Euc 2, 6 * L ≤ ‖y‖ → f y = 0 := by
    intro y hy
    let x := (3 / 4 : ℝ) * ‖y‖
    have hx : 4 * L ≤ x := by unfold x; linarith
    have h := havg hL hx hf hp
    rw [hz, mul_zero, zero_pow (by decide : 2 ≠ 0)] at h
    exact gpMeanSq_zero_inside hf.continuous h y
      (by unfold x; linarith) (by unfold x; linarith)
  intro y
  rcases le_or_gt (6 * L) ‖y‖ with hy | hy
  · exact hfar y hy
  · have he := gpHex_shift hp y 14
    norm_num at he
    rw [← he]
    apply hfar
    have h := norm_sub_le (y + (14 * L) • vHex1) y
    rw [add_sub_cancel_left, norm_smul, gpHex_one_norm, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 14 * L)] at h
    linarith

private lemma gpCell_unique_corrector {L : ℕ} {A : GPMatrix}
    {b χ p : GPScalar}
    (hL : 0 < (L : ℝ)) (hA : GPMedium L A) (hb : GPCell (L : ℝ) A b)
    (hχ : ContDiff ℝ ∞ χ) (hper : IsHexPeriodic (L : ℝ) χ)
    (hmean : (∫ z in hexCell (L : ℝ), χ z) = 0)
    (hp : ContDiff ℝ ∞ p)
    (hflux : ∀ y, perpGrad p y = Matrix.toEuclideanLin (A y)
      (EuclideanSpace.single 0 1 + gradVec χ y)) :
    b = fun y => y 0 + χ y := by
  obtain ⟨χ₀, hχ₀, hper₀, hmean₀, hb₀⟩ := hb.2.1
  let u : GPScalar := fun z => χ₀ z - χ z
  let F : GPVector := fun z => fluxVec A b z - perpGrad p z
  have hu : ContDiff ℝ ∞ u := hχ₀.sub hχ
  have hup : IsHexPeriodic (L : ℝ) u := by
    intro z m n
    unfold u
    rw [hper₀, hper]
  have hum : (∫ z in hexCell (L : ℝ), u z) = 0 := by
    unfold u
    rw [integral_sub (gpHex_integrable hχ₀.continuous _)
      (gpHex_integrable hχ.continuous _), hmean₀, hmean, sub_zero]
  have hF : ContDiff ℝ ∞ F :=
    (gpSmooth_flux hA.1 hb.1).sub (gpSmooth_perp hp)
  have heF : ∀ y, F y = Matrix.toEuclideanLin (A y) (gradVec u y) := by
    intro y
    unfold F fluxVec u
    rw [hb₀, gpGrad_add_coord hχ₀, hflux, gpGrad_sub hχ₀ hχ,
      ← map_sub, add_sub_add_left_eq_sub]
  have hFp : IsHexPeriodic (L : ℝ) F := by
    intro z m n
    rw [heF, heF, hA.2.2.1 z m n, gpGrad_periodic hu hup z m n]
  have hdiv : ∀ y, divVec F y = 0 := by
    intro y
    unfold F
    rw [gpDiv_sub (gpSmooth_flux hA.1 hb.1) (gpSmooth_perp hp),
      hb.2.2, divVec_perpGrad_eq_zero (hp.of_le (by simp)), sub_zero]
  have hwork := ibp_hexCell hL hF hFp hu hup
  simp only [hdiv, zero_mul, integral_zero] at hwork
  have hwork' : (∫ z in hexCell (L : ℝ), inner ℝ (F z) (gradVec u z)) = 0 :=
    neg_eq_zero.mp hwork.symm
  have hi := gpHex_integrable ((gpContinuous_grad hu).norm.pow 2) (L : ℝ)
  have hj := gpHex_integrable
    (hF.continuous.inner (gpContinuous_grad hu)) (L : ℝ)
  have hle : (∫ z in hexCell (L : ℝ), (1 / 2 : ℝ) * ‖gradVec u z‖ ^ 2) ≤
      ∫ z in hexCell (L : ℝ), inner ℝ (F z) (gradVec u z) := by
    apply integral_mono (hi.const_mul (1 / 2 : ℝ)) hj
    intro z
    change (1 / 2 : ℝ) * ‖gradVec u z‖ ^ 2 ≤ inner ℝ (F z) (gradVec u z)
    rw [heF, gpInner_quad]
    exact (hA.2.2.2.2.2.2 z (gradVec u z)).1
  rw [integral_const_mul, hwork'] at hle
  have hgrad : (∫ z in hexCell (L : ℝ), ‖gradVec u z‖ ^ 2) = 0 := by
    apply le_antisymm _ (integral_nonneg fun z => sq_nonneg _)
    linarith
  obtain ⟨P, _, hP⟩ := poincare_hexCell
  have h := hP (L : ℝ) hL u hu hup hum
  rw [hgrad, mul_zero, Real.sqrt_zero, mul_zero] at h
  have hz : gpHexRms (L : ℝ) u = 0 := by
    apply le_antisymm _ (gpHexRms_nonneg _ _)
    exact nonpos_of_mul_nonpos_right h (inv_pos.mpr hL)
  have he := gpHexRms_zero hL hu hup hz
  rw [hb₀]
  funext y
  exact congrArg (fun t => y 0 + t) (sub_eq_zero.mp (he y))

private noncomputable def gpStream (a : ℝ) (ψ : GPScalar) : GPScalar :=
  fun y => ψ y - a * y 1

private lemma gpStream_smooth {ψ : GPScalar} (hψ : ContDiff ℝ ∞ ψ) (a : ℝ) :
    ContDiff ℝ ∞ (gpStream a ψ) :=
  hψ.sub (contDiff_const.mul
    (EuclideanSpace.proj 1 : Euc 2 →L[ℝ] ℝ).contDiff)

private lemma gpStream_perp {ψ : GPScalar} (hψ : ContDiff ℝ ∞ ψ)
    (a : ℝ) (y : Euc 2) :
    perpGrad (gpStream a ψ) y =
      perpGrad ψ y + a • EuclideanSpace.single 0 1 := by
  let p : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hd : HasFDerivAt (gpStream a ψ) (fderiv ℝ ψ y - a • p) y :=
    (hψ.differentiable (by simp) y).hasFDerivAt.sub (p.hasFDerivAt.const_smul a)
  unfold perpGrad
  rw [hd.fderiv]
  ext i
  fin_cases i
  · change -(fderiv ℝ ψ y (EuclideanSpace.single 1 1) -
        a * (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1) =
      -(fderiv ℝ ψ y (EuclideanSpace.single 1 1)) +
        a * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0
    simp
    <;> ring
  · change fderiv ℝ ψ y (EuclideanSpace.single 0 1) -
        a * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 =
      fderiv ℝ ψ y (EuclideanSpace.single 0 1) +
        a * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1
    simp

private lemma gpCell_stream {L : ℕ} {A : GPMatrix} {b χ ψ : GPScalar} {a : ℝ}
    (hL : 0 < (L : ℝ)) (hA : GPMedium L A) (hb : GPCell (L : ℝ) A b)
    (hχ : ContDiff ℝ ∞ χ) (hper : IsHexPeriodic (L : ℝ) χ)
    (hmean : (∫ z in hexCell (L : ℝ), χ z) = 0)
    (hψ : ContDiff ℝ ∞ ψ)
    (hflux : ∀ z, Matrix.toEuclideanLin (A z)
      (EuclideanSpace.single 0 1 + gradVec χ z) -
        a • EuclideanSpace.single 0 1 = perpGrad ψ z) :
    b = (fun y => y 0 + χ y) ∧
    ∀ y, perpGrad (gpStream a ψ) y = fluxVec A b y := by
  have hf : ∀ y, perpGrad (gpStream a ψ) y =
      Matrix.toEuclideanLin (A y) (EuclideanSpace.single 0 1 + gradVec χ y) := by
    intro y
    rw [gpStream_perp hψ, ← hflux, sub_add_cancel]
  have he := gpCell_unique_corrector hL hA hb hχ hper hmean
    (gpStream_smooth hψ a) hf
  refine ⟨he, ?_⟩
  intro y
  unfold fluxVec
  rw [he, gpGrad_add_coord hχ, hf]

private lemma gpAnnulus_volume_compare {L : ℝ} (hL : 0 < L) :
    (volume (closedAnnulus (4 * L) (2 * (4 * L)))).toReal ≤
      64 * (volume (closedAnnulus L (2 * L))).toReal := by
  let B := fun x : ℝ => Metric.ball (0 : Euc 2) x
  let U := closedAnnulus L (2 * L)
  have hsub : B (2 * L) ⊆ U ∪ B L := by
    intro y hy
    by_cases h : y ∈ B L
    · exact Or.inr h
    · exact Or.inl (gpPiece_subset (x := L) (t := 2 * L) le_rfl ⟨hy, h⟩)
  have hU : volume U ≠ ⊤ := (gpAnnulus_compact L).measure_lt_top.ne
  have hB : ∀ x : ℝ, volume (B x) ≠ ⊤ := fun _ => measure_ball_lt_top.ne
  have h₁ := (measure_mono hsub (μ := volume)).trans (measure_union_le U (B L))
  have h₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hU, hB L⟩) h₁
  rw [ENNReal.toReal_add hU (hB L)] at h₂
  have hscale : ∀ a : ℝ, 0 < a →
      (volume (B (a * L))).toReal = a ^ 2 * (volume (B L)).toReal := by
    intro a ha
    unfold B
    rw [Measure.addHaar_ball_mul_of_pos]
    · simp [ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal ha.le, finrank_euclideanSpace, sq_nonneg]
    · exact ha
  rw [hscale 2 (by norm_num)] at h₂
  have h₃ : (volume (B L)).toReal ≤ (volume U).toReal := by
    linarith [ENNReal.toReal_nonneg (a := volume (B L))]
  have h₄ : closedAnnulus (4 * L) (2 * (4 * L)) ⊆ B (8 * L + L) := by
    intro y hy
    have hy' := hy.2
    change y ∈ Metric.ball (0 : Euc 2) (8 * L + L)
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have h₅ := ENNReal.toReal_mono (hB _) (measure_mono h₄)
  rw [show 8 * L + L = 9 * L by ring, hscale 9 (by norm_num)] at h₅
  change _ ≤ 64 * (volume U).toReal
  linarith [ENNReal.toReal_nonneg (a := volume (B L))]

private lemma gpAnnulus_volume_pos {x : ℝ} (hx : 0 < x) :
    0 < (volume (closedAnnulus x (2 * x))).toReal := by
  let V := {y : Euc 2 | x < ‖y‖ ∧ ‖y‖ < 2 * x}
  have ho : IsOpen V :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hn : V.Nonempty := by
    refine ⟨((3 / 2 : ℝ) * x) • vHex1, ?_⟩
    change x < ‖((3 / 2 : ℝ) * x) • vHex1‖ ∧
      ‖((3 / 2 : ℝ) * x) • vHex1‖ < 2 * x
    rw [norm_smul, gpHex_one_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < (3 / 2 : ℝ) * x)]
    constructor <;> linarith
  have hsub : V ⊆ closedAnnulus x (2 * x) := fun _ hy => ⟨hy.1.le, hy.2.le⟩
  exact ENNReal.toReal_pos
    ((ho.measure_pos volume hn).trans_le (measure_mono hsub)).ne'
    (gpAnnulus_compact x).measure_lt_top.ne

private lemma gpPeriodic_switch {K L : ℝ} {f : GPScalar}
    (havg : GPPeriodicAvg K) (hL : 0 < L)
    (hf : ContDiff ℝ ∞ f) (hp : IsHexPeriodic L f) :
    gpMeanSq L f ≤ (8 * K * gpHexRms L f) ^ 2 := by
  let U := closedAnnulus L (2 * L)
  let V := closedAnnulus (4 * L) (2 * (4 * L))
  let v := (6 * L) • vHex1
  let g : GPScalar := fun y => f y ^ 2
  have hv : ‖v‖ = 6 * L := by
    unfold v
    rw [norm_smul, gpHex_one_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 6 * L)]
  have hsub : ∀ y : Euc 2, y + -v ∈ U → y ∈ V := by
    intro y hy
    have h₁ : ‖y + -v‖ ≤ 2 * L := hy.2
    have h₂ := norm_add_le (y + -v) v
    rw [add_assoc, neg_add_cancel, add_zero, hv] at h₂
    have h₃ := norm_sub_le y (y + -v)
    rw [sub_add_eq_sub_sub, sub_self, zero_sub, neg_neg, hv] at h₃
    exact ⟨by linarith, by linarith⟩
  have hi : Integrable (V.indicator g) volume :=
    ((hf.continuous.pow 2).continuousOn.integrableOn_compact
      (gpAnnulus_compact (4 * L))).integrable_indicator (gpAnnulus_meas _)
  have hle : (∫ y in U, g y) ≤ ∫ y in V, g y := by
    rw [← integral_indicator (gpAnnulus_meas L),
      ← integral_indicator (gpAnnulus_meas (4 * L))]
    calc
      _ = ∫ y, U.indicator g (y + -v) := by rw [integral_add_right_eq_self]
      _ ≤ ∫ y, V.indicator g y := by
        have hnn : (0 : GPScalar) ≤ᵐ[volume]
            (fun y => U.indicator g (y + -v)) := by
          filter_upwards with y
          change (0 : ℝ) ≤ U.indicator g (y + -v)
          by_cases hy : y + -v ∈ U
          · rw [Set.indicator_of_mem hy]
            exact sq_nonneg (f (y + -v))
          · simp [Set.indicator, hy]
        apply integral_mono_of_nonneg hnn hi
        filter_upwards with y
        change U.indicator g (y + -v) ≤ V.indicator g y
        by_cases hy : y + -v ∈ U
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hsub y hy)]
          have he := gpHex_shift hp (y + -v) 6
          norm_num at he
          change f (y + -v + v) = f (y + -v) at he
          rw [add_assoc, neg_add_cancel, add_zero] at he
          unfold g
          rw [he]
        · rw [Set.indicator_of_notMem hy]
          by_cases hy' : y ∈ V
          · rw [Set.indicator_of_mem hy']
            exact sq_nonneg (f y)
          · simp [Set.indicator, hy']
  have hbig := havg hL (show 4 * L ≤ 4 * L from le_rfl) hf hp
  have hV : 0 < (volume V).toReal := gpAnnulus_volume_pos (by positivity)
  have hU : 0 < (volume U).toReal := gpAnnulus_volume_pos hL
  change (volume V).toReal⁻¹ * (∫ y in V, g y) ≤ (K * gpHexRms L f) ^ 2 at hbig
  change (volume U).toReal⁻¹ * (∫ y in U, g y) ≤ _
  rw [inv_mul_eq_div, div_le_iff₀ hV] at hbig
  rw [inv_mul_eq_div, div_le_iff₀ hU]
  have hvol : (volume V).toReal ≤ 64 * (volume U).toReal :=
    gpAnnulus_volume_compare hL
  calc
    _ ≤ (K * gpHexRms L f) ^ 2 * (volume V).toReal := hle.trans hbig
    _ ≤ (K * gpHexRms L f) ^ 2 * (64 * (volume U).toReal) :=
      mul_le_mul_of_nonneg_left hvol (sq_nonneg _)
    _ = _ := by ring

private lemma gpMeanSq_one (x : ℝ) :
    gpMeanSq x (fun _ => 1) ≤ 1 ^ 2 := by
  let U := closedAnnulus x (2 * x)
  change (volume U).toReal⁻¹ * (∫ _y in U, (1 : ℝ) ^ 2) ≤ 1 ^ 2
  rw [one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  by_cases h : (volume U).toReal = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h]

private lemma gpMeanSq_mix {x a b G H : ℝ} {f g h : GPScalar}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hg' : gpMeanSq x g ≤ G ^ 2) (hh' : gpMeanSq x h ≤ H ^ 2)
    (he : ∀ y ∈ closedAnnulus x (2 * x), |f y| ≤ a * |g y| + b * |h y|) :
    gpMeanSq x f ≤ (2 * (a * G + b * H)) ^ 2 := by
  let F : GPVector := fun y => f y • vHex1
  have hF : Continuous F := hf.smul continuous_const
  have hn : ∀ y, ‖F y‖ = |f y| := by
    intro y
    simp [F, norm_smul, gpHex_one_norm]
  have hg₁ : gpMeanSq x (fun y => |g y|) ≤ G ^ 2 := by
    simpa only [gpMeanSq, sq_abs] using hg'
  have hh₁ : gpMeanSq x (fun y => |h y|) ≤ H ^ 2 := by
    simpa only [gpMeanSq, sq_abs] using hh'
  have hm := gpMass_control hF hg.abs hh.abs ha hb hG hH hg₁ hh₁ (by
    intro y hy
    rw [hn]
    exact he y hy)
  unfold gpMass at hm
  simp only [hn, sq_abs] at hm
  exact (Real.sqrt_le_iff.mp hm).2

private lemma gpMeanSq_mono_bound {x M N : ℝ} {f : GPScalar}
    (h : gpMeanSq x f ≤ M ^ 2) (hM : 0 ≤ M) (hle : M ≤ N) :
    gpMeanSq x f ≤ N ^ 2 :=
  h.trans (pow_le_pow_left₀ hM hle 2)

private lemma gpBase_estimate {K C l T x : ℝ} {χ b : GPScalar}
    (hK : 0 < K) (hC : 0 < C) (havg : GPPeriodicAvg K)
    (hl : 0 < l) (hlT : 4 * l ≤ T) (hx : T ≤ x)
    (hχ : ContDiff ℝ ∞ χ) (hp : IsHexPeriodic l χ)
    (hb : b = fun y => y 0 + χ y)
    (hgrad : gpHexRms l (fun y => ‖gradVec χ y‖) ≤ C)
    (hval : gpHexRms l χ ≤ C * l) :
    gpMeanSq x (gpBaseSize T b) ≤ (8 + 12 * K * C) ^ 2 := by
  let g : Fin 2 → GPScalar := fun i y => gradVec χ y i
  let G : GPScalar := fun y => |g 0 y| + |g 1 y|
  let H : GPScalar := fun y => 2 + |χ y| / T
  have hT : 0 < T := by linarith
  have hg : ∀ i, Continuous (g i) := fun i => (gpGrad_coord_smooth hχ i).continuous
  have hG : Continuous G := (hg 0).abs.add (hg 1).abs
  have hH : Continuous H := continuous_const.add (hχ.continuous.abs.div_const _)
  have hgc : ∀ i, gpMeanSq x (g i) ≤ (K * C) ^ 2 := by
    intro i
    have hper : IsHexPeriodic l (g i) := by
      intro y m n
      unfold g
      rw [gpGrad_periodic hχ hp y m n]
    have h := havg hl (hlT.trans hx) (gpGrad_coord_smooth hχ i) hper
    exact gpMeanSq_mono_bound h
      (mul_nonneg hK.le (gpHexRms_nonneg _ _))
      (mul_le_mul_of_nonneg_left ((gpHexRms_grad_coord hχ i).trans hgrad) hK.le)
  have hG' : gpMeanSq x G ≤ (4 * K * C) ^ 2 := by
    have h := gpMeanSq_mix hG (hg 0) (hg 1) zero_le_one zero_le_one
      (mul_pos hK hC).le (mul_pos hK hC).le (hgc 0) (hgc 1) (by
        intro y _
        unfold G
        rw [abs_of_nonneg (by positivity : 0 ≤ |g 0 y| + |g 1 y|)]
        simp)
    have he : 2 * (1 * (K * C) + 1 * (K * C)) = 4 * K * C := by ring
    rw [he] at h
    exact h
  have hχ' : gpMeanSq x χ ≤ (K * (C * l)) ^ 2 :=
    gpMeanSq_mono_bound (havg hl (hlT.trans hx) hχ hp)
      (mul_nonneg hK.le (gpHexRms_nonneg _ _))
      (mul_le_mul_of_nonneg_left hval hK.le)
  have hH' : gpMeanSq x H ≤ (4 + 2 * K * C) ^ 2 := by
    have h := gpMeanSq_mix hH (continuous_const (y := (1 : ℝ))) hχ.continuous
      (show (0 : ℝ) ≤ 2 by norm_num) (inv_pos.mpr hT).le
      zero_le_one (show 0 ≤ K * (C * l) by positivity)
      (gpMeanSq_one x) hχ' (by
        intro y _
        unfold H
        rw [abs_of_nonneg (by positivity : 0 ≤ 2 + |χ y| / T),
          abs_one, inv_mul_eq_div, mul_one])
    apply gpMeanSq_mono_bound h (by positivity)
    have he : T⁻¹ * (K * (C * l)) ≤ K * C := by
      rw [inv_mul_eq_div, div_le_iff₀ hT]
      have hle := mul_le_mul_of_nonneg_left (show l ≤ T by linarith)
        (mul_pos hK hC).le
      linarith
    linarith
  have hbc : ContDiff ℝ ∞ b := by
    rw [hb]
    exact (EuclideanSpace.proj 0 : Euc 2 →L[ℝ] ℝ).contDiff.add hχ
  have hf : Continuous (gpBaseSize T b) :=
    (continuous_const.add (gpContinuous_grad hbc).norm).add
      (((EuclideanSpace.proj 0 : Euc 2 →L[ℝ] ℝ).continuous.sub
        hbc.continuous).abs.div_const _)
  have h := gpMeanSq_mix hf hG hH zero_le_one zero_le_one
    (show 0 ≤ 4 * K * C by positivity) (show 0 ≤ 4 + 2 * K * C by positivity)
    hG' hH' (by
      intro y _
      have hnorm : ‖gradVec χ y‖ ≤ G y := by
        have he : gradVec χ y =
            g 0 y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            g 1 y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
          ext i
          fin_cases i <;> simp [g]
        have hle := norm_add_le
          (g 0 y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (g 1 y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        rw [← he] at hle
        simpa [G, norm_smul] using hle
      have hgb : ‖gradVec b y‖ ≤ 1 + G y := by
        rw [hb, gpGrad_add_coord hχ]
        apply (norm_add_le _ _).trans
        simpa using add_le_add_right hnorm 1
      have he : |y 0 - b y| = |χ y| := by
        rw [hb]
        simp
      have hg₀ : 0 ≤ G y := by unfold G; positivity
      have hh₀ : 0 ≤ H y := by unfold H; positivity
      unfold gpBaseSize
      rw [he, abs_of_nonneg (by positivity :
        0 ≤ 1 + ‖gradVec b y‖ + |χ y| / T),
        abs_of_nonneg hg₀, abs_of_nonneg hh₀]
      unfold H
      linarith)
  have he : 2 * (1 * (4 * K * C) + 1 * (4 + 2 * K * C)) =
      8 + 12 * K * C := by ring
  rw [he] at h
  exact h

private lemma gpChange_estimate {K C L η a a' : ℝ}
    {χ χ' ψ ψ' b b' : GPScalar}
    (hK : 0 < K) (hC : 0 < C) (havg : GPPeriodicAvg K)
    (hL : 0 < L) (hη : 0 < η)
    (hχ : ContDiff ℝ ∞ χ) (hχ' : ContDiff ℝ ∞ χ')
    (hψ : ContDiff ℝ ∞ ψ) (hψ' : ContDiff ℝ ∞ ψ')
    (hperχ : IsHexPeriodic L (fun z => χ' z - χ z))
    (hperψ : IsHexPeriodic L (fun z => ψ' z - ψ z))
    (hb : b = fun y => y 0 + χ y) (hb' : b' = fun y => y 0 + χ' y)
    (ha : |a' - a| ≤ 2 * η)
    (hχv : gpHexRms L (fun z => χ' z - χ z) ≤ C * η * L)
    (hψv : gpHexRms L (fun z => ψ' z - ψ z) ≤ C * η * L) :
    gpMeanSq L (gpChangeSize L b b' (gpStream a ψ) (gpStream a' ψ')) ≤
      ((8 + 96 * K * C) * η) ^ 2 := by
  let g : GPScalar := fun y => χ' y - χ y
  let h : GPScalar := fun y => ψ' y - ψ y
  let f : GPScalar := fun y => (2 * |g y| + |h y|) / L
  let F := gpChangeSize L b b' (gpStream a ψ) (gpStream a' ψ')
  have hg : ContDiff ℝ ∞ g := hχ'.sub hχ
  have hh : ContDiff ℝ ∞ h := hψ'.sub hψ
  have hf : Continuous f :=
    ((continuous_const.mul hg.continuous.abs).add hh.continuous.abs).div_const _
  have hbc : Continuous b := by
    rw [hb]
    exact (EuclideanSpace.proj 0 : Euc 2 →L[ℝ] ℝ).continuous.add hχ.continuous
  have hbc' : Continuous b' := by
    rw [hb']
    exact (EuclideanSpace.proj 0 : Euc 2 →L[ℝ] ℝ).continuous.add hχ'.continuous
  have hF : Continuous F :=
    ((continuous_const.mul (hbc'.sub hbc).abs).add
      ((gpStream_smooth hψ' a').continuous.sub
        (gpStream_smooth hψ a).continuous).abs).div_const _
  have hg' : gpMeanSq L g ≤ (8 * K * (C * η * L)) ^ 2 :=
    gpMeanSq_mono_bound (gpPeriodic_switch havg hL hg hperχ)
      (mul_nonneg (by positivity) (gpHexRms_nonneg _ _))
      (mul_le_mul_of_nonneg_left hχv (by positivity))
  have hh' : gpMeanSq L h ≤ (8 * K * (C * η * L)) ^ 2 :=
    gpMeanSq_mono_bound (gpPeriodic_switch havg hL hh hperψ)
      (mul_nonneg (by positivity) (gpHexRms_nonneg _ _))
      (mul_le_mul_of_nonneg_left hψv (by positivity))
  have hf' : gpMeanSq L f ≤ (48 * K * C * η) ^ 2 := by
    have hm := gpMeanSq_mix hf hg.continuous hh.continuous
      (show 0 ≤ 2 / L by positivity) (inv_pos.mpr hL).le
      (show 0 ≤ 8 * K * (C * η * L) by positivity)
      (show 0 ≤ 8 * K * (C * η * L) by positivity) hg' hh' (by
        intro y _
        unfold f
        rw [abs_of_nonneg (by positivity : 0 ≤ (2 * |g y| + |h y|) / L)]
        exact le_of_eq (by ring))
    have he : 2 * (2 / L * (8 * K * (C * η * L)) +
        L⁻¹ * (8 * K * (C * η * L))) = 48 * K * C * η := by
      field_simp
      <;> ring
    rw [he] at hm
    exact hm
  have hm := gpMeanSq_mix hF hf (continuous_const (y := (1 : ℝ)))
    zero_le_one (show 0 ≤ 4 * η by positivity)
    (show 0 ≤ 48 * K * C * η by positivity) zero_le_one hf' (gpMeanSq_one L) (by
      intro y hy
      have hcoord : |y 1| ≤ 2 * L := by
        have h₁ : ‖y 1‖ ≤ ‖y‖ := PiLp.norm_apply_le _ _
        exact h₁.trans hy.2
      have hdiff : |gpStream a' ψ' y - gpStream a ψ y| ≤
          |h y| + 4 * η * L := by
        have he : gpStream a' ψ' y - gpStream a ψ y =
            h y - (a' - a) * y 1 := by
          unfold gpStream h
          ring
        rw [he]
        apply (abs_sub _ _).trans
        rw [abs_mul]
        have hle := mul_le_mul ha hcoord (abs_nonneg _) (by positivity)
        linarith
      have he : b' y - b y = g y := by
        rw [hb', hb]
        unfold g
        ring
      have hfn : 0 ≤ f y := by unfold f; positivity
      have hFn : 0 ≤ F y := by unfold F gpChangeSize; positivity
      rw [abs_of_nonneg hFn, abs_of_nonneg hfn, one_mul, abs_one, mul_one]
      unfold F gpChangeSize f
      rw [he]
      calc
        _ ≤ (2 * |g y| + (|h y| + 4 * η * L)) / L :=
          div_le_div_of_nonneg_right (by linarith) hL.le
        _ = (2 * |g y| + |h y|) / L + 4 * η := by
          field_simp
          <;> ring)
  have he : 2 * (1 * (48 * K * C * η) + 4 * η * 1) =
      (8 + 96 * K * C) * η := by ring
  rw [he] at hm
  exact hm

private lemma gpHex_periodic_dvd {l L : ℕ} {f : GPScalar}
    (hdvd : l ∣ L) (hp : IsHexPeriodic (l : ℝ) f) :
    IsHexPeriodic (L : ℝ) f := by
  obtain ⟨n, rfl⟩ := hdvd
  intro y i j
  have he : ((l * n : ℕ) : ℝ) • hexLatticeVec i j =
      (l : ℝ) • hexLatticeVec ((n : ℤ) * i) ((n : ℤ) * j) := by
    simp only [hexLatticeVec, Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
      smul_add, smul_smul, mul_assoc]
  rw [he]
  exact hp y _ _

private lemma gpLayer_op_diff {l L : ℕ} {r η : ℝ}
    {B D : GPMatrix} {b b' : GPScalar} (h : GPLayerData l L r η B D b b')
    (y : Euc 2) :
    matOpNorm (D y - B y) ≤ η := by
  obtain ⟨_, _, _, hr, hr', _, hη, _, _, _, he, _⟩ := h
  let M := hexBump r ((L : ℝ)⁻¹ • y)
  have hM : matOpNorm M ≤ 1 :=
    (hexBump_props hr (by linarith)).2.2.2.2.1 _
  rw [he, add_sub_cancel_left]
  change matOpNorm (η • M) ≤ η
  unfold matOpNorm
  rw [map_smul]
  change ‖η • (Matrix.toEuclideanLin M).toContinuousLinearMap‖ ≤ η
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη]
  exact mul_le_of_le_one_right hη.le hM

set_option maxHeartbeats 1000000 in
private lemma gpOuter_cells (hPDE : ClassicalEllipticPDE) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {l L : ℕ} {r η : ℝ} {B D : GPMatrix} {b b' : GPScalar},
      GPLayerData l L r η B D b b' →
      let T := (L : ℝ) / 8
      ∃ p p' : GPScalar,
        ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ p' ∧
        (∀ y, perpGrad p y = fluxVec B b y) ∧
        (∀ y, perpGrad p' y = fluxVec D b' y) ∧
        (∀ x : ℝ, T ≤ x → x ≤ (L : ℝ) →
          gpMeanSq x (gpBaseSize T b) ≤ C ^ 2) ∧
        gpMeanSq (L : ℝ) (gpChangeSize (L : ℝ) b b' p p') ≤ (C * η) ^ 2 := by
  obtain ⟨C, hC, hcorr⟩ := corrector_and_stream_bounds hPDE
  obtain ⟨K, hK, havg⟩ := gpPeriodic_avg_exists
  refine ⟨8 + 96 * K * C, by positivity, ?_⟩
  intro l L r η B D b b' hdata
  have hdiff := gpLayer_op_diff hdata
  obtain ⟨hl, hL, hdvd, hr, hr', hsep, hη, hη', hB, hD, _, hb, hb'⟩ := hdata
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  obtain ⟨χ, ψ, χ', ψ', χθ, ψθ, a, a', ha, ha',
    hχ, hχp, hχm, hψ, hψp, _, hf,
    hχ', hχp', hχm', hψ', hψp', _, hf',
    _, _, _, hbase, _, _, _, hinc⟩ :=
    hcorr l L hl hL hdvd B D η hη (by linarith)
      hB.1 hB.2.2.1 hB.2.2.2.1 hB.2.1 hB.2.2.2.2.1
      hD.1 hD.2.2.1 hD.2.2.2.1 hD.2.1 hD.2.2.2.2.1 hdiff 0
  have haDiff : |a' - a| ≤ 2 * η :=
    hom_isotropic_scale_diff hPDE hl hL hdvd
      hB.1 hB.2.2.1 hB.2.1 hB.2.2.2.2.1
      hD.1 hD.2.2.1 hD.2.1 hD.2.2.2.2.1 ha ha' hdiff
  obtain ⟨he, hflux⟩ := gpCell_stream hl' hB hb hχ hχp hχm hψ hf
  obtain ⟨he', hflux'⟩ := gpCell_stream hL' hD hb' hχ' hχp' hχm' hψ' hf'
  refine ⟨gpStream a ψ, gpStream a' ψ', gpStream_smooth hψ a,
    gpStream_smooth hψ' a', hflux, hflux', ?_, ?_⟩
  · intro x hx _
    have hlT : 4 * (l : ℝ) ≤ (L : ℝ) / 8 := by
      nlinarith [mul_lt_mul_of_pos_right hr' hL']
    change gpHexRms (l : ℝ) (fun z => ‖gradVec χ z‖) +
        gpHexRms (l : ℝ) (fun z => ‖gradVec ψ z‖) +
        (l : ℝ)⁻¹ * (gpHexRms (l : ℝ) χ + gpHexRms (l : ℝ) ψ) ≤ C at hbase
    have hg₁ := gpHexRms_nonneg (l : ℝ) (fun z => ‖gradVec χ z‖)
    have hg₂ := gpHexRms_nonneg (l : ℝ) (fun z => ‖gradVec ψ z‖)
    have hv₁ := gpHexRms_nonneg (l : ℝ) χ
    have hv₂ := gpHexRms_nonneg (l : ℝ) ψ
    have hv := mul_nonneg (inv_pos.mpr hl').le (add_nonneg hv₁ hv₂)
    have hg : gpHexRms (l : ℝ) (fun z => ‖gradVec χ z‖) ≤ C := by
      linarith only [hbase, hg₂, hv]
    have hval : gpHexRms (l : ℝ) χ ≤ C * (l : ℝ) := by
      have h : (l : ℝ)⁻¹ * (gpHexRms (l : ℝ) χ + gpHexRms (l : ℝ) ψ) ≤ C := by
        linarith only [hbase, hg₁, hg₂]
      rw [inv_mul_eq_div, div_le_iff₀ hl'] at h
      linarith only [h, hv₂]
    have h := gpBase_estimate hK hC havg hl' hlT hx hχ hχp he hg hval
    exact gpMeanSq_mono_bound h (by positivity)
      (by linarith only [mul_pos hK hC])
  · let u : GPScalar := fun z => χ' z - χ z
    let v : GPScalar := fun z => ψ' z - ψ z
    have hup : IsHexPeriodic (L : ℝ) u := by
      intro z m n
      unfold u
      rw [hχp', gpHex_periodic_dvd hdvd hχp z m n]
    have hvp : IsHexPeriodic (L : ℝ) v := by
      intro z m n
      unfold v
      rw [hψp', gpHex_periodic_dvd hdvd hψp z m n]
    change gpHexRms (L : ℝ) (fun z => ‖gradVec u z‖) +
        (L : ℝ)⁻¹ * gpHexRms (L : ℝ) u +
        gpHexRms (L : ℝ) (fun z => ‖gradVec v z‖) +
        (L : ℝ)⁻¹ * gpHexRms (L : ℝ) v ≤ C * η at hinc
    have hg₁ := gpHexRms_nonneg (L : ℝ) (fun z => ‖gradVec u z‖)
    have hg₂ := gpHexRms_nonneg (L : ℝ) (fun z => ‖gradVec v z‖)
    have hv₁ := mul_nonneg (inv_pos.mpr hL').le (gpHexRms_nonneg (L : ℝ) u)
    have hv₂ := mul_nonneg (inv_pos.mpr hL').le (gpHexRms_nonneg (L : ℝ) v)
    have hu : gpHexRms (L : ℝ) u ≤ C * η * (L : ℝ) := by
      rw [← div_le_iff₀ hL', ← inv_mul_eq_div]
      linarith only [hinc, hg₁, hg₂, hv₂]
    have hv : gpHexRms (L : ℝ) v ≤ C * η * (L : ℝ) := by
      rw [← div_le_iff₀ hL', ← inv_mul_eq_div]
      linarith only [hinc, hg₁, hg₂, hv₁]
    exact gpChange_estimate hK hC havg hL' hη hχ hχ' hψ hψ'
      hup hvp he he' haDiff hu hv

private lemma gpOuter_estimate (hPDE : ClassicalEllipticPDE) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {l L : ℕ} {r η : ℝ} {B D : GPMatrix} {b b' : GPScalar},
      GPLayerData l L r η B D b b' →
      ∀ (R : ℝ) (last : Prop) [Decidable last],
        (last → R = 2 * ((L : ℝ) / 8)) →
        (¬last → 2 * (L : ℝ) ≤ R) →
        let T := (L : ℝ) / 8
        let q := if last then T else (L : ℝ)
        let w : GPScalar := if last then (fun y => y 0) else b'
        GPResidual T R (C * (η + if last then 1 else 0))
          (fun φ => gpWork R D (gpSplice q b w) φ - gpWork R D b φ +
            gpTail R T B D b φ) := by
  obtain ⟨C, hC, hcells⟩ := gpOuter_cells hPDE
  obtain ⟨K, hK, hcut⟩ := gpCut_grad_bound
  refine ⟨(20 + 4 * K) * C, by positivity, ?_⟩
  intro l L r η B D b b' hdata R last inst hlast hmore
  obtain ⟨p, p', hp, hp', hflux, hflux', hbase, hchange⟩ := hcells hdata
  have hdata' := hdata
  obtain ⟨_, hL, _, _, _, _, hη, hη', hB, hD, _, hb, hb'⟩ := hdata'
  let T := (L : ℝ) / 8
  let g := gpBaseSize T b
  let h := gpChangeSize (L : ℝ) b b' p p'
  let J : GPVector := fun y => fluxVec D b y - fluxVec B b y
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hT : 0 < T := by unfold T; positivity
  have hLT : 8 * T = (L : ℝ) := by unfold T; ring
  have hTL : T ≤ (L : ℝ) := by linarith
  have hcoord : ContDiff ℝ ∞ (fun y : Euc 2 => y 0) :=
    (EuclideanSpace.proj 0 : Euc 2 →L[ℝ] ℝ).contDiff
  have hg : Continuous g :=
    (continuous_const.add (gpContinuous_grad hb.1).norm).add
      ((hcoord.continuous.sub hb.1.continuous).abs.div_const _)
  have hh : Continuous h :=
    ((continuous_const.mul (hb'.1.continuous.sub hb.1.continuous).abs).add
      (hp'.continuous.sub hp.continuous).abs).div_const _
  have hJ : Continuous J :=
    (gpContinuous_flux hD.1 hb.1).sub (gpContinuous_flux hB.1 hb.1)
  have hgb : ∀ y, ‖gradVec b y‖ ≤ g y := by
    intro y
    unfold g gpBaseSize
    linarith [div_nonneg (abs_nonneg (y 0 - b y)) hT.le]
  have hg1 : ∀ y, 1 + ‖gradVec b y‖ ≤ g y := by
    intro y
    unfold g gpBaseSize
    linarith [div_nonneg (abs_nonneg (y 0 - b y)) hT.le]
  have hJb : ∀ y, ‖J y‖ ≤ η * g y := by
    intro y
    exact (gpLayer_flux_diff hdata y).trans
      (mul_le_mul_of_nonneg_left (hgb y) hη.le)
  have hmJ : ∀ x : ℝ, T ≤ x → x ≤ 4 * T → gpMass x J ≤ 2 * C * η := by
    intro x hx hx'
    have hgx : gpMeanSq x g ≤ C ^ 2 := hbase x hx (by linarith)
    have hm := gpMass_control hJ hg hg hη.le (show (0 : ℝ) ≤ 0 from le_rfl)
      hC.le hC.le hgx hgx (by
        intro y _
        simpa using hJb y)
    linarith
  have heJ : ∀ y, gpError D b p y = J y := by
    intro y
    unfold gpError J
    rw [hflux]
  dsimp only
  by_cases hlast' : last
  · rw [if_pos hlast', if_pos hlast', if_pos hlast']
    have hR : R = 2 * T := hlast hlast'
    let w : GPScalar := fun y => y 0
    let F := gpError D (gpSplice T b w) (gpSplice T p p)
    have hF : Continuous F :=
      gpError_cont hD.1 (gpSplice_props hT hb.1 hcoord).1
        (gpSplice_props hT hp hp).1
    have hgw : ∀ y, gradVec w y = EuclideanSpace.single 0 1 := by
      intro y
      let f : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
      have hd : HasFDerivAt w f y := f.hasFDerivAt
      ext i
      unfold gradVec
      rw [hd.fderiv]
      change (EuclideanSpace.single i (1 : ℝ)) (0 : Fin 2) =
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) i
      simp [eq_comm]
    have hwerr : ∀ y, ‖gpError D w p y‖ ≤ 2 * g y := by
      intro y
      unfold gpError
      rw [hflux]
      apply (norm_sub_le _ _).trans
      have h₁ : ‖fluxVec D w y‖ ≤ 2 := by
        unfold fluxVec
        rw [hgw]
        simpa using gpMedium_action hD y (EuclideanSpace.single 0 1)
      have h₂ : ‖fluxVec B b y‖ ≤ 2 * ‖gradVec b y‖ :=
        gpMedium_action hB y _
      linarith [hg1 y]
    have hbound : ∀ y ∈ closedAnnulus T (2 * T),
        ‖F y‖ ≤ (4 + 2 * K) * g y + 0 * g y := by
      intro y hy
      have hh₀ := gpOuter_pointwise hD hb.1 hcoord hp hp y (hcut T hT y hy)
      rw [heJ, sub_self, abs_zero, add_zero] at hh₀
      have hgn : 0 ≤ g y := (norm_nonneg _).trans (hgb y)
      have h₁ : η * g y ≤ g y :=
        mul_le_of_le_one_left hgn (by linarith)
      have h₂ : |y 0 - b y| / T ≤ g y := by
        unfold g gpBaseSize
        linarith [norm_nonneg (gradVec b y)]
      have h₃ : 2 * |y 0 - b y| * (K / T) ≤ 2 * K * g y := by
        rw [show 2 * |y 0 - b y| * (K / T) =
          2 * K * (|y 0 - b y| / T) by ring]
        exact mul_le_mul_of_nonneg_left h₂ (by positivity)
      change ‖gpError D (gpSplice T b w) (gpSplice T p p) y‖ ≤ _
      change ‖gpError D (gpSplice T b w) (gpSplice T p p) y‖ ≤
        2 * ‖J y‖ + ‖gpError D w p y‖ + 2 * |y 0 - b y| * (K / T) at hh₀
      linarith [hJb y, hwerr y]
    have hgT : gpMeanSq T g ≤ C ^ 2 := hbase T le_rfl hTL
    have hm := gpMass_control hF hg hg (show 0 ≤ 4 + 2 * K by positivity)
      (show (0 : ℝ) ≤ 0 from le_rfl) hC.le hC.le hgT hgT hbound
    have hr := gpResidual_shell hT.le (show 2 * T ≤ R by linarith) hF hm
    refine gpResidual_congr hr ?_ ?_
    · intro φ hφ
      have hi := gpOuter_identity (q := T) (p' := p) hT le_rfl
        (show T ≤ R by linarith) hB.1 hD.1 hb.1 hcoord hp hp hflux hφ
      have he := gpOuter_inner_pair (D := D) (p' := p) hT hb.1 hcoord hp hp hflux φ
      change gpWork R D (gpSplice T b w) φ - gpWork R D b φ +
        gpTail R T B D b φ = gpPair (2 * T) F φ - gpPair T F φ
      rw [hi]
      change gpPair R F φ - gpPair T J φ = gpPair (2 * T) F φ - gpPair T F φ
      have he' : gpPair T F φ = gpPair T J φ := he
      rw [he', hR]
    · have h₁ : 0 ≤ (20 + 4 * K) * C * η := by positivity
      linarith
  · rw [if_neg hlast', if_neg hlast', if_neg hlast']
    have hR := hmore hlast'
    let F := gpError D (gpSplice (L : ℝ) b b') (gpSplice (L : ℝ) p p')
    have hF : Continuous F :=
      gpError_cont hD.1 (gpSplice_props hL' hb.1 hb'.1).1
        (gpSplice_props hL' hp hp').1
    have hbound : ∀ y ∈ closedAnnulus (L : ℝ) (2 * (L : ℝ)),
        ‖F y‖ ≤ (2 * η) * g y + K * h y := by
      intro y hy
      have he := gpOuter_pointwise hD hb.1 hb'.1 hp hp' y
        (hcut (L : ℝ) hL' y hy)
      have hz : gpError D b' p' y = 0 := by
        unfold gpError
        rw [hflux', sub_self]
      rw [heJ, hz, norm_zero, add_zero] at he
      have he' : (2 * |b' y - b y| + |p' y - p y|) * (K / (L : ℝ)) =
          K * h y := by
        unfold h gpChangeSize
        ring
      rw [he'] at he
      change ‖gpError D (gpSplice (L : ℝ) b b') (gpSplice (L : ℝ) p p') y‖ ≤ _
      linarith [hJb y]
    have hgL : gpMeanSq (L : ℝ) g ≤ C ^ 2 := hbase _ hTL le_rfl
    have hhL : gpMeanSq (L : ℝ) h ≤ (C * η) ^ 2 := hchange
    have hm := gpMass_control hF hg hh (show 0 ≤ 2 * η by positivity)
      hK.le hC.le (show 0 ≤ C * η by positivity) hgL hhL hbound
    have hswitch := gpResidual_shell hL'.le hR hF hm
    have hthree := gpResidual_three_shells hT (show 8 * T ≤ R by linarith) hJ hmJ
    rw [hLT] at hthree
    refine gpResidual_combine hthree hswitch hTL
      (show (0 : ℝ) ≤ 1 by norm_num) ?_ ?_
    · intro φ hφ
      have hi := gpOuter_identity (q := (L : ℝ)) (p' := p') hT hTL
        (show T ≤ R by linarith) hB.1 hD.1 hb.1 hb'.1 hp hp' hflux hφ
      have he : gpPair (L : ℝ) F φ = gpPair (L : ℝ) J φ :=
        gpOuter_inner_pair hL' hb.1 hb'.1 hp hp' hflux φ
      have hout : gpPair R F φ = gpPair (2 * (L : ℝ)) F φ :=
        gpPair_stable hF hφ.1 hR (gpOuter_vanish hL' hflux')
      change gpWork R D (gpSplice (L : ℝ) b b') φ - gpWork R D b φ +
          gpTail R T B D b φ =
        gpPair (L : ℝ) J φ - gpPair T J φ +
          1 * (gpPair (2 * (L : ℝ)) F φ - gpPair (L : ℝ) F φ)
      rw [hi]
      change gpPair R F φ - gpPair T J φ = _
      rw [hout, he]
      ring
    · have h₁ : 0 ≤ C * η := by positivity
      have h₂ : 0 ≤ K * C * η := by positivity
      linarith

private lemma gpOuter_layer (hPDE : ClassicalEllipticPDE) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {l L : ℕ} {r η : ℝ} {B D : GPMatrix} {b b' : GPScalar},
      GPLayerData l L r η B D b b' →
      ∀ (R : ℝ) (last : Prop) [Decidable last],
        (last → R = 2 * ((L : ℝ) / 8)) →
        (¬last → 2 * (L : ℝ) ≤ R) →
        let T := (L : ℝ) / 8
        ∃ v : GPScalar, ContDiff ℝ ∞ v ∧
          (∀ y : Euc 2, ‖y‖ ≤ T → v y = b y) ∧
          (¬last → ∀ y : Euc 2, 2 * (L : ℝ) ≤ ‖y‖ → v y = b' y) ∧
          (last → ∀ y ∈ Metric.sphere (0 : Euc 2) R, v y = y 0) ∧
          GPResidual T R (C * (η + if last then 1 else 0))
            (fun φ => gpWork R D v φ - gpWork R D b φ + gpTail R T B D b φ) := by
  obtain ⟨C, hC, hest⟩ := gpOuter_estimate hPDE
  refine ⟨C, hC, ?_⟩
  intro l L r η B D b b' hdata R last inst hlast hmore
  have hres := hest hdata R last hlast hmore
  obtain ⟨_, hL, _, _, _, _, _, _, _, _, _, hb, hb'⟩ := hdata
  let T := (L : ℝ) / 8
  let q := if last then T else (L : ℝ)
  let w : GPScalar := if last then (fun y => y 0) else b'
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hT : 0 < T := by unfold T; positivity
  have hq : T ≤ q := by
    unfold q
    split
    · exact le_rfl
    · unfold T
      linarith
  have hw : ContDiff ℝ ∞ w := by
    unfold w
    split
    · exact (EuclideanSpace.proj 0 : Euc 2 →L[ℝ] ℝ).contDiff
    · exact hb'.1
  obtain ⟨hv, hvi, hvo⟩ := gpSplice_props (hT.trans_le hq) hb.1 hw
  refine ⟨gpSplice q b w, hv, ?_, ?_, ?_, hres⟩
  · intro y hy
    exact hvi y (hy.trans hq)
  · intro hn y hy
    have hy' : 2 * q ≤ ‖y‖ := by simpa [q, hn] using hy
    rw [hvo y hy']
    simp [w, hn]
  · intro h y hy
    have hyn : ‖y‖ = R := by simpa [Metric.mem_sphere] using hy
    have hy' : 2 * q ≤ ‖y‖ := by
      rw [hyn, hlast h]
      simp [q, T, h]
    rw [hvo y hy']
    simp [w, h]

private def GPModeNorm (l C : ℝ) (f : GPScalar) : Prop :=
  ContDiff ℝ ∞ f ∧ IsHexPeriodic l f ∧
    gpHexRms l (fun z => ‖gradVec f z‖) ≤ C ∧ gpHexRms l f ≤ C * l

private def GPModeBase (l a C : ℝ) (B : GPMatrix) (i : Fin 2)
    (χ ψ : GPScalar) : Prop :=
  GPModeNorm l C χ ∧ GPModeNorm l C ψ ∧
    (∫ z in hexCell l, χ z) = 0 ∧
    ∀ z, Matrix.toEuclideanLin (B z)
      (EuclideanSpace.single i 1 + gradVec χ z) -
        a • EuclideanSpace.single i 1 = perpGrad ψ z

private def GPModePert (l c η C : ℝ) (B : GPMatrix) (χ : GPScalar)
    (M : Mat 2) (u p : GPScalar) : Prop :=
  GPModeNorm l (C * η) u ∧ GPModeNorm l (C * η) p ∧
  ∀ z, ‖Matrix.toEuclideanLin (B z) (gradVec u z) +
      η • Matrix.toEuclideanLin M (EuclideanSpace.single 0 1 + gradVec χ z) -
      perpGrad p z - (c * η) • Matrix.toEuclideanLin M
        (EuclideanSpace.single 0 1)‖ ≤
      64 * η ^ 2 + η * ‖gradVec u z‖

private lemma gpMode_norm_pair {l C : ℝ} {f g : GPScalar}
    (hl : 0 < l) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfp : IsHexPeriodic l f) (hgp : IsHexPeriodic l g)
    (h : gpHexRms l (fun z => ‖gradVec f z‖) +
      gpHexRms l (fun z => ‖gradVec g z‖) +
      l⁻¹ * (gpHexRms l f + gpHexRms l g) ≤ C) :
    GPModeNorm l C f ∧ GPModeNorm l C g := by
  have h₁ := gpHexRms_nonneg l (fun z => ‖gradVec f z‖)
  have h₂ := gpHexRms_nonneg l (fun z => ‖gradVec g z‖)
  have h₃ := gpHexRms_nonneg l f
  have h₄ := gpHexRms_nonneg l g
  have h₅ := mul_nonneg (inv_pos.mpr hl).le (add_nonneg h₃ h₄)
  have hv : gpHexRms l f + gpHexRms l g ≤ C * l := by
    rw [← div_le_iff₀ hl, ← inv_mul_eq_div]
    linarith
  exact ⟨⟨hf, hfp, by linarith, by linarith⟩,
    ⟨hg, hgp, by linarith, by linarith⟩⟩

private lemma gpPerp_sub {u v : GPScalar}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (y : Euc 2) :
    perpGrad (fun z => u z - v z) y = perpGrad u y - perpGrad v y := by
  have hd : HasFDerivAt (fun z => u z - v z)
      (fderiv ℝ u y - fderiv ℝ v y) y :=
    (hu.differentiable (by simp) y).hasFDerivAt.sub
      (hv.differentiable (by simp) y).hasFDerivAt
  unfold perpGrad
  rw [hd.fderiv]
  ext i
  fin_cases i
  · change -(fderiv ℝ u y (EuclideanSpace.single 1 1) -
        fderiv ℝ v y (EuclideanSpace.single 1 1)) =
      -(fderiv ℝ u y (EuclideanSpace.single 1 1)) -
        -(fderiv ℝ v y (EuclideanSpace.single 1 1))
    ring
  · rfl

private lemma gpRadial_props (θ : ℝ) :
    (radialMat θ).IsSymm ∧ Matrix.trace (radialMat θ) = 0 ∧
      matOpNorm (radialMat θ) ≤ 1 := by
  have h := radialMatVec_props
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 * Real.cos θ, 1 * Real.sin θ])
  rw [radialMatVec_polar 1 θ zero_lt_one] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

set_option maxHeartbeats 1200000 in
private lemma gpMode_fields (hPDE : ClassicalEllipticPDE) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {l L : ℕ} {r η : ℝ} {B D : GPMatrix} {b b' : GPScalar},
      GPLayerData l L r η B D b b' →
      ∀ (a c : ℝ),
        homMatrix hPDE (l : ℝ) B = a • (1 : Mat 2) →
        (∀ M : Mat 2, M.IsSymm → Matrix.trace M = 0 → matOpNorm M ≤ 1 →
          ∀ t : ℝ, |t| ≤ 1 / 8 →
          matOpNorm (homMatrix hPDE (l : ℝ) (fun z => B z + t • M) -
            (a • 1 + (c * t) • M)) ≤ 64 * t ^ 2) →
      ∃ χ ψ χ₁ ψ₁ : GPScalar,
        GPModeBase (l : ℝ) a C B 0 χ ψ ∧
        GPModeBase (l : ℝ) a C B 1 χ₁ ψ₁ ∧
        b = (fun y => y 0 + χ y) ∧
        (∀ y, perpGrad (gpStream a ψ) y = fluxVec B b y) ∧
        ∀ θ : ℝ, ∃ u p : GPScalar,
          GPModePert (l : ℝ) c η C B χ (radialMat θ) u p := by
  obtain ⟨C, hC, hcorr⟩ := corrector_and_stream_bounds hPDE
  refine ⟨C, hC, ?_⟩
  intro l L r η B D b b' hdata a c hhom htaylor
  have hdiff := gpLayer_op_diff hdata
  obtain ⟨hl, hL, hdvd, _, _, _, hη, hη', hB, hD, _, hb, _⟩ := hdata
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hη₈ : η ≤ 1 / 8 := by linarith
  have hc := hcorr l L hl hL hdvd B D η hη hη₈
    hB.1 hB.2.2.1 hB.2.2.2.1 hB.2.1 hB.2.2.2.2.1
    hD.1 hD.2.2.1 hD.2.2.2.1 hD.2.1 hD.2.2.2.2.1 hdiff
  have hbase₁ : ∃ χ₁ ψ₁ : GPScalar, GPModeBase (l : ℝ) a C B 1 χ₁ ψ₁ := by
    obtain ⟨χ₁, ψ₁, _, _, _, _, a₁, _, ha₁, _,
      hχ₁, hpχ₁, hmχ₁, hψ₁, hpψ₁, _, hf₁,
      _, _, _, _, _, _, _, _, _, _, hn₁, _⟩ := hc 1
    have he : a₁ = a := by
      have h := congrArg (fun M : Mat 2 => M 0 0) (ha₁.symm.trans hhom)
      simpa using h
    subst a₁
    obtain ⟨h₁, h₂⟩ :=
      gpMode_norm_pair hl' hχ₁ hψ₁ hpχ₁ hpψ₁ hn₁
    exact ⟨χ₁, ψ₁, h₁, h₂, hmχ₁, hf₁⟩
  obtain ⟨χ₁, ψ₁, hbase₁'⟩ := hbase₁
  obtain ⟨χ, ψ, χ', ψ', χθ, ψθ, a₀, a', ha₀, _,
    hχ, hpχ, hmχ, hψ, hpψ, _, hf,
    _, _, _, _, _, _, _, hsχ, hsψ, hθ, hn, _, _, hinc, _⟩ := hc 0
  have he : a₀ = a := by
    have h := congrArg (fun M : Mat 2 => M 0 0) (ha₀.symm.trans hhom)
    simpa using h
  subst a₀
  obtain ⟨h₁, h₂⟩ := gpMode_norm_pair hl' hχ hψ hpχ hpψ hn
  obtain ⟨hbχ, hstream⟩ := gpCell_stream hl' hB hb hχ hpχ hmχ hψ hf
  refine ⟨χ, ψ, χ₁, ψ₁, ⟨h₁, h₂, hmχ, hf⟩, hbase₁', hbχ, hstream, ?_⟩
  intro θ
  let u : GPScalar := fun z => χθ θ z - χ z
  let p : GPScalar := fun z => ψθ θ z - ψ z
  have hχθ : ContDiff ℝ ∞ (χθ θ) :=
    hsχ.comp (contDiff_const.prodMk contDiff_id)
  have hψθ : ContDiff ℝ ∞ (ψθ θ) :=
    hsψ.comp (contDiff_const.prodMk contDiff_id)
  have hu : ContDiff ℝ ∞ u := hχθ.sub hχ
  have hp : ContDiff ℝ ∞ p := hψθ.sub hψ
  obtain ⟨hperχ, hperψ, _, _, hflux⟩ := hθ θ
  have hup : IsHexPeriodic (l : ℝ) u := by
    intro z m n
    unfold u
    rw [hperχ, hpχ]
  have hpp : IsHexPeriodic (l : ℝ) p := by
    intro z m n
    unfold p
    rw [hperψ, hpψ]
  obtain ⟨hnu, hnp⟩ := gpMode_norm_pair hl' hu hp hup hpp (hinc θ)
  refine ⟨u, p, hnu, hnp, ?_⟩
  intro z
  obtain ⟨hMs, hMt, hMn⟩ := gpRadial_props θ
  have hH := htaylor (radialMat θ) hMs hMt hMn η
    (by rw [abs_of_pos hη]; exact hη₈)
  have hsum : EuclideanSpace.single 0 1 + gradVec χ z + gradVec u z =
      EuclideanSpace.single 0 1 + gradVec (χθ θ) z := by
    unfold u
    rw [gpGrad_sub hχθ hχ]
    abel
  have hf' := hflux z
  rw [← hsum] at hf'
  have h := gpMode_frozen_difference hη hMn hH (hf z) hf'
  have he₀ : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  rw [he₀, mul_one] at h
  unfold p
  rw [gpPerp_sub hψθ hψ]
  exact h

private lemma gpMode_frozen_combine
    {B M₀ M₁ : Mat 2} {X Y η c : ℝ}
    {w t₀ t₁ p₀ p₁ : Euc 2}
    (hX : |X| ≤ 1) (hY : |Y| ≤ 1)
    (h₀ : ‖Matrix.toEuclideanLin B t₀ +
      η • Matrix.toEuclideanLin M₀ w - p₀ -
      (c * η) • Matrix.toEuclideanLin M₀ (EuclideanSpace.single 0 1)‖ ≤
      64 * η ^ 2 + η * ‖t₀‖)
    (h₁ : ‖Matrix.toEuclideanLin B t₁ +
      η • Matrix.toEuclideanLin M₁ w - p₁ -
      (c * η) • Matrix.toEuclideanLin M₁ (EuclideanSpace.single 0 1)‖ ≤
      64 * η ^ 2 + η * ‖t₁‖) :
    let M := X • M₀ + Y • M₁
    let t := X • t₀ + Y • t₁
    let p := X • p₀ + Y • p₁ +
      (c * η) • Matrix.toEuclideanLin M (EuclideanSpace.single 0 1)
    ‖Matrix.toEuclideanLin B t + η • Matrix.toEuclideanLin M w - p‖ ≤
      128 * η ^ 2 + η * (‖t₀‖ + ‖t₁‖) := by
  let e : Euc 2 := EuclideanSpace.single 0 1
  let F : Mat 2 → Euc 2 → Euc 2 → Euc 2 := fun M t p =>
    Matrix.toEuclideanLin B t + η • Matrix.toEuclideanLin M w - p -
      (c * η) • Matrix.toEuclideanLin M e
  have hx : ‖X • F M₀ t₀ p₀‖ ≤ 64 * η ^ 2 + η * ‖t₀‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hX).trans h₀
  have hy : ‖Y • F M₁ t₁ p₁‖ ≤ 64 * η ^ 2 + η * ‖t₁‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hY).trans h₁
  have he :
      Matrix.toEuclideanLin B (X • t₀ + Y • t₁) +
        η • Matrix.toEuclideanLin (X • M₀ + Y • M₁) w -
        (X • p₀ + Y • p₁ +
          (c * η) • Matrix.toEuclideanLin (X • M₀ + Y • M₁) e) =
      X • F M₀ t₀ p₀ + Y • F M₁ t₁ p₁ := by
    unfold F
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_add, smul_sub, smul_smul]
    rw [mul_comm η X, mul_comm η Y, mul_comm (c * η) X, mul_comm (c * η) Y]
    abel
  dsimp only
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hx hy).trans (by linarith))

private lemma gpMode_splice_mass {L : ℕ} {D : GPMatrix}
    {q K M : ℝ} {b w p p' : GPScalar}
    (hD : GPMedium L D) (hq : 0 < q) (hK : 0 < K) (hM : 0 ≤ M)
    (hb : ContDiff ℝ ∞ b) (hw : ContDiff ℝ ∞ w)
    (hp : ContDiff ℝ ∞ p) (hp' : ContDiff ℝ ∞ p')
    (hcut : ∀ y ∈ closedAnnulus q (2 * q), ‖gradVec (gpCut q) y‖ ≤ K / q)
    (h₁ : gpMass q (gpError D b p) ≤ M)
    (h₂ : gpMass q (gpError D w p') ≤ M)
    (h₃ : gpMeanSq q (gpChangeSize q b w p p') ≤ M ^ 2) :
    gpMass q (gpError D (gpSplice q b w) (gpSplice q p p')) ≤
      (12 + 2 * K) * M := by
  let F := gpError D b p
  let G := gpError D w p'
  let g : GPScalar := fun y => 2 * ‖F y‖ + ‖G y‖
  let h := gpChangeSize q b w p p'
  have hF : Continuous F := gpError_cont hD.1 hb hp
  have hG : Continuous G := gpError_cont hD.1 hw hp'
  have hg : Continuous g := (continuous_const.mul hF.norm).add hG.norm
  have hh : Continuous h :=
    ((continuous_const.mul (hw.continuous.sub hb.continuous).abs).add
      (hp'.continuous.sub hp.continuous).abs).div_const _
  have hf₁ : gpMeanSq q (fun y => ‖F y‖) ≤ M ^ 2 :=
    (Real.sqrt_le_iff.mp h₁).2
  have hf₂ : gpMeanSq q (fun y => ‖G y‖) ≤ M ^ 2 :=
    (Real.sqrt_le_iff.mp h₂).2
  have hg' : gpMeanSq q g ≤ (6 * M) ^ 2 := by
    have he := gpMeanSq_mix hg hF.norm hG.norm
      (show (0 : ℝ) ≤ 2 by norm_num) zero_le_one hM hM hf₁ hf₂ (by
        intro y _
        unfold g
        rw [abs_of_nonneg (by positivity : 0 ≤ 2 * ‖F y‖ + ‖G y‖),
          abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _), one_mul])
    rw [show 2 * (2 * M + 1 * M) = 6 * M by ring] at he
    exact he
  have hc := gpError_cont hD.1 (gpSplice_props hq hb hw).1
    (gpSplice_props hq hp hp').1
  have hm := gpMass_control hc hg hh zero_le_one hK.le
    (show 0 ≤ 6 * M by positivity) hM hg' h₃ (by
      intro y hy
      have hbound := gpOuter_pointwise hD hb hw hp hp' y (hcut y hy)
      have he : (2 * |w y - b y| + |p' y - p y|) * (K / q) = K * h y := by
        unfold h gpChangeSize
        ring
      rw [he] at hbound
      rw [one_mul]
      exact hbound)
  exact hm.trans (by linarith)

private lemma gpMode_base_mass {K C : ℝ} {l L : ℕ} {r η a : ℝ}
    {B D : GPMatrix} {b b' χ ψ : GPScalar}
    (hK : 0 < K) (hC : 0 < C) (havg : GPPeriodicAvg K)
    (hdata : GPLayerData l L r η B D b b')
    (hbase : GPModeBase (l : ℝ) a C B 0 χ ψ)
    (he : b = fun y => y 0 + χ y)
    (hf : ∀ y, perpGrad (gpStream a ψ) y = fluxVec B b y)
    {x : ℝ} (hx : r * (L : ℝ) ≤ x) :
    gpMass x (gpError D b (gpStream a ψ)) ≤ (16 + 24 * K * C) * η := by
  have hdata' := hdata
  obtain ⟨hl, hL, _, hr, _, hsep, hη, _, _, hD, _, hb, _⟩ := hdata'
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  let s := r * (L : ℝ)
  have hs : 0 < s := mul_pos hr hL'
  let g := gpBaseSize s b
  have hg : Continuous g :=
    (continuous_const.add (gpContinuous_grad hb.1).norm).add
      (((EuclideanSpace.proj 0 : Euc 2 →L[ℝ] ℝ).continuous.sub
        hb.1.continuous).abs.div_const _)
  have hgc : gpMeanSq x g ≤ (8 + 12 * K * C) ^ 2 :=
    gpBase_estimate hK hC havg hl' (by unfold s; linarith) hx
      hbase.1.1 hbase.1.2.1 he hbase.1.2.2.1 hbase.1.2.2.2
  have hF := gpError_cont hD.1 hb.1 (gpStream_smooth hbase.2.1.1 a)
  have hm := gpMass_control hF hg hg hη.le
    (show (0 : ℝ) ≤ 0 from le_rfl)
    (show 0 ≤ 8 + 12 * K * C by positivity)
    (show 0 ≤ 8 + 12 * K * C by positivity) hgc hgc (by
      intro y _
      unfold gpError
      rw [hf, zero_mul, add_zero]
      apply (gpLayer_flux_diff hdata y).trans
      apply mul_le_mul_of_nonneg_left _ hη.le
      unfold g gpBaseSize
      linarith [div_nonneg (abs_nonneg (y 0 - b y)) hs.le])
  exact hm.trans (by linarith)

private lemma gpMode_core_eq {l L : ℕ} {r η : ℝ}
    {B D : GPMatrix} {b b' : GPScalar}
    (hdata : GPLayerData l L r η B D b b')
    (y : Euc 2) (hy : ‖y‖ < r * (L : ℝ)) :
    D y = B y := by
  obtain ⟨_, hL, _, hr, hr', _, _, _, _, _, he, _⟩ := hdata
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hn : ‖(L : ℝ)⁻¹ • y‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL'),
      inv_mul_eq_div, div_lt_iff₀ hL']
    exact hy
  rw [he, (hexBump_props hr (by linarith)).2.2.2.2.2.2 _ hn,
    smul_zero, add_zero]

private noncomputable def gpModeRadiusSq (s : ℝ) : GPScalar :=
  fun y => ‖y‖ ^ 2 + (1 - gpCut (s / 2) y) * s ^ 2

private lemma gpModeRadiusSq_props {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ ∞ (gpModeRadiusSq s) ∧
    (∀ y, 0 < gpModeRadiusSq s y) ∧
    ∀ y : Euc 2, s ≤ ‖y‖ → gpModeRadiusSq s y = ‖y‖ ^ 2 := by
  have hn : ContDiff ℝ ∞ (fun y : Euc 2 => ‖y‖ ^ 2) :=
    contDiff_norm_sq (𝕜 := ℝ)
  refine ⟨hn.add ((contDiff_const.sub (gpCut_smooth (s / 2))).mul
    contDiff_const), ?_, ?_⟩
  · intro y
    by_cases hy : y = 0
    · subst y
      have hz : zeta0 0 = 0 := zeta0_props.2.2.1 _ (by norm_num)
      simp [gpModeRadiusSq, gpCut, hz, sq_pos_of_pos hs]
    · have hcut : gpCut (s / 2) y ≤ 1 := (zeta0_props.2.1 _).2
      exact add_pos_of_pos_of_nonneg
        (sq_pos_of_pos (norm_pos_iff.mpr hy))
        (mul_nonneg (sub_nonneg.mpr hcut) (sq_nonneg _))
  · intro y hy
    have ht : 2 ≤ ‖y‖ ^ 2 / (s / 2) ^ 2 := by
      rw [le_div_iff₀ (by positivity : 0 < (s / 2) ^ 2)]
      nlinarith [sq_nonneg s]
    unfold gpModeRadiusSq gpCut
    rw [zeta0_props.2.2.2 _ ht]
    ring

private noncomputable def gpModeX (s : ℝ) : GPScalar :=
  fun y => (y 0 ^ 2 - y 1 ^ 2) / gpModeRadiusSq s y

private noncomputable def gpModeY (s : ℝ) : GPScalar :=
  fun y => (2 * y 0 * y 1) / gpModeRadiusSq s y

private noncomputable def gpModeWeight (a c η s : ℝ) : GPScalar :=
  fun y => Real.exp ((-(c / a) * η / 2) *
    Real.log (gpModeRadiusSq s y / (2 * s) ^ 2))

private noncomputable def gpModeRaw (a c η s : ℝ)
    (b χ χ₁ u₀ u₁ : GPScalar) : GPScalar :=
  fun y => gpModeWeight a c η s y *
    (b y - (c / a * η / 2) *
      ((1 + gpModeX s y) * χ y + gpModeY s y * χ₁ y) +
      (gpModeX s y * u₀ y + gpModeY s y * u₁ y))

private lemma gpMode_coordinates {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ ∞ (gpModeX s) ∧ ContDiff ℝ ∞ (gpModeY s) := by
  obtain ⟨hR, hR', _⟩ := gpModeRadiusSq_props hs
  have h₀ : ContDiff ℝ ∞ (fun y : Euc 2 => y 0) :=
    (EuclideanSpace.proj 0 : Euc 2 →L[ℝ] ℝ).contDiff
  have h₁ : ContDiff ℝ ∞ (fun y : Euc 2 => y 1) :=
    (EuclideanSpace.proj 1 : Euc 2 →L[ℝ] ℝ).contDiff
  exact ⟨((h₀.pow 2).sub (h₁.pow 2)).div hR (fun y => (hR' y).ne'),
    ((contDiff_const.mul h₀).mul h₁).div hR (fun y => (hR' y).ne')⟩

private lemma gpModeWeight_smooth (a c η : ℝ) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ ∞ (gpModeWeight a c η s) := by
  obtain ⟨hR, hR', _⟩ := gpModeRadiusSq_props hs
  have hlog : ContDiff ℝ ∞
      (fun y => Real.log (gpModeRadiusSq s y / (2 * s) ^ 2)) :=
    (hR.div_const _).log (fun y =>
      (div_pos (hR' y) (by positivity : 0 < (2 * s) ^ 2)).ne')
  exact (contDiff_const.mul hlog).exp

private lemma gpModeRaw_smooth (a c η : ℝ) {s : ℝ} (hs : 0 < s)
    {b χ χ₁ u₀ u₁ : GPScalar}
    (hb : ContDiff ℝ ∞ b) (hχ : ContDiff ℝ ∞ χ)
    (hχ₁ : ContDiff ℝ ∞ χ₁) (hu₀ : ContDiff ℝ ∞ u₀)
    (hu₁ : ContDiff ℝ ∞ u₁) :
    ContDiff ℝ ∞ (gpModeRaw a c η s b χ χ₁ u₀ u₁) := by
  obtain ⟨hX, hY⟩ := gpMode_coordinates hs
  exact (gpModeWeight_smooth a c η hs).mul
    ((hb.sub (contDiff_const.mul
      (((contDiff_const.add hX).mul hχ).add (hY.mul hχ₁)))).add
      ((hX.mul hu₀).add (hY.mul hu₁)))

private lemma gpModeWeight_eq (a c η : ℝ) {s : ℝ} (hs : 0 < s)
    (y : Euc 2) (hy : s ≤ ‖y‖) :
    gpModeWeight a c η s y = gpFactor a c η (2 * s) ‖y‖ := by
  unfold gpModeWeight gpFactor
  rw [(gpModeRadiusSq_props hs).2.2 y hy, ← div_pow, Real.log_pow]
  congr 1
  push_cast
  ring

private def GPCover (l U : ℝ) (g : GPScalar) : Prop :=
  Continuous g ∧ (∀ y, 0 ≤ g y) ∧
    ∀ x : ℝ, 4 * l ≤ x → gpMeanSq x g ≤ U ^ 2

private def GPControls (l t : ℝ) (g f : GPScalar) : Prop :=
  ∀ y, ‖gradVec f y‖ ≤ t * g y ∧ |f y| ≤ l * (t * g y)

private lemma gpCover_add {l U V : ℝ} {g h : GPScalar}
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hg : GPCover l U g) (hh : GPCover l V h) :
    GPCover l (2 * (U + V)) (fun y => g y + h y) := by
  refine ⟨hg.1.add hh.1, fun y => add_nonneg (hg.2.1 y) (hh.2.1 y), ?_⟩
  intro x hx
  have hm := gpMeanSq_mix (show Continuous (fun y => g y + h y) from hg.1.add hh.1) hg.1 hh.1
    zero_le_one zero_le_one hU hV (hg.2.2 x hx) (hh.2.2 x hx) (by
      intro y _
      simpa using abs_add_le (g y) (h y))
  simpa only [one_mul] using hm

private lemma gpControls_mono {l t : ℝ} {g h f : GPScalar}
    (hl : 0 ≤ l) (ht : 0 ≤ t) (hf : GPControls l t g f)
    (hle : ∀ y, g y ≤ h y) :
    GPControls l t h f := by
  intro y
  have h := mul_le_mul_of_nonneg_left (hle y) ht
  exact ⟨(hf y).1.trans h,
    (hf y).2.trans (mul_le_mul_of_nonneg_left h hl)⟩

private lemma gpVec_norm_le (v : Euc 2) :
    ‖v‖ ≤ |v 0| + |v 1| := by
  have he : v =
      v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  have h := norm_add_le
    (v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    (v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  rw [← he] at h
  simpa [norm_smul] using h

private lemma gpMode_cover_one {l K C t : ℝ} {f : GPScalar}
    (hl : 0 < l) (hK : 0 < K) (hC : 0 < C) (ht : 0 < t)
    (havg : GPPeriodicAvg K) (hf : GPModeNorm l (C * t) f) :
    ∃ g : GPScalar, GPCover l (10 * K * C) g ∧ GPControls l t g f := by
  let u : Fin 2 → GPScalar := fun i y => gradVec f y i
  let v : GPScalar := fun y => |u 0 y| + |u 1 y|
  let g : GPScalar := fun y => t⁻¹ * v y + (l * t)⁻¹ * |f y|
  have hu : ∀ i, Continuous (u i) :=
    fun i => (gpGrad_coord_smooth hf.1 i).continuous
  have hv : Continuous v := (hu 0).abs.add (hu 1).abs
  have hg : Continuous g :=
    (continuous_const.mul hv).add (continuous_const.mul hf.1.continuous.abs)
  have hvn : ∀ y, 0 ≤ v y := by
    intro y
    unfold v
    positivity
  have hgn : ∀ y, 0 ≤ g y := by
    intro y
    have h := hvn y
    unfold g
    positivity
  refine ⟨g, ⟨hg, hgn, ?_⟩, ?_⟩
  · intro x hx
    have hi : ∀ i, gpMeanSq x (u i) ≤ (K * (C * t)) ^ 2 := by
      intro i
      have hp : IsHexPeriodic l (u i) := by
        intro y m n
        unfold u
        rw [gpGrad_periodic hf.1 hf.2.1 y m n]
      exact gpMeanSq_mono_bound
        (havg hl hx (gpGrad_coord_smooth hf.1 i) hp)
        (mul_nonneg hK.le (gpHexRms_nonneg _ _))
        (mul_le_mul_of_nonneg_left
          ((gpHexRms_grad_coord hf.1 i).trans hf.2.2.1) hK.le)
    have hv' : gpMeanSq x v ≤ (4 * K * C * t) ^ 2 := by
      have h := gpMeanSq_mix hv (hu 0) (hu 1) zero_le_one zero_le_one
        (show 0 ≤ K * (C * t) by positivity)
        (show 0 ≤ K * (C * t) by positivity) (hi 0) (hi 1) (by
          intro y _
          rw [abs_of_nonneg (hvn y)]
          simp [v])
      rw [show 2 * (1 * (K * (C * t)) + 1 * (K * (C * t))) =
        4 * K * C * t by ring] at h
      exact h
    have hf' : gpMeanSq x f ≤ (K * (C * t * l)) ^ 2 :=
      gpMeanSq_mono_bound (havg hl hx hf.1 hf.2.1)
        (mul_nonneg hK.le (gpHexRms_nonneg _ _))
        (mul_le_mul_of_nonneg_left hf.2.2.2 hK.le)
    have h := gpMeanSq_mix hg hv hf.1.continuous
      (inv_pos.mpr ht).le (inv_pos.mpr (mul_pos hl ht)).le
      (show 0 ≤ 4 * K * C * t by positivity)
      (show 0 ≤ K * (C * t * l) by positivity) hv' hf' (by
        intro y _
        rw [abs_of_nonneg (hgn y), abs_of_nonneg (hvn y)])
    have he : 2 * (t⁻¹ * (4 * K * C * t) +
        (l * t)⁻¹ * (K * (C * t * l))) = 10 * K * C := by
      field_simp
      ring
    rw [he] at h
    exact h
  · intro y
    have he : t * g y = v y + |f y| / l := by
      unfold g
      field_simp
    rw [he]
    constructor
    · have h : ‖gradVec f y‖ ≤ v y := gpVec_norm_le _
      exact h.trans (le_add_of_nonneg_right (by positivity))
    · have h := mul_nonneg hl.le (hvn y)
      rw [mul_add, mul_div_cancel₀ _ hl.ne']
      linarith

private lemma gpMode_cover_pair {l K C t : ℝ} {f f' : GPScalar}
    (hl : 0 < l) (hK : 0 < K) (hC : 0 < C) (ht : 0 < t)
    (havg : GPPeriodicAvg K)
    (hf : GPModeNorm l (C * t) f) (hf' : GPModeNorm l (C * t) f') :
    ∃ g : GPScalar, GPCover l (40 * K * C) g ∧
      GPControls l t g f ∧ GPControls l t g f' := by
  obtain ⟨g, hg, hgf⟩ := gpMode_cover_one hl hK hC ht havg hf
  obtain ⟨h, hh, hhf⟩ := gpMode_cover_one hl hK hC ht havg hf'
  have hc := gpCover_add (by positivity) (by positivity) hg hh
  rw [show 2 * (10 * K * C + 10 * K * C) = 40 * K * C by ring] at hc
  exact ⟨_, hc,
    gpControls_mono hl.le ht.le hgf (fun y => le_add_of_nonneg_right (hh.2.1 y)),
    gpControls_mono hl.le ht.le hhf (fun y => le_add_of_nonneg_left (hg.2.1 y))⟩

private lemma gpMode_cover_four {l K C t : ℝ} {f₀ f₁ f₂ f₃ : GPScalar}
    (hl : 0 < l) (hK : 0 < K) (hC : 0 < C) (ht : 0 < t)
    (havg : GPPeriodicAvg K)
    (h₀ : GPModeNorm l (C * t) f₀) (h₁ : GPModeNorm l (C * t) f₁)
    (h₂ : GPModeNorm l (C * t) f₂) (h₃ : GPModeNorm l (C * t) f₃) :
    ∃ g : GPScalar, GPCover l (160 * K * C) g ∧
      GPControls l t g f₀ ∧ GPControls l t g f₁ ∧
      GPControls l t g f₂ ∧ GPControls l t g f₃ := by
  obtain ⟨g, hg, hgf, hgf'⟩ := gpMode_cover_pair hl hK hC ht havg h₀ h₁
  obtain ⟨h, hh, hhf, hhf'⟩ := gpMode_cover_pair hl hK hC ht havg h₂ h₃
  have hc := gpCover_add (by positivity) (by positivity) hg hh
  rw [show 2 * (40 * K * C + 40 * K * C) = 160 * K * C by ring] at hc
  have hle : ∀ y, g y ≤ g y + h y :=
    fun y => le_add_of_nonneg_right (hh.2.1 y)
  have hle' : ∀ y, h y ≤ g y + h y :=
    fun y => le_add_of_nonneg_left (hg.2.1 y)
  exact ⟨_, hc, gpControls_mono hl.le ht.le hgf hle,
    gpControls_mono hl.le ht.le hgf' hle,
    gpControls_mono hl.le ht.le hhf hle',
    gpControls_mono hl.le ht.le hhf' hle'⟩

private lemma gpMode_cover {l K C η : ℝ}
    {χ ψ χ₁ ψ₁ u₀ p₀ u₁ p₁ : GPScalar}
    (hl : 0 < l) (hK : 0 < K) (hC : 0 < C) (hη : 0 < η)
    (havg : GPPeriodicAvg K)
    (hχ : GPModeNorm l C χ) (hψ : GPModeNorm l C ψ)
    (hχ₁ : GPModeNorm l C χ₁) (hψ₁ : GPModeNorm l C ψ₁)
    (hu₀ : GPModeNorm l (C * η) u₀) (hp₀ : GPModeNorm l (C * η) p₀)
    (hu₁ : GPModeNorm l (C * η) u₁) (hp₁ : GPModeNorm l (C * η) p₁) :
    ∃ g : GPScalar, GPCover l (2 + 1280 * K * C) g ∧
      (∀ y, 1 ≤ g y) ∧
      GPControls l 1 g χ ∧ GPControls l 1 g ψ ∧
      GPControls l 1 g χ₁ ∧ GPControls l 1 g ψ₁ ∧
      GPControls l η g u₀ ∧ GPControls l η g p₀ ∧
      GPControls l η g u₁ ∧ GPControls l η g p₁ := by
  obtain ⟨g, hg, h₀, h₁, h₂, h₃⟩ :=
    gpMode_cover_four (f₀ := χ) (f₁ := ψ) (f₂ := χ₁) (f₃ := ψ₁)
      hl hK hC zero_lt_one havg
      (by simpa using hχ) (by simpa using hψ)
      (by simpa using hχ₁) (by simpa using hψ₁)
  obtain ⟨h, hh, h₄, h₅, h₆, h₇⟩ :=
    gpMode_cover_four hl hK hC hη havg hu₀ hp₀ hu₁ hp₁
  have hc := gpCover_add (by positivity) (by positivity) hg hh
  have hone : GPCover l 1 (fun _ => 1) :=
    ⟨continuous_const, fun _ => zero_le_one, fun x _ => gpMeanSq_one x⟩
  have hsum := gpCover_add zero_le_one (by positivity) hone hc
  rw [show 2 * (1 + 2 * (160 * K * C + 160 * K * C)) =
    2 + 1280 * K * C by ring] at hsum
  let G : GPScalar := fun y => 1 + (g y + h y)
  have hgG : ∀ y, g y ≤ G y := by
    intro y
    unfold G
    linarith [hh.2.1 y]
  have hhG : ∀ y, h y ≤ G y := by
    intro y
    unfold G
    linarith [hg.2.1 y]
  refine ⟨G, hsum, ?_,
    gpControls_mono hl.le zero_le_one h₀ hgG,
    gpControls_mono hl.le zero_le_one h₁ hgG,
    gpControls_mono hl.le zero_le_one h₂ hgG,
    gpControls_mono hl.le zero_le_one h₃ hgG,
    gpControls_mono hl.le hη.le h₄ hhG,
    gpControls_mono hl.le hη.le h₅ hhG,
    gpControls_mono hl.le hη.le h₆ hhG,
    gpControls_mono hl.le hη.le h₇ hhG⟩
  intro y
  exact le_add_of_nonneg_right (add_nonneg (hg.2.1 y) (hh.2.1 y))

private noncomputable def gpJet (rot : Bool) (f : GPScalar) : GPVector :=
  if rot then perpGrad f else gradVec f

private lemma gpJet_norm (rot : Bool) (f : GPScalar) (y : Euc 2) :
    ‖gpJet rot f y‖ = ‖gradVec f y‖ := by
  cases rot
  · rfl
  · exact norm_perpGrad_eq_norm_gradVec f y

private lemma gpJet_sub (rot : Bool) {u v : GPScalar}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (y : Euc 2) :
    gpJet rot (fun z => u z - v z) y = gpJet rot u y - gpJet rot v y := by
  cases rot
  · exact gpGrad_sub hu hv y
  · exact gpPerp_sub hu hv y

private lemma gpJet_add (rot : Bool) {u v : GPScalar}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (y : Euc 2) :
    gpJet rot (fun z => u z + v z) y = gpJet rot u y + gpJet rot v y := by
  have hd : HasFDerivAt (fun z => u z + v z)
      (fderiv ℝ u y + fderiv ℝ v y) y :=
    (hu.differentiable (by simp) y).hasFDerivAt.add
      (hv.differentiable (by simp) y).hasFDerivAt
  cases rot
  · change gradVec (fun z => u z + v z) y = gradVec u y + gradVec v y
    unfold gradVec
    rw [hd.fderiv]
    rfl
  · change perpGrad (fun z => u z + v z) y = perpGrad u y + perpGrad v y
    unfold perpGrad
    rw [hd.fderiv]
    ext i
    fin_cases i
    · change -(fderiv ℝ u y (EuclideanSpace.single 1 1) +
          fderiv ℝ v y (EuclideanSpace.single 1 1)) =
        -(fderiv ℝ u y (EuclideanSpace.single 1 1)) +
          -(fderiv ℝ v y (EuclideanSpace.single 1 1))
      ring
    · rfl

private lemma gpJet_mul (rot : Bool) {u v : GPScalar}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (y : Euc 2) :
    gpJet rot (fun z => u z * v z) y =
      u y • gpJet rot v y + v y • gpJet rot u y := by
  have hd : HasFDerivAt (fun z => u z * v z)
      (u y • fderiv ℝ v y + v y • fderiv ℝ u y) y :=
    (hu.differentiable (by simp) y).hasFDerivAt.mul
      (hv.differentiable (by simp) y).hasFDerivAt
  cases rot
  · change gradVec (fun z => u z * v z) y =
      u y • gradVec v y + v y • gradVec u y
    unfold gradVec
    rw [hd.fderiv]
    rfl
  · change perpGrad (fun z => u z * v z) y =
      u y • perpGrad v y + v y • perpGrad u y
    unfold perpGrad
    rw [hd.fderiv]
    ext i
    fin_cases i
    · change -(u y * fderiv ℝ v y (EuclideanSpace.single 1 1) +
          v y * fderiv ℝ u y (EuclideanSpace.single 1 1)) =
        u y * -(fderiv ℝ v y (EuclideanSpace.single 1 1)) +
          v y * -(fderiv ℝ u y (EuclideanSpace.single 1 1))
      ring
    · rfl

private lemma gpJet_scale (rot : Bool) {u : GPScalar}
    (hu : ContDiff ℝ ∞ u) (a : ℝ) (y : Euc 2) :
    gpJet rot (fun z => a * u z) y = a • gpJet rot u y := by
  have hd : HasFDerivAt (fun z => a * u z) (a • fderiv ℝ u y) y :=
    (hu.differentiable (by simp) y).hasFDerivAt.const_smul a
  cases rot
  · exact gpGrad_smul_of_eventuallyEq hu (Filter.EventuallyEq.refl _ _)
  · change perpGrad (fun z => a * u z) y = a • perpGrad u y
    unfold perpGrad
    rw [hd.fderiv]
    ext i
    fin_cases i
    · change -(a * fderiv ℝ u y (EuclideanSpace.single 1 1)) =
        a * -(fderiv ℝ u y (EuclideanSpace.single 1 1))
      ring
    · rfl

private lemma gpNorm_sq (y : Euc 2) :
    ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change (∑ i : Fin 2, y i * y i) = _
  rw [Fin.sum_univ_two]
  ring

private lemma gpCoord_abs (y : Euc 2) (i : Fin 2) : |y i| ≤ ‖y‖ := by
  have h : ‖y i‖ ≤ ‖y‖ := PiLp.norm_apply_le _ _
  simpa only [Real.norm_eq_abs] using h

private noncomputable def gpE (i : Fin 2) : Euc 2 :=
  EuclideanSpace.single i 1

private lemma gpE_norm (i : Fin 2) : ‖gpE i‖ = 1 := by
  simp [gpE]

private lemma gpCoord_grad (i : Fin 2) (y : Euc 2) :
    gpJet false (fun z => z i) y = gpE i := by
  let p : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd : HasFDerivAt (fun z : Euc 2 => z i) p y := p.hasFDerivAt
  change gradVec (fun z => z i) y = gpE i
  ext j
  unfold gradVec
  rw [hd.fderiv]
  change (EuclideanSpace.single j (1 : ℝ)) i =
    (EuclideanSpace.single i (1 : ℝ)) j
  simp [eq_comm]

private lemma gpModeRadiusSq_grad {s : ℝ} (hs : 0 < s)
    (y : Euc 2) (hy : s ≤ ‖y‖) :
    gradVec (gpModeRadiusSq s) y = (2 : ℝ) • y := by
  have ht : 2 < ‖y‖ ^ 2 / (s / 2) ^ 2 := by
    rw [lt_div_iff₀ (by positivity : 0 < (s / 2) ^ 2)]
    nlinarith [sq_pos_of_pos hs]
  have hn : Continuous (fun z : Euc 2 => ‖z‖ ^ 2 / (s / 2) ^ 2) :=
    (continuous_norm.pow 2).div_const _
  have he : gpModeRadiusSq s =ᶠ[𝓝 y]
      (fun z : Euc 2 => z 0 * z 0 + z 1 * z 1) := by
    filter_upwards [(isOpen_lt continuous_const hn).mem_nhds ht] with z hz
    unfold gpModeRadiusSq gpCut
    rw [zeta0_props.2.2.2 _ (le_of_lt hz), gpNorm_sq]
    ring
  have h₀ : ContDiff ℝ ∞ (fun z : Euc 2 => z 0) :=
    (EuclideanSpace.proj 0 : Euc 2 →L[ℝ] ℝ).contDiff
  have h₁ : ContDiff ℝ ∞ (fun z : Euc 2 => z 1) :=
    (EuclideanSpace.proj 1 : Euc 2 →L[ℝ] ℝ).contDiff
  rw [gpGrad_eq_of_eventuallyEq he]
  change gpJet false (fun z => z 0 * z 0 + z 1 * z 1) y = _
  rw [gpJet_add false (h₀.mul h₀) (h₁.mul h₁),
    gpJet_mul false h₀ h₀, gpJet_mul false h₁ h₁,
    gpCoord_grad, gpCoord_grad]
  ext i
  fin_cases i <;> simp [gpE] <;> ring

private lemma gpModeWeight_grad (a c η : ℝ) {s : ℝ} (hs : 0 < s)
    (y : Euc 2) (hy : s ≤ ‖y‖) :
    gradVec (gpModeWeight a c η s) y =
      (-(c / a * η) * gpModeWeight a c η s y / ‖y‖ ^ 2) • y := by
  let R := gpModeRadiusSq s
  let q := (2 * s) ^ 2
  let t := -(c / a) * η / 2
  have hq : 0 < q := by unfold q; positivity
  have hr : 0 < R y := (gpModeRadiusSq_props hs).2.1 y
  have hr' : R y = ‖y‖ ^ 2 := (gpModeRadiusSq_props hs).2.2 y hy
  have hR : ContDiff ℝ ∞ R := (gpModeRadiusSq_props hs).1
  have hd₀ : HasFDerivAt (fun z => R z / q)
      (q⁻¹ • fderiv ℝ R y) y := by
    convert ((hR.differentiable (by simp) y).hasFDerivAt.const_smul q⁻¹) using 1
    ext z
    simp [div_eq_inv_mul]
  have hd₁ := hd₀.log (div_pos hr hq).ne'
  have hd₂ : HasFDerivAt (fun z => t * Real.log (R z / q))
      (t • ((R y / q)⁻¹ • (q⁻¹ • fderiv ℝ R y))) y :=
    hd₁.const_smul t
  have hd : HasFDerivAt (gpModeWeight a c η s)
      (gpModeWeight a c η s y •
        (t • ((R y / q)⁻¹ • (q⁻¹ • fderiv ℝ R y)))) y := hd₂.exp
  have hg : gradVec R y = (2 : ℝ) • y := gpModeRadiusSq_grad hs y hy
  have he : gradVec (gpModeWeight a c η s) y =
      gpModeWeight a c η s y •
        (t • ((R y / q)⁻¹ • (q⁻¹ • gradVec R y))) := by
    unfold gradVec
    rw [hd.fderiv]
    rfl
  rw [he, hg, ← hr']
  simp only [smul_smul]
  congr 1
  unfold t
  field_simp
  <;> ring

private lemma gpMode_XY_bounds {s : ℝ} (hs : 0 < s)
    (y : Euc 2) (hy : s ≤ ‖y‖) :
    |gpModeX s y| ≤ 1 ∧ |gpModeY s y| ≤ 1 := by
  have hn : 0 < ‖y‖ := hs.trans_le hy
  have hR := (gpModeRadiusSq_props hs).2.2 y hy
  unfold gpModeX gpModeY
  rw [hR, abs_div, abs_div, abs_of_pos (sq_pos_of_pos hn),
    div_le_iff₀ (sq_pos_of_pos hn), div_le_iff₀ (sq_pos_of_pos hn),
    one_mul, gpNorm_sq]
  constructor
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (y 0 + y 1)]

private lemma gpMode_angular_grad_aux {s : ℝ} {f : GPScalar}
    (hs : 0 < s) (hf : ContDiff ℝ ∞ f)
    (y : Euc 2) (hy : s ≤ ‖y‖) (hfy : |f y| ≤ 1)
    (hnum : ‖gpJet false (fun z => gpModeRadiusSq s z * f z) y‖ ≤
      4 * ‖y‖) :
    ‖gradVec f y‖ ≤ 6 / ‖y‖ := by
  have hn := hs.trans_le hy
  rw [gpJet_mul false (gpModeRadiusSq_props hs).1 hf] at hnum
  change ‖gpModeRadiusSq s y • gradVec f y +
    f y • gradVec (gpModeRadiusSq s) y‖ ≤ 4 * ‖y‖ at hnum
  rw [(gpModeRadiusSq_props hs).2.2 y hy, gpModeRadiusSq_grad hs y hy] at hnum
  have h₁ : ‖f y • ((2 : ℝ) • y)‖ ≤ 2 * ‖y‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_of_le_one_left (by positivity) hfy
  have h₂ := norm_sub_le
    (‖y‖ ^ 2 • gradVec f y + f y • ((2 : ℝ) • y))
    (f y • ((2 : ℝ) • y))
  rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)] at h₂
  rw [le_div_iff₀ hn]
  apply le_of_mul_le_mul_right _ hn
  linarith

private lemma gpMode_XY_grad {s : ℝ} (hs : 0 < s)
    (y : Euc 2) (hy : s ≤ ‖y‖) :
    ‖gradVec (gpModeX s) y‖ ≤ 6 / ‖y‖ ∧
    ‖gradVec (gpModeY s) y‖ ≤ 6 / ‖y‖ := by
  obtain ⟨hX, hY⟩ := gpMode_coordinates hs
  obtain ⟨hx, hy'⟩ := gpMode_XY_bounds hs y hy
  have h₀ : ContDiff ℝ ∞ (fun z : Euc 2 => z 0) :=
    (EuclideanSpace.proj 0 : Euc 2 →L[ℝ] ℝ).contDiff
  have h₁ : ContDiff ℝ ∞ (fun z : Euc 2 => z 1) :=
    (EuclideanSpace.proj 1 : Euc 2 →L[ℝ] ℝ).contDiff
  have hr := (gpModeRadiusSq_props hs).2.1
  have he : ∀ i j : Fin 2, ‖y i • gpE j‖ ≤ ‖y‖ := by
    intro i j
    rw [norm_smul, gpE_norm, mul_one, Real.norm_eq_abs]
    exact gpCoord_abs y i
  constructor
  · apply gpMode_angular_grad_aux hs hX y hy hx
    have hfun : (fun z => gpModeRadiusSq s z * gpModeX s z) =
        (fun z : Euc 2 => z 0 * z 0 - z 1 * z 1) := by
      funext z
      unfold gpModeX
      rw [mul_div_cancel₀ _ (hr z).ne']
      ring
    rw [hfun, gpJet_sub false (h₀.mul h₀) (h₁.mul h₁),
      gpJet_mul false h₀ h₀, gpJet_mul false h₁ h₁,
      gpCoord_grad, gpCoord_grad]
    apply (norm_sub_le _ _).trans
    have h := norm_add_le (y 0 • gpE 0) (y 0 • gpE 0)
    have h' := norm_add_le (y 1 • gpE 1) (y 1 • gpE 1)
    linarith [he 0 0, he 1 1]
  · apply gpMode_angular_grad_aux hs hY y hy hy'
    have hfun : (fun z => gpModeRadiusSq s z * gpModeY s z) =
        (fun z : Euc 2 => 2 * (z 0 * z 1)) := by
      funext z
      unfold gpModeY
      rw [mul_div_cancel₀ _ (hr z).ne']
      ring
    rw [hfun, gpJet_scale false (h₀.mul h₁),
      gpJet_mul false h₀ h₁, gpCoord_grad, gpCoord_grad,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [norm_add_le (y 0 • gpE 1) (y 1 • gpE 0), he 0 1, he 1 0]

private noncomputable def gpXY (X Y : ℝ) : Mat 2 :=
  X • radialMat 0 + Y • radialMat (Real.pi / 4)

private lemma gpXY_eq (X Y : ℝ) :
    gpXY X Y = !![X, Y; Y, -X] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gpXY, radialMat, show 2 * (Real.pi / 4) = Real.pi / 2 by ring]

private lemma gpXY_apply (X Y : ℝ) :
    Matrix.toEuclideanLin (gpXY X Y) (gpE 0) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![X, Y] := by
  rw [gpXY_eq]
  ext i
  change (∑ j : Fin 2, (!![X, Y; Y, -X] : Mat 2) i j * gpE 0 j) =
    (![X, Y] : Fin 2 → ℝ) i
  fin_cases i <;> simp [Fin.sum_univ_two, gpE]

private lemma gpXY_radial {s : ℝ} (hs : 0 < s)
    (y : Euc 2) (hy : s ≤ ‖y‖) :
    gpXY (gpModeX s y) (gpModeY s y) = radialMatVec y := by
  have hn := hs.trans_le hy
  rw [gpXY_eq]
  unfold radialMatVec gpModeX gpModeY
  rw [if_neg (norm_pos_iff.mp hn), (gpModeRadiusSq_props hs).2.2 y hy]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma gpRadial_scale {a : ℝ} (ha : 0 < a)
    {y : Euc 2} (hy : 0 < ‖y‖) :
    radialMatVec (a • y) = radialMatVec y := by
  have hn : 0 < ‖a • y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact mul_pos ha hy
  unfold radialMatVec
  rw [if_neg (norm_pos_iff.mp hn), if_neg (norm_pos_iff.mp hy),
    norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PiLp.smul_apply, smul_eq_mul] <;> field_simp <;> ring

private lemma gpMode_medium_main {l L : ℕ} {r η : ℝ}
    {B D : GPMatrix} {b b' : GPScalar}
    (hdata : GPLayerData l L r η B D b b')
    (y : Euc 2) (hy : 2 * (r * (L : ℝ)) ≤ ‖y‖)
    (hy' : ‖y‖ ≤ (L : ℝ) / 8) :
    D y = B y + η • radialMatVec y := by
  obtain ⟨_, hL, _, hr, hr', _, _, _, _, _, he, _⟩ := hdata
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hn : 0 < ‖y‖ := by nlinarith [mul_pos hr hL']
  let z := (L : ℝ)⁻¹ • y
  have hz : ‖z‖ = ‖y‖ / (L : ℝ) := by
    unfold z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL'), inv_mul_eq_div]
  have hz₀ : 2 * r ≤ ‖z‖ := by
    rw [hz, le_div_iff₀ hL']
    linarith
  have hz₁ : ‖z‖ ≤ 1 / 8 := by
    rw [hz, div_le_iff₀ hL']
    linarith
  have hlocal := (hexBump_props hr (by linarith)).2.2.2.2.2.1 z (by linarith)
  have hcut := (zetaBump_props hr (by linarith)).2.2.2.2 _ hz₀ hz₁
  rw [hcut, one_smul] at hlocal
  rw [he, hlocal, gpRadial_scale (inv_pos.mpr hL') hn]

private lemma gpFactor_relative {a c η s x y : ℝ}
    (ha : a ∈ Set.Icc (7 / 8 : ℝ) (9 / 8))
    (hc : c ∈ Set.Icc (15 / 16 : ℝ) (17 / 16))
    (hη : 0 < η) (hs : 0 < s) (hx : 0 < x)
    (hxy : x ≤ y) (hy : y ≤ 2 * x) :
    |gpFactor a c η s x - gpFactor a c η s y| ≤
      2 * η * gpFactor a c η s x := by
  have h := gpFactor_near ha hc hη hx le_rfl hxy hy
  have hxx : gpFactor a c η x x = 1 := by
    simp [gpFactor, div_self hx.ne']
  rw [hxx, mul_one] at h
  have hy₀ := hx.trans_le hxy
  have he : gpFactor a c η s y =
      gpFactor a c η s x * gpFactor a c η x y := by
    unfold gpFactor
    rw [← Real.exp_add, Real.log_div hy₀.ne' hs.ne',
      Real.log_div hx.ne' hs.ne', Real.log_div hy₀.ne' hx.ne']
    congr 1
    ring
  have hp : 0 < gpFactor a c η s x := Real.exp_pos _
  rw [he]
  have he' : gpFactor a c η s x -
      gpFactor a c η s x * gpFactor a c η x y =
      gpFactor a c η s x * (1 - gpFactor a c η x y) := by ring
  rw [he', abs_mul, abs_of_pos hp]
  linarith [mul_le_mul_of_nonneg_left h hp.le]

private lemma gpFactor_inner {a c η s : ℝ}
    (ha : a ∈ Set.Icc (7 / 8 : ℝ) (9 / 8))
    (hc : c ∈ Set.Icc (15 / 16 : ℝ) (17 / 16))
    (hη : 0 < η) (hη' : η ≤ 1 / 16) (hs : 0 < s) :
    gpFactor a c η (2 * s) s ≤ 2 ∧
    ∀ y : ℝ, s ≤ y → y ≤ 2 * s →
      |gpFactor a c η (2 * s) y - 1| ≤ 4 * η := by
  have hs' : 0 < 2 * s := by positivity
  have he : gpFactor a c η (2 * s) (2 * s) = 1 := by
    simp [gpFactor, div_self hs'.ne']
  have h := gpFactor_relative ha hc hη hs' hs
    (show s ≤ 2 * s by linarith) le_rfl
  rw [he] at h
  have hp : 0 < gpFactor a c η (2 * s) s := Real.exp_pos _
  have hle : gpFactor a c η (2 * s) s ≤ 2 := by
    have h₁ := (le_abs_self _).trans h
    have h₂ := mul_le_mul_of_nonneg_right hη' hp.le
    linarith
  refine ⟨hle, ?_⟩
  intro y hy hy'
  have hm := gpFactor_mono ha hc hη hs' hs hy
  have hm' := gpFactor_mono ha hc hη hs' (hs.trans_le hy) hy'
  rw [he] at hm'
  rw [abs_of_nonneg (sub_nonneg.mpr hm')]
  have h₁ := (le_abs_self _).trans h
  linarith [mul_le_mul_of_nonneg_left hle hη.le]

private lemma gpMode_weight_bounds {a c η s x : ℝ}
    (ha : a ∈ Set.Icc (7 / 8 : ℝ) (9 / 8))
    (hc : c ∈ Set.Icc (15 / 16 : ℝ) (17 / 16))
    (hη : 0 < η) (hη' : η ≤ 1 / 16)
    (hs : 0 < s) (hsx : s ≤ x)
    (y : Euc 2) (hy : x ≤ ‖y‖) :
    0 < gpModeWeight a c η s y ∧
    gpModeWeight a c η s y ≤ gpFactor a c η (2 * s) x ∧
    gpModeWeight a c η s y ≤ 2 ∧
    ‖gradVec (gpModeWeight a c η s) y‖ ≤ 2 / x := by
  let k := gpModeWeight a c η s y
  have hx := hs.trans_le hsx
  have hn := hx.trans_le hy
  have hs' : 0 < 2 * s := by positivity
  have hk : 0 < k := Real.exp_pos _
  have hkx : k ≤ gpFactor a c η (2 * s) x := by
    unfold k
    rw [gpModeWeight_eq a c η hs y (hsx.trans hy)]
    exact gpFactor_mono ha hc hη hs' hx hy
  have hk₂ : k ≤ 2 :=
    hkx.trans ((gpFactor_mono ha hc hη hs' hs hsx).trans
      (gpFactor_inner ha hc hη hη' hs).1)
  have ha₀ : 0 < a := by linarith [ha.1]
  have hc₀ : 0 < c := by linarith [hc.1]
  have hca : c / a ≤ 2 :=
    (div_le_iff₀ ha₀).mpr (by linarith [ha.1, hc.2])
  have hlam : c / a * η ≤ 1 :=
    (mul_le_mul_of_nonneg_right hca hη.le).trans (by linarith)
  have hlam₀ : 0 < c / a * η := mul_pos (div_pos hc₀ ha₀) hη
  refine ⟨hk, hkx, hk₂, ?_⟩
  rw [gpModeWeight_grad a c η hs y (hsx.trans hy), norm_smul,
    Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos hlam₀,
    abs_of_pos (sq_pos_of_pos hn)]
  change c / a * η * |k| / ‖y‖ ^ 2 * ‖y‖ ≤ 2 / x
  rw [abs_of_pos hk]
  calc
    _ = (c / a * η * k) / ‖y‖ := by field_simp
    _ ≤ 2 / ‖y‖ :=
      div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left hk.le hlam).trans hk₂) hn.le
    _ ≤ 2 / x := div_le_div_of_nonneg_left (by norm_num) hx hy

private lemma gpMode_macro_grad {a c η s : ℝ}
    (hs : 0 < s) (y : Euc 2) (hy : s ≤ ‖y‖) :
    let X := gpModeX s y
    let Y := gpModeY s y
    let k := gpModeWeight a c η s
    let t := c / a * η / 2
    y 0 • gpJet false k y =
      k y • ((0 : Euc 2) - t • ((1 + X) • gpE 0 + Y • gpE 1)) := by
  have hn := hs.trans_le hy
  have hR := (gpModeRadiusSq_props hs).2.2 y hy
  have hsq := gpNorm_sq y
  have hne : y 0 ^ 2 + y 1 ^ 2 ≠ 0 := by
    rw [← hsq]
    exact (sq_pos_of_pos hn).ne'
  dsimp only
  change y 0 • gradVec (gpModeWeight a c η s) y = _
  rw [gpModeWeight_grad a c η hs y hy]
  unfold gpModeX gpModeY
  rw [hR, hsq]
  ext i
  fin_cases i <;>
    simp [gpE, PiLp.smul_apply, smul_eq_mul] <;>
    field_simp <;> ring

private lemma gpMode_macro_perp {a c η s : ℝ}
    (ha : 0 < a) (hs : 0 < s) (y : Euc 2) (hy : s ≤ ‖y‖) :
    let X := gpModeX s y
    let Y := gpModeY s y
    let k := gpModeWeight a c η s
    let t := c / a * η / 2
    (-a * y 1) • gpJet true k y =
      k y • ((c * η) • Matrix.toEuclideanLin (gpXY X Y) (gpE 0) -
        t • ((1 + X) • (a • gpE 0) + Y • (a • gpE 1))) := by
  let k := gpModeWeight a c η s
  have hn := hs.trans_le hy
  have hR := (gpModeRadiusSq_props hs).2.2 y hy
  have hsq := gpNorm_sq y
  have hne : y 0 ^ 2 + y 1 ^ 2 ≠ 0 := by
    rw [← hsq]
    exact (sq_pos_of_pos hn).ne'
  have hperp : gpJet true k y =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![-(gradVec k y 1), gradVec k y 0] := rfl
  have hg : gradVec k y = (-(c / a * η) * k y / ‖y‖ ^ 2) • y :=
    gpModeWeight_grad a c η hs y hy
  dsimp only
  rw [hperp, hg, gpXY_apply]
  unfold gpModeX gpModeY
  rw [hR, hsq]
  ext i
  fin_cases i
  · change -a * y 1 * (-(-(c / a * η) * k y /
        (y 0 ^ 2 + y 1 ^ 2) * y 1)) =
      k y * (c * η * ((y 0 ^ 2 - y 1 ^ 2) / (y 0 ^ 2 + y 1 ^ 2)) -
        c / a * η / 2 *
          ((1 + (y 0 ^ 2 - y 1 ^ 2) / (y 0 ^ 2 + y 1 ^ 2)) *
            (a * gpE 0 0) + (2 * y 0 * y 1 / (y 0 ^ 2 + y 1 ^ 2)) *
            (a * gpE 1 0)))
    simp [gpE]
    field_simp
    <;> ring
  · change -a * y 1 * (-(c / a * η) * k y /
        (y 0 ^ 2 + y 1 ^ 2) * y 0) =
      k y * (c * η * (2 * y 0 * y 1 / (y 0 ^ 2 + y 1 ^ 2)) -
        c / a * η / 2 *
          ((1 + (y 0 ^ 2 - y 1 ^ 2) / (y 0 ^ 2 + y 1 ^ 2)) *
            (a * gpE 0 1) + (2 * y 0 * y 1 / (y 0 ^ 2 + y 1 ^ 2)) *
            (a * gpE 1 1)))
    simp [gpE]
    field_simp
    <;> ring

private lemma gpMode_slow_bound {k X Y t f f' u v l x G : ℝ}
    {dk dX dY : Euc 2}
    (hl : 0 ≤ l) (hx : 0 < x) (hG : 0 ≤ G)
    (hk : |k| ≤ 2) (hX : |X| ≤ 1) (hY : |Y| ≤ 1) (ht : |t| ≤ 1)
    (hf : |f| ≤ l * G) (hf' : |f'| ≤ l * G)
    (hu : |u| ≤ l * G) (hv : |v| ≤ l * G)
    (hdk : ‖dk‖ ≤ 2 / x) (hdX : ‖dX‖ ≤ 6 / x) (hdY : ‖dY‖ ≤ 6 / x) :
    let U := u - t * f
    let V := v - t * f'
    let W := f - t * f + X * U + Y * V
    |k * W| ≤ 12 * (l * G) ∧
    ‖k • (U • dX + V • dY) + W • dk‖ ≤ 60 * (l / x) * G := by
  let U := u - t * f
  let V := v - t * f'
  let W := f - t * f + X * U + Y * V
  have htf : |t * f| ≤ l * G := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hf
  have htf' : |t * f'| ≤ l * G := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hf'
  have hU : |U| ≤ 2 * (l * G) :=
    (abs_sub _ _).trans (by linarith)
  have hV : |V| ≤ 2 * (l * G) :=
    (abs_sub _ _).trans (by linarith)
  have hXU : |X * U| ≤ 2 * (l * G) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hX).trans hU
  have hYV : |Y * V| ≤ 2 * (l * G) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hY).trans hV
  have hW : |W| ≤ 6 * (l * G) := by
    unfold W
    linarith [abs_sub f (t * f), abs_add_le (f - t * f) (X * U),
      abs_add_le (f - t * f + X * U) (Y * V)]
  have h₁ : ‖U • dX‖ ≤ 2 * (l * G) * (6 / x) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hU hdX (norm_nonneg _) (by positivity)
  have h₂ : ‖V • dY‖ ≤ 2 * (l * G) * (6 / x) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hV hdY (norm_nonneg _) (by positivity)
  have h₃ : ‖W • dk‖ ≤ 6 * (l * G) * (2 / x) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hW hdk (norm_nonneg _) (by positivity)
  have h₄ : ‖k • (U • dX + V • dY)‖ ≤
      2 * (2 * (l * G) * (6 / x) + 2 * (l * G) * (6 / x)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hk ((norm_add_le _ _).trans (add_le_add h₁ h₂))
      (norm_nonneg _) (by norm_num)
  change |k * W| ≤ _ ∧ ‖k • (U • dX + V • dY) + W • dk‖ ≤ _
  constructor
  · rw [abs_mul]
    exact (mul_le_mul hk hW (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
  · exact (norm_add_le _ _).trans ((add_le_add h₄ h₃).trans (le_of_eq (by ring)))

set_option maxHeartbeats 1000000 in
private lemma gpMode_raw_jet (rot : Bool)
    {a c η s l x G m : ℝ} {b f f' u v : GPScalar}
    {e e' extra : Euc 2} (y : Euc 2)
    (hs : 0 < s) (hl : 0 ≤ l) (hx : 0 < x) (hG : 0 ≤ G)
    (hsy : s ≤ ‖y‖) (hxy : x ≤ ‖y‖)
    (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
    (hf' : ContDiff ℝ ∞ f') (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hby : b y = m + f y)
    (hjb : gpJet rot b y = e + gpJet rot f y)
    (ht : |c / a * η / 2| ≤ 1)
    (hfy : |f y| ≤ l * G) (hf'y : |f' y| ≤ l * G)
    (huy : |u y| ≤ l * G) (hvy : |v y| ≤ l * G)
    (hk : |gpModeWeight a c η s y| ≤ 2)
    (hdk : ‖gradVec (gpModeWeight a c η s) y‖ ≤ 2 / x)
    (hmacro : m • gpJet rot (gpModeWeight a c η s) y =
      gpModeWeight a c η s y • (extra -
        (c / a * η / 2) •
          ((1 + gpModeX s y) • e + gpModeY s y • e'))) :
    let X := gpModeX s y
    let Y := gpModeY s y
    let k := gpModeWeight a c η s y
    let t := c / a * η / 2
    let V := gpModeRaw a c η s b f f' u v
    |V y - k * m| ≤ 12 * (l * G) ∧
    ‖gpJet rot V y - k •
      ((e + gpJet rot f y) -
        t • ((1 + X) • (e + gpJet rot f y) +
          Y • (e' + gpJet rot f' y)) +
        (X • gpJet rot u y + Y • gpJet rot v y + extra))‖ ≤
          60 * (l / x) * G := by
  let X := gpModeX s
  let Y := gpModeY s
  let k := gpModeWeight a c η s
  let t := c / a * η / 2
  let U : GPScalar := fun z => u z - t * f z
  let V : GPScalar := fun z => v z - t * f' z
  let W : GPScalar := fun z => b z - t * f z + X z * U z + Y z * V z
  let w := f y - t * f y + X y * U y + Y y * V y
  have hU : ContDiff ℝ ∞ U := hu.sub (contDiff_const.mul hf)
  have hV : ContDiff ℝ ∞ V := hv.sub (contDiff_const.mul hf')
  have hX : ContDiff ℝ ∞ X := (gpMode_coordinates hs).1
  have hY : ContDiff ℝ ∞ Y := (gpMode_coordinates hs).2
  have hk' : ContDiff ℝ ∞ k := gpModeWeight_smooth a c η hs
  have hW : ContDiff ℝ ∞ W :=
    ((hb.sub (contDiff_const.mul hf)).add (hX.mul hU)).add (hY.mul hV)
  have he : gpModeRaw a c η s b f f' u v = fun z => k z * W z := by
    funext z
    unfold gpModeRaw W U V X Y k t
    ring
  have hew : W y = m + w := by
    unfold W w
    rw [hby]
    ring
  obtain ⟨hXy, hYy⟩ := gpMode_XY_bounds hs y hsy
  obtain ⟨hdX, hdY⟩ := gpMode_XY_grad hs y hsy
  have hdx : ‖gpJet rot X y‖ ≤ 6 / x := by
    rw [gpJet_norm]
    exact hdX.trans (div_le_div_of_nonneg_left (by norm_num) hx hxy)
  have hdy : ‖gpJet rot Y y‖ ≤ 6 / x := by
    rw [gpJet_norm]
    exact hdY.trans (div_le_div_of_nonneg_left (by norm_num) hx hxy)
  have hdk' : ‖gpJet rot k y‖ ≤ 2 / x := by
    rw [gpJet_norm]
    exact hdk
  obtain ⟨hval, hslow⟩ :=
    gpMode_slow_bound hl hx hG hk hXy hYy ht hfy hf'y huy hvy hdk' hdx hdy
  have hju : gpJet rot U y = gpJet rot u y - t • gpJet rot f y := by
    unfold U
    rw [gpJet_sub rot hu (contDiff_const.mul hf), gpJet_scale rot hf]
  have hjv : gpJet rot V y = gpJet rot v y - t • gpJet rot f' y := by
    unfold V
    rw [gpJet_sub rot hv (contDiff_const.mul hf'), gpJet_scale rot hf']
  have hjw : gpJet rot W y =
      (e + gpJet rot f y - t • gpJet rot f y) +
        (X y • (gpJet rot u y - t • gpJet rot f y) +
          U y • gpJet rot X y) +
        (Y y • (gpJet rot v y - t • gpJet rot f' y) +
          V y • gpJet rot Y y) := by
    unfold W
    rw [gpJet_add rot
      ((hb.sub (contDiff_const.mul hf)).add (hX.mul hU)) (hY.mul hV),
      gpJet_add rot (hb.sub (contDiff_const.mul hf)) (hX.mul hU),
      gpJet_sub rot hb (contDiff_const.mul hf), gpJet_scale rot hf,
      gpJet_mul rot hX hU, gpJet_mul rot hY hV, hjb, hju, hjv]
  dsimp only
  rw [he]
  constructor
  · change |k y * W y - k y * m| ≤ _
    rw [hew, mul_add, add_sub_cancel_left]
    exact hval
  · rw [gpJet_mul rot hk' hW, hjw, hew, add_smul, hmacro]
    have heq :
        k y • ((e + gpJet rot f y - t • gpJet rot f y) +
          (X y • (gpJet rot u y - t • gpJet rot f y) +
            U y • gpJet rot X y) +
          (Y y • (gpJet rot v y - t • gpJet rot f' y) +
            V y • gpJet rot Y y)) +
          (k y • (extra - t • ((1 + X y) • e + Y y • e')) +
            w • gpJet rot k y) -
          k y • ((e + gpJet rot f y) -
            t • ((1 + X y) • (e + gpJet rot f y) +
              Y y • (e' + gpJet rot f' y)) +
            (X y • gpJet rot u y + Y y • gpJet rot v y + extra)) =
        k y • (U y • gpJet rot X y + V y • gpJet rot Y y) +
          w • gpJet rot k y := by
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact hslow

private lemma gpMode_frozen_bound
    {B : Mat 2} {X Y η a c k G : ℝ}
    {w₀ w₁ t₀ t₁ p₀ p₁ q₀ q₁ : Euc 2}
    (hX : |X| ≤ 1) (hY : |Y| ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1) (hk : 0 ≤ k) (hk' : k ≤ 2)
    (hG : 1 ≤ G) (ht : |c / a * η / 2| ≤ η)
    (hM : matOpNorm (gpXY X Y) ≤ 1)
    (hw₀ : ‖w₀‖ ≤ 2 * G) (hw₁ : ‖w₁‖ ≤ 2 * G)
    (ht₀ : ‖t₀‖ ≤ η * G) (ht₁ : ‖t₁‖ ≤ η * G)
    (hp₀ : Matrix.toEuclideanLin B w₀ = p₀)
    (hp₁ : Matrix.toEuclideanLin B w₁ = p₁)
    (h₀ : ‖Matrix.toEuclideanLin B t₀ +
      η • Matrix.toEuclideanLin (radialMat 0) w₀ - q₀ -
      (c * η) • Matrix.toEuclideanLin (radialMat 0) (gpE 0)‖ ≤
      64 * η ^ 2 + η * ‖t₀‖)
    (h₁ : ‖Matrix.toEuclideanLin B t₁ +
      η • Matrix.toEuclideanLin (radialMat (Real.pi / 4)) w₀ - q₁ -
      (c * η) • Matrix.toEuclideanLin (radialMat (Real.pi / 4)) (gpE 0)‖ ≤
      64 * η ^ 2 + η * ‖t₁‖) :
    let t := c / a * η / 2
    let M := gpXY X Y
    let W := k • (w₀ - t • ((1 + X) • w₀ + Y • w₁) +
      (X • t₀ + Y • t₁))
    let P := k • (p₀ - t • ((1 + X) • p₀ + Y • p₁) +
      (X • q₀ + Y • q₁ + (c * η) • Matrix.toEuclideanLin M (gpE 0)))
    ‖W‖ ≤ 20 * G ∧
    ‖Matrix.toEuclideanLin (B + η • M) W - P‖ ≤
      420 * (η ^ 2 * k) * G := by
  let t := c / a * η / 2
  let M := gpXY X Y
  let z := t • ((1 + X) • w₀ + Y • w₁)
  let u := X • t₀ + Y • t₁
  let p := p₀ - t • ((1 + X) • p₀ + Y • p₁)
  let q := X • q₀ + Y • q₁ + (c * η) • Matrix.toEuclideanLin M (gpE 0)
  have hG₀ : 0 ≤ G := by linarith
  have hX' : |1 + X| ≤ 2 := by
    have h := abs_add_le (1 : ℝ) X
    rw [abs_one] at h
    linarith
  have hz : ‖z‖ ≤ 6 * η * G := by
    have hx : ‖(1 + X) • w₀‖ ≤ 2 * (2 * G) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hX' hw₀ (norm_nonneg _) (by norm_num)
    have hy : ‖Y • w₁‖ ≤ 2 * G := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hY).trans hw₁
    unfold z
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul ht ((norm_add_le _ _).trans (add_le_add hx hy))
      (norm_nonneg _) hη.le).trans (le_of_eq (by ring))
  have hu : ‖u‖ ≤ 2 * η * G := by
    have hx : ‖X • t₀‖ ≤ η * G := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hX).trans ht₀
    have hy : ‖Y • t₁‖ ≤ η * G := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hY).trans ht₁
    exact (norm_add_le _ _).trans ((add_le_add hx hy).trans (le_of_eq (by ring)))
  have hpu : p = Matrix.toEuclideanLin B (w₀ - z) := by
    unfold p z
    rw [map_sub, map_smul, map_add, map_smul, map_smul, hp₀, hp₁]
  have hcomb := gpMode_frozen_combine hX hY h₀ h₁
  have herr : ‖Matrix.toEuclideanLin B u +
      η • Matrix.toEuclideanLin M w₀ - q‖ ≤ η ^ 2 * (140 * G) := by
    apply le_trans hcomb
    have hsum := mul_le_mul_of_nonneg_left (add_le_add ht₀ ht₁) hη.le
    have hlarge := mul_le_mul_of_nonneg_left hG (sq_nonneg η)
    linarith [sq_nonneg η]
  have hu' : ‖u‖ ≤ η * (140 * G) := by
    linarith [mul_nonneg hη.le hG₀]
  have hz' : ‖z‖ ≤ η * (140 * G) := by
    linarith [mul_nonneg hη.le hG₀]
  have hlin := gpMode_linearized_error hη hk hM herr hu' hz' hpu
  change ‖k • (w₀ - z + u)‖ ≤ 20 * G ∧
    ‖Matrix.toEuclideanLin (B + η • M) (k • (w₀ - z + u)) -
      k • (p + q)‖ ≤ 420 * (η ^ 2 * k) * G
  constructor
  · have he := mul_le_of_le_one_left hG₀ hη'
    have hw : ‖w₀ - z + u‖ ≤ 10 * G := by
      linarith [norm_sub_le w₀ z, norm_add_le (w₀ - z) u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
    exact (mul_le_mul hk' hw (norm_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
  · exact hlin.trans (le_of_eq (by ring))

private lemma gpMode_error_transfer {L : ℕ} {D : GPMatrix}
    {A : Mat 2} {W P w p : Euc 2} {η k k' δ l x G : ℝ}
    (hD : GPMedium L D) (y : Euc 2)
    (hδ : 0 ≤ δ) (hl : 0 ≤ l) (hx : 0 < x) (hG : 0 ≤ G)
    (hk : k ≤ k') (hk' : 0 ≤ k')
    (hdiff : ∀ z, ‖Matrix.toEuclideanLin (D y) z -
      Matrix.toEuclideanLin A z‖ ≤ δ * ‖z‖)
    (hW : ‖W‖ ≤ 20 * G)
    (hP : ‖Matrix.toEuclideanLin A W - P‖ ≤ 420 * (η ^ 2 * k) * G)
    (hw : ‖w - W‖ ≤ 60 * (l / x) * G)
    (hp : ‖p - P‖ ≤ 60 * (l / x) * G) :
    ‖Matrix.toEuclideanLin (D y) w - p‖ ≤
      1000 * (η ^ 2 * k' + δ + l / x) * G := by
  have h₁ := gpMedium_action hD y (w - W)
  rw [map_sub] at h₁
  have h₂ := (hdiff W).trans (mul_le_mul_of_nonneg_left hW hδ)
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk (sq_nonneg η)) hG
  have h₄ := norm_sub_le
    (Matrix.toEuclideanLin (D y) w - Matrix.toEuclideanLin A W) (p - P)
  have h₅ := norm_add_le
    (Matrix.toEuclideanLin (D y) w - Matrix.toEuclideanLin (D y) W)
    (Matrix.toEuclideanLin (D y) W - Matrix.toEuclideanLin A W)
  rw [sub_add_sub_cancel] at h₅
  have h₆ := norm_add_le
    ((Matrix.toEuclideanLin (D y) w - Matrix.toEuclideanLin A W) - (p - P))
    (Matrix.toEuclideanLin A W - P)
  rw [show (Matrix.toEuclideanLin (D y) w - Matrix.toEuclideanLin A W) -
      (p - P) + (Matrix.toEuclideanLin A W - P) =
      Matrix.toEuclideanLin (D y) w - p by abel] at h₆
  linarith [mul_nonneg hδ hG, mul_nonneg (div_nonneg hl hx.le) hG,
    mul_nonneg (mul_nonneg (sq_nonneg η) hk') hG]

private lemma gpMode_change_point {v w b p m n k d η l x G : ℝ}
    (hη : 0 ≤ η) (hl : 0 ≤ l) (hx : 0 < x) (hG : 1 ≤ G)
    (hd : |d| ≤ 1) (hkd : |k - d| ≤ 4 * η)
    (hm : |m| ≤ 4 * x) (hn : |n| ≤ 4 * x)
    (hb : |b - m| ≤ l * G) (hp : |p - n| ≤ l * G)
    (hv : |v - k * m| ≤ 12 * (l * G))
    (hw : |w - k * n| ≤ 12 * (l * G)) :
    (2 * |v - d * b| + |w - d * p|) / x ≤
      100 * (η + l / x) * G := by
  have aux : ∀ V B M : ℝ, |M| ≤ 4 * x → |B - M| ≤ l * G →
      |V - k * M| ≤ 12 * (l * G) →
      |V - d * B| ≤ 13 * (l * G) + 16 * η * x := by
    intro V B M hM hB hV
    have h₁ : |(k - d) * M| ≤ 4 * η * (4 * x) := by
      rw [abs_mul]
      exact mul_le_mul hkd hM (abs_nonneg _) (by positivity)
    have h₂ : |d * (B - M)| ≤ l * G := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans hB
    rw [show V - d * B = (V - k * M) + (k - d) * M - d * (B - M) by ring]
    linarith [abs_add_le (V - k * M) ((k - d) * M),
      abs_sub (V - k * M + (k - d) * M) (d * (B - M))]
  have h₁ := aux v b m hm hb hv
  have h₂ := aux w p n hn hp hw
  have h₃ := mul_le_mul_of_nonneg_left hG (mul_nonneg hη hx.le)
  have h₄ := mul_nonneg hl (show 0 ≤ G by linarith)
  rw [div_le_iff₀ hx]
  have he : 100 * (η + l / x) * G * x =
      100 * (η * x * G + l * G) := by
    field_simp
    <;> ring
  rw [he]
  linarith [mul_nonneg hη hx.le]

private def GPModePoint (l η G : ℝ) (y : Euc 2)
    (χ ψ χ₁ ψ₁ u₀ p₀ u₁ p₁ : GPScalar) : Prop :=
  (‖gradVec χ y‖ ≤ G ∧ |χ y| ≤ l * G) ∧
  (‖gradVec ψ y‖ ≤ G ∧ |ψ y| ≤ l * G) ∧
  (‖gradVec χ₁ y‖ ≤ G ∧ |χ₁ y| ≤ l * G) ∧
  (‖gradVec ψ₁ y‖ ≤ G ∧ |ψ₁ y| ≤ l * G) ∧
  (‖gradVec u₀ y‖ ≤ η * G ∧ |u₀ y| ≤ l * G) ∧
  (‖gradVec p₀ y‖ ≤ η * G ∧ |p₀ y| ≤ l * G) ∧
  (‖gradVec u₁ y‖ ≤ η * G ∧ |u₁ y| ≤ l * G) ∧
  (‖gradVec p₁ y‖ ≤ η * G ∧ |p₁ y| ≤ l * G)

private lemma gpMode_point_of_controls {l η : ℝ}
    {g χ ψ χ₁ ψ₁ u₀ p₀ u₁ p₁ : GPScalar}
    (hl : 0 ≤ l) (hη : η ≤ 1) (hg : ∀ y, 0 ≤ g y)
    (hχ : GPControls l 1 g χ) (hψ : GPControls l 1 g ψ)
    (hχ₁ : GPControls l 1 g χ₁) (hψ₁ : GPControls l 1 g ψ₁)
    (hu₀ : GPControls l η g u₀) (hp₀ : GPControls l η g p₀)
    (hu₁ : GPControls l η g u₁) (hp₁ : GPControls l η g p₁) :
    ∀ y, GPModePoint l η (g y) y χ ψ χ₁ ψ₁ u₀ p₀ u₁ p₁ := by
  intro y
  have hle := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (hg y) hη) hl
  exact ⟨by simpa only [one_mul] using hχ y,
    by simpa only [one_mul] using hψ y,
    by simpa only [one_mul] using hχ₁ y,
    by simpa only [one_mul] using hψ₁ y,
    ⟨(hu₀ y).1, (hu₀ y).2.trans hle⟩,
    ⟨(hp₀ y).1, (hp₀ y).2.trans hle⟩,
    ⟨(hu₁ y).1, (hu₁ y).2.trans hle⟩,
    ⟨(hp₁ y).1, (hp₁ y).2.trans hle⟩⟩

set_option maxHeartbeats 2000000 in
private lemma gpMode_raw_point {C : ℝ}
    {l L : ℕ} {r η a c x δ G : ℝ} {B D : GPMatrix} {b b' : GPScalar}
    {χ ψ χ₁ ψ₁ u₀ p₀ u₁ p₁ : GPScalar}
    (hdata : GPLayerData l L r η B D b b')
    (ha : a ∈ Set.Icc (7 / 8 : ℝ) (9 / 8))
    (hc : c ∈ Set.Icc (15 / 16 : ℝ) (17 / 16))
    (h₀ : GPModeBase (l : ℝ) a C B 0 χ ψ)
    (h₁ : GPModeBase (l : ℝ) a C B 1 χ₁ ψ₁)
    (hδ₀ : GPModePert (l : ℝ) c η C B χ (radialMat 0) u₀ p₀)
    (hδ₁ : GPModePert (l : ℝ) c η C B χ (radialMat (Real.pi / 4)) u₁ p₁)
    (he : b = (fun y => y 0 + χ y))
    (hsx : r * (L : ℝ) ≤ x) (hxT : 2 * x ≤ (L : ℝ) / 8)
    (hδ : 0 ≤ δ) (hcase : 2 * (r * (L : ℝ)) ≤ x ∨ δ = 2 * η)
    (y : Euc 2) (hy : y ∈ closedAnnulus x (2 * x))
    (hG : 1 ≤ G)
    (hpt : GPModePoint (l : ℝ) η G y χ ψ χ₁ ψ₁ u₀ p₀ u₁ p₁) :
    let s := r * (L : ℝ)
    let p := gpStream a ψ
    let v := gpModeRaw a c η s b χ χ₁ u₀ u₁
    let w := gpModeRaw a c η s p ψ ψ₁ p₀ p₁
    ‖gpError D v w y‖ ≤
      1000 * (η ^ 2 * gpFactor a c η (2 * s) x + δ + (l : ℝ) / x) * G ∧
    ∀ d : ℝ, |d| ≤ 1 → |gpModeWeight a c η s y - d| ≤ 4 * η →
      (2 * |v y - d * b y| + |w y - d * p y|) / x ≤
        100 * (η + (l : ℝ) / x) * G := by
  have hdata' := hdata
  obtain ⟨hl, hL, _, hr, _, _, hη, hη', _, hD, _, hb, _⟩ := hdata'
  obtain ⟨hχ, hψ, hχ₁, hψ₁, hu₀, hp₀, hu₁, hp₁⟩ := hpt
  let s := r * (L : ℝ)
  let X := gpModeX s y
  let Y := gpModeY s y
  let M := gpXY X Y
  let t := c / a * η / 2
  let k := gpModeWeight a c η s y
  let p := gpStream a ψ
  let v := gpModeRaw a c η s b χ χ₁ u₀ u₁
  let w := gpModeRaw a c η s p ψ ψ₁ p₀ p₁
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hl' : 0 ≤ (l : ℝ) := by positivity
  have hs : 0 < s := mul_pos hr hL'
  have hx : 0 < x := hs.trans_le hsx
  have hxy : x ≤ ‖y‖ := hy.1
  have hsy : s ≤ ‖y‖ := hsx.trans hxy
  have hG₀ : 0 ≤ G := by linarith
  have ha₀ : 0 < a := by linarith [ha.1]
  have hc₀ : 0 < c := by linarith [hc.1]
  have hca : c / a ≤ 2 :=
    (div_le_iff₀ ha₀).mpr (by linarith [ha.1, hc.2])
  have ht : |t| ≤ η := by
    have ht₀ : 0 < t := by unfold t; positivity
    rw [abs_of_pos ht₀]
    unfold t
    linarith [mul_le_mul_of_nonneg_right hca hη.le]
  have ht' : |t| ≤ 1 := by linarith
  obtain ⟨hk, hkx, hk₂, hdk⟩ :=
    gpMode_weight_bounds ha hc hη hη' hs hsx y hxy
  have hkabs : |k| ≤ 2 := by
    rw [abs_of_pos hk]
    exact hk₂
  obtain ⟨hX, hY⟩ := gpMode_XY_bounds hs y hsy
  have hMe : M = radialMatVec y := gpXY_radial hs y hsy
  have hM : matOpNorm M ≤ 1 := by
    rw [hMe]
    exact (radialMatVec_props y).2.2.1
  have hdiff : ∀ z, ‖Matrix.toEuclideanLin (D y) z -
      Matrix.toEuclideanLin (B y + η • M) z‖ ≤ δ * ‖z‖ := by
    intro z
    rcases hcase with hmain | hcollar
    · rw [gpMode_medium_main hdata y (hmain.trans hxy) (hy.2.trans hxT),
        hMe, sub_self, norm_zero]
      exact mul_nonneg hδ (norm_nonneg _)
    · have hB := gpMat_bound (D y - B y) z
      rw [map_sub, LinearMap.sub_apply] at hB
      have hB' := hB.trans (mul_le_mul_of_nonneg_right
        (gpLayer_op_diff hdata y) (norm_nonneg _))
      have hM' : ‖η • Matrix.toEuclideanLin M z‖ ≤ η * ‖z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη]
        exact mul_le_mul_of_nonneg_left
          ((gpMat_bound M z).trans (mul_le_of_le_one_left (norm_nonneg _) hM))
          hη.le
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        ← sub_sub, hcollar]
      exact (norm_sub_le _ _).trans ((add_le_add hB' hM').trans (le_of_eq (by ring)))
  have hjb : gpJet false b y = gpE 0 + gpJet false χ y := by
    rw [he]
    exact gpGrad_add_coord h₀.1.1 y
  have hjp : gpJet true p y = a • gpE 0 + gpJet true ψ y := by
    change perpGrad (gpStream a ψ) y = a • gpE 0 + perpGrad ψ y
    rw [gpStream_perp h₀.2.1.1, add_comm]
    rfl
  have hbval : b y = y 0 + χ y := by rw [he]
  have hpval : p y = -a * y 1 + ψ y := by
    unfold p gpStream
    ring
  obtain ⟨hvv, hvj⟩ := gpMode_raw_jet false
    (e' := gpE 1) (extra := 0) (a := a) (c := c) (η := η)
    y hs hl' hx hG₀ hsy hxy hb.1 h₀.1.1 h₁.1.1 hδ₀.1.1 hδ₁.1.1
    hbval hjb ht' hχ.2 hχ₁.2 hu₀.2 hu₁.2 hkabs hdk
    (gpMode_macro_grad hs y hsy)
  obtain ⟨hwv, hwj⟩ := gpMode_raw_jet true
    (e' := a • gpE 1)
    (extra := (c * η) • Matrix.toEuclideanLin M (gpE 0))
    (a := a) (c := c) (η := η)
    y hs hl' hx hG₀ hsy hxy (gpStream_smooth h₀.2.1.1 a)
    h₀.2.1.1 h₁.2.1.1 hδ₀.2.1.1 hδ₁.2.1.1
    hpval hjp ht' hψ.2 hψ₁.2 hp₀.2 hp₁.2 hkabs hdk
    (gpMode_macro_perp ha₀ hs y hsy)
  let w₀ := gpE 0 + gradVec χ y
  let w₁ := gpE 1 + gradVec χ₁ y
  let P₀ := a • gpE 0 + perpGrad ψ y
  let P₁ := a • gpE 1 + perpGrad ψ₁ y
  let W := k • (w₀ - t • ((1 + X) • w₀ + Y • w₁) +
    (X • gradVec u₀ y + Y • gradVec u₁ y))
  let P := k • (P₀ - t • ((1 + X) • P₀ + Y • P₁) +
    (X • perpGrad p₀ y + Y • perpGrad p₁ y +
      (c * η) • Matrix.toEuclideanLin M (gpE 0)))
  have hw₀ : ‖w₀‖ ≤ 2 * G := by
    apply (norm_add_le _ _).trans
    rw [gpE_norm]
    linarith [hχ.1]
  have hw₁ : ‖w₁‖ ≤ 2 * G := by
    apply (norm_add_le _ _).trans
    rw [gpE_norm]
    linarith [hχ₁.1]
  have hP₀ : Matrix.toEuclideanLin (B y) w₀ = P₀ := by
    have h : Matrix.toEuclideanLin (B y) w₀ - a • gpE 0 = perpGrad ψ y :=
      h₀.2.2.2 y
    unfold P₀
    rw [← h]
    abel
  have hP₁ : Matrix.toEuclideanLin (B y) w₁ = P₁ := by
    have h : Matrix.toEuclideanLin (B y) w₁ - a • gpE 1 = perpGrad ψ₁ y :=
      h₁.2.2.2 y
    unfold P₁
    rw [← h]
    abel
  obtain ⟨hW, hP⟩ := gpMode_frozen_bound
    (a := a) (c := c) (k := k) (X := X) (Y := Y)
    hX hY hη (by linarith) hk.le hk₂ hG ht hM hw₀ hw₁
    hu₀.1 hu₁.1 hP₀ hP₁ (hδ₀.2.2 y) (hδ₁.2.2 y)
  have hvj' : ‖gradVec v y - W‖ ≤ 60 * ((l : ℝ) / x) * G := by
    have hvj0 := hvj
    rw [add_zero] at hvj0
    exact hvj0
  have hwj' : ‖perpGrad w y - P‖ ≤ 60 * ((l : ℝ) / x) * G := hwj
  refine ⟨?_, ?_⟩
  · exact gpMode_error_transfer hD y hδ hl' hx hG₀ hkx (Real.exp_pos _).le
      hdiff hW hP hvj' hwj'
  · intro d hd hkd
    have hm : |y 0| ≤ 4 * x := (gpCoord_abs y 0).trans (by linarith [hy.2])
    have hn : |-a * y 1| ≤ 4 * x := by
      rw [abs_mul, abs_neg, abs_of_pos ha₀]
      have h := mul_le_mul (show a ≤ 2 by linarith [ha.2])
        ((gpCoord_abs y 1).trans hy.2) (abs_nonneg _) (by norm_num)
      linarith
    have hbm : |b y - y 0| ≤ (l : ℝ) * G := by
      rw [hbval, add_sub_cancel_left]
      exact hχ.2
    have hpn : |p y - -a * y 1| ≤ (l : ℝ) * G := by
      rw [hpval, add_sub_cancel_left]
      exact hψ.2
    exact gpMode_change_point hη.le hl' hx hG hd hkd hm hn hbm hpn hvv hwv

set_option maxHeartbeats 2000000 in
private lemma gpModeRaw_estimates (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {l L : ℕ} {r η a c : ℝ} {B D : GPMatrix} {b b' : GPScalar}
      {χ ψ χ₁ ψ₁ u₀ p₀ u₁ p₁ : GPScalar},
      GPLayerData l L r η B D b b' →
      a ∈ Set.Icc (7 / 8 : ℝ) (9 / 8) →
      c ∈ Set.Icc (15 / 16 : ℝ) (17 / 16) →
      GPModeBase (l : ℝ) a C B 0 χ ψ →
      GPModeBase (l : ℝ) a C B 1 χ₁ ψ₁ →
      GPModePert (l : ℝ) c η C B χ (radialMat 0) u₀ p₀ →
      GPModePert (l : ℝ) c η C B χ (radialMat (Real.pi / 4)) u₁ p₁ →
      b = (fun y => y 0 + χ y) →
      let s := r * (L : ℝ)
      let T := (L : ℝ) / 8
      let d := gpFactor a c η (2 * s) T
      let p := gpStream a ψ
      let v := gpModeRaw a c η s b χ χ₁ u₀ u₁
      let w := gpModeRaw a c η s p ψ ψ₁ p₀ p₁
      let M := K * (η + (l : ℝ) / (2 * s))
      gpMass s (gpError D v w) ≤ M ∧
      gpMeanSq s (gpChangeSize s b v p w) ≤ M ^ 2 ∧
      gpMass (T / 2) (gpError D v w) ≤ M ∧
      gpMeanSq (T / 2) (gpChangeSize (T / 2) v (fun y => d * b y)
        w (fun y => d * p y)) ≤ M ^ 2 ∧
      ∀ x : ℝ, 2 * s ≤ x → x < T / 2 →
        gpMass x (gpError D v w) ≤
          K * (η ^ 2 * gpFactor a c η (2 * s) x + (l : ℝ) / x) := by
  obtain ⟨P, hP, havg⟩ := gpPeriodic_avg_exists
  let U := 2 + 1280 * P * C
  have hU : 0 < U := by unfold U; positivity
  refine ⟨10000 * U, by positivity, ?_⟩
  intro l L r η a c B D b b' χ ψ χ₁ ψ₁ u₀ p₀ u₁ p₁
    hdata ha hc h₀ h₁ hδ₀ hδ₁ he
  have hdata' := hdata
  obtain ⟨hl, hL, _, hr, hr', hsep, hη, hη', _, hD, _, hb, _⟩ := hdata'
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  let s := r * (L : ℝ)
  let T := (L : ℝ) / 8
  let q := T / 2
  let d := gpFactor a c η (2 * s) T
  let p := gpStream a ψ
  let v := gpModeRaw a c η s b χ χ₁ u₀ u₁
  let w := gpModeRaw a c η s p ψ ψ₁ p₀ p₁
  let F := gpError D v w
  let E := η + (l : ℝ) / (2 * s)
  let M := 10000 * U * E
  have hs : 0 < s := mul_pos hr hL'
  have hq : 0 < q := by unfold q T; positivity
  have hsq : 2 * s < q := by
    unfold s q T
    linarith [mul_lt_mul_of_pos_right hr' hL']
  have hqT : 2 * q = T := by unfold q; ring
  have hs' : 0 < 2 * s := by positivity
  have hE : 0 < E := by unfold E; positivity
  have hp : ContDiff ℝ ∞ p := gpStream_smooth h₀.2.1.1 a
  have hv : ContDiff ℝ ∞ v :=
    gpModeRaw_smooth a c η hs hb.1 h₀.1.1 h₁.1.1 hδ₀.1.1 hδ₁.1.1
  have hw : ContDiff ℝ ∞ w :=
    gpModeRaw_smooth a c η hs hp h₀.2.1.1 h₁.2.1.1 hδ₀.2.1.1 hδ₁.2.1.1
  have hF : Continuous F := gpError_cont hD.1 hv hw
  obtain ⟨g, hg, hg₁, hχ, hψ, hχ₁, hψ₁, hu₀, hp₀, hu₁, hp₁⟩ :=
    gpMode_cover hl' hP hC hη havg h₀.1 h₀.2.1 h₁.1 h₁.2.1
      hδ₀.1 hδ₀.2.1 hδ₁.1 hδ₁.2.1
  have hpt := gpMode_point_of_controls hl'.le (show η ≤ 1 by linarith)
    hg.2.1 hχ hψ hχ₁ hψ₁ hu₀ hp₀ hu₁ hp₁
  have hgx : ∀ x : ℝ, s ≤ x → gpMeanSq x g ≤ U ^ 2 := by
    intro x hx
    apply hg.2.2
    change 16 * (l : ℝ) ≤ s at hsep
    linarith
  have hmass : ∀ x δ : ℝ, s ≤ x → 2 * x ≤ T → 0 ≤ δ →
      (2 * s ≤ x ∨ δ = 2 * η) →
      gpMass x F ≤ 2000 * U *
        (η ^ 2 * gpFactor a c η (2 * s) x + δ + (l : ℝ) / x) := by
    intro x δ hx hxT hδ hcase
    have hx₀ := hs.trans_le hx
    let H := η ^ 2 * gpFactor a c η (2 * s) x + δ + (l : ℝ) / x
    have hH : 0 ≤ H := by unfold H gpFactor; positivity
    have h := gpMass_control hF hg.1 hg.1
      (show 0 ≤ 1000 * H by positivity) (show (0 : ℝ) ≤ 0 from le_rfl)
      hU.le hU.le (hgx x hx) (hgx x hx) (by
        intro y hy
        rw [zero_mul, add_zero]
        exact (gpMode_raw_point hdata ha hc h₀ h₁ hδ₀ hδ₁ he
          hx hxT hδ hcase y hy (hg₁ y) (hpt y)).1)
    change gpMass x F ≤ 2000 * U * H
    exact h.trans (le_of_eq (by ring))
  have hchange : ∀ x δ d' : ℝ, s ≤ x → 2 * x ≤ T → 0 ≤ δ →
      (2 * s ≤ x ∨ δ = 2 * η) → |d'| ≤ 1 →
      (∀ y ∈ closedAnnulus x (2 * x),
        |gpModeWeight a c η s y - d'| ≤ 4 * η) →
      gpMeanSq x (gpChangeSize x v (fun y => d' * b y)
        w (fun y => d' * p y)) ≤ M ^ 2 := by
    intro x δ d' hx hxT hδ hcase hd' hnear
    let f := gpChangeSize x v (fun y => d' * b y) w (fun y => d' * p y)
    have hx₀ := hs.trans_le hx
    have hf : Continuous f :=
      ((continuous_const.mul
        ((continuous_const.mul hb.1.continuous).sub hv.continuous).abs).add
        ((continuous_const.mul hp.continuous).sub hw.continuous).abs).div_const _
    let H := η + (l : ℝ) / x
    have hH : 0 ≤ H := by unfold H; positivity
    have h := gpMeanSq_mix hf hg.1 hg.1
      (show 0 ≤ 100 * H by positivity) (show (0 : ℝ) ≤ 0 from le_rfl)
      hU.le hU.le (hgx x hx) (hgx x hx) (by
        intro y hy
        have hpoint := (gpMode_raw_point hdata ha hc h₀ h₁ hδ₀ hδ₁ he
          hx hxT hδ hcase y hy (hg₁ y) (hpt y)).2 d' hd' (hnear y hy)
        have hfn : 0 ≤ f y := by unfold f gpChangeSize; positivity
        rw [abs_of_nonneg hfn, abs_of_nonneg (hg.2.1 y), zero_mul, add_zero]
        unfold f gpChangeSize
        rw [abs_sub_comm (d' * b y) (v y), abs_sub_comm (d' * p y) (w y)]
        exact hpoint)
    have hdiv : (l : ℝ) / x ≤ 2 * ((l : ℝ) / (2 * s)) := by
      have hle := div_le_div_of_nonneg_left hl'.le hs hx
      rw [show 2 * ((l : ℝ) / (2 * s)) = (l : ℝ) / s by
        field_simp
        <;> ring]
      exact hle
    have hHE : H ≤ 2 * E := by
      unfold H E
      linarith
    apply gpMeanSq_mono_bound h (by positivity)
    unfold M
    linarith [mul_le_mul_of_nonneg_right hHE hU.le, mul_pos hU hE]
  have hinner := gpFactor_inner ha hc hη hη' hs
  have hsmall : η ^ 2 ≤ η := by nlinarith
  have hdiv : (l : ℝ) / s = 2 * ((l : ℝ) / (2 * s)) := by
    field_simp
    <;> ring
  have hdiv₀ : 0 ≤ (l : ℝ) / (2 * s) := by positivity
  have hdivq : (l : ℝ) / q ≤ (l : ℝ) / (2 * s) :=
    div_le_div_of_nonneg_left hl'.le hs' hsq.le
  have hsd : s ≤ q := by linarith
  have hsT : 2 * s ≤ T := by linarith
  have hd : 0 < d := Real.exp_pos _
  have hd₁ : d ≤ 1 := (gpFactor_bounds ha hc hη hs' hsT).2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change gpMass s F ≤ M
    have h := hmass s (2 * η) le_rfl hsT (by positivity) (Or.inr rfl)
    have hle : η ^ 2 * gpFactor a c η (2 * s) s + 2 * η + (l : ℝ) / s ≤
        5 * E := by
      unfold E
      linarith [mul_le_mul_of_nonneg_left hinner.1 (sq_nonneg η)]
    unfold M
    exact h.trans (by linarith [mul_le_mul_of_nonneg_left hle hU.le])
  · have h := hchange s (2 * η) 1 le_rfl hsT (by positivity)
      (Or.inr rfl) (by norm_num) (by
        intro y hy
        rw [gpModeWeight_eq a c η hs y hy.1]
        exact hinner.2 _ hy.1 hy.2)
    have heq : gpChangeSize s b v p w =
        gpChangeSize s v (fun y => 1 * b y) w (fun y => 1 * p y) := by
      funext y
      unfold gpChangeSize
      dsimp only
      rw [one_mul, one_mul, abs_sub_comm (b y) (v y), abs_sub_comm (p y) (w y)]
    change gpMeanSq s (gpChangeSize s b v p w) ≤ M ^ 2
    rw [heq]
    exact h
  · change gpMass q F ≤ M
    have h := hmass q 0 hsd hqT.le le_rfl (Or.inl hsq.le)
    have hq₁ := (gpFactor_bounds ha hc hη hs' hsq.le).2.1
    have hle : η ^ 2 * gpFactor a c η (2 * s) q + 0 + (l : ℝ) / q ≤
        5 * E := by
      unfold E
      linarith [mul_le_mul_of_nonneg_left hq₁ (sq_nonneg η)]
    unfold M
    exact h.trans (by linarith [mul_le_mul_of_nonneg_left hle hU.le])
  · apply hchange q 0 d hsd hqT.le le_rfl (Or.inl hsq.le)
    · rw [abs_of_pos hd]
      exact hd₁
    · intro y hy
      have hsy : s ≤ ‖y‖ := hsd.trans hy.1
      have hyT : ‖y‖ ≤ T := hy.2.trans hqT.le
      have h₂ : T ≤ 2 * ‖y‖ := by linarith [hy.1]
      have hs₂ : 2 * s ≤ ‖y‖ := hsq.le.trans hy.1
      have h := gpFactor_near ha hc hη hs' hs₂ hyT h₂
      have h₁' := (gpFactor_bounds ha hc hη hs' hs₂).2.1
      rw [gpModeWeight_eq a c η hs y hsy]
      exact h.trans (by linarith [mul_le_mul_of_nonneg_left h₁' hη.le])
  · intro x hx hx'
    change 2 * s ≤ x at hx
    change x < q at hx'
    have hx₀ : 0 < x := by linarith
    have h := hmass x 0 (by linarith) (by linarith) le_rfl (Or.inl hx)
    rw [add_zero] at h
    have hnn : 0 ≤ η ^ 2 * gpFactor a c η (2 * s) x + (l : ℝ) / x := by
      unfold gpFactor
      positivity
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hnn)

set_option maxHeartbeats 1500000 in
private lemma gpMode_patch (hPDE : ClassicalEllipticPDE) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {l L : ℕ} {r η : ℝ} {B D : GPMatrix} {b b' : GPScalar},
      GPLayerData l L r η B D b b' →
      ∀ (a c : ℝ), a ∈ Set.Icc (7 / 8 : ℝ) (9 / 8) →
        c ∈ Set.Icc (15 / 16 : ℝ) (17 / 16) →
        homMatrix hPDE (l : ℝ) B = a • (1 : Mat 2) →
        (∀ M : Mat 2, M.IsSymm → Matrix.trace M = 0 → matOpNorm M ≤ 1 →
          ∀ t : ℝ, |t| ≤ 1 / 8 →
          matOpNorm (homMatrix hPDE (l : ℝ) (fun z => B z + t • M) -
            (a • 1 + (c * t) • M)) ≤ 64 * t ^ 2) →
        let s := r * (L : ℝ)
        let T := (L : ℝ) / 8
        let d := gpFactor a c η (2 * s) T
        ∃ v p : GPScalar,
          ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ p ∧
          (∀ y : Euc 2, ‖y‖ ≤ s → v y = b y) ∧
          (∀ y : Euc 2, T ≤ ‖y‖ → v y = d * b y) ∧
          (∀ y : Euc 2, ‖y‖ < s → gpError D v p y = 0) ∧
          (∀ y : Euc 2, T ≤ ‖y‖ →
            gpError D v p y = d • (fluxVec D b y - fluxVec B b y)) ∧
          gpMass s (gpError D v p) ≤ C * (η + (l : ℝ) / (2 * s)) ∧
          gpMass (T / 2) (gpError D v p) ≤ C * (η + (l : ℝ) / (2 * s)) ∧
          ∀ x : ℝ, 2 * s ≤ x → x < T / 2 →
            gpMass x (gpPiece x (min (2 * x) (T / 2)) (gpError D v p)) ≤
              C * (η ^ 2 * gpFactor a c η (2 * s) x + (l : ℝ) / x) := by
  obtain ⟨C, hC, hfields⟩ := gpMode_fields hPDE
  obtain ⟨K, hK, hraw⟩ := gpModeRaw_estimates C hC
  obtain ⟨P, hP, havg⟩ := gpPeriodic_avg_exists
  obtain ⟨Q, hQ, hcut⟩ := gpCut_grad_bound
  let U := 16 + 24 * P * C
  let W := K + U
  have hU : 0 < U := by unfold U; positivity
  have hW : 0 < W := add_pos hK hU
  refine ⟨(12 + 2 * Q) * W, by positivity, ?_⟩
  intro l L r η B D b b' hdata a c ha hc hhom htaylor
  obtain ⟨χ, ψ, χ₁, ψ₁, h₀, h₁, he, hf, hpert⟩ :=
    hfields hdata a c hhom htaylor
  obtain ⟨u₀, p₀, hδ₀⟩ := hpert 0
  obtain ⟨u₁, p₁, hδ₁⟩ := hpert (Real.pi / 4)
  obtain ⟨hlo, hclo, hhi, hchi, hmid⟩ :=
    hraw hdata ha hc h₀ h₁ hδ₀ hδ₁ he
  have hdata' := hdata
  obtain ⟨hl, hL, _, hr, hr', _, hη, _, _, hD, _, hb, _⟩ := hdata'
  let s := r * (L : ℝ)
  let T := (L : ℝ) / 8
  let q := T / 2
  let d := gpFactor a c η (2 * s) T
  let E := η + (l : ℝ) / (2 * s)
  let p := gpStream a ψ
  let v := gpModeRaw a c η s b χ χ₁ u₀ u₁
  let w := gpModeRaw a c η s p ψ ψ₁ p₀ p₁
  let bd : GPScalar := fun y => d * b y
  let pd : GPScalar := fun y => d * p y
  let vi := gpSplice s b v
  let wi := gpSplice s p w
  let V := gpSplice q vi bd
  let Z := gpSplice q wi pd
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hs : 0 < s := mul_pos hr hL'
  have hq : 0 < q := by unfold q T; positivity
  have hsq : 2 * s < q := by
    unfold s q T
    nlinarith [mul_lt_mul_of_pos_right hr' hL']
  have hqt : 2 * q = T := by unfold q; ring
  have hd : 0 < d := Real.exp_pos _
  have hd₁ : d ≤ 1 :=
    (gpFactor_bounds ha hc hη (show 0 < 2 * s by positivity)
      (show 2 * s ≤ T by linarith)).2.1
  have hE : 0 < E := by unfold E; positivity
  have hM : 0 ≤ W * E := (mul_pos hW hE).le
  have hKW : K * E ≤ W * E :=
    mul_le_mul_of_nonneg_right (by unfold W; linarith) hE.le
  have hUW : U * η ≤ W * E := by
    have h₁' : η ≤ E := le_add_of_nonneg_right (by positivity)
    exact mul_le_mul (by unfold W; linarith) h₁' hη.le hW.le
  have hp : ContDiff ℝ ∞ p := gpStream_smooth h₀.2.1.1 a
  have hv : ContDiff ℝ ∞ v :=
    gpModeRaw_smooth a c η hs hb.1 h₀.1.1 h₁.1.1 hδ₀.1.1 hδ₁.1.1
  have hw : ContDiff ℝ ∞ w :=
    gpModeRaw_smooth a c η hs hp h₀.2.1.1 h₁.2.1.1 hδ₀.2.1.1 hδ₁.2.1.1
  have hbd : ContDiff ℝ ∞ bd := contDiff_const.mul hb.1
  have hpd : ContDiff ℝ ∞ pd := contDiff_const.mul hp
  have hvi : ContDiff ℝ ∞ vi := (gpSplice_props hs hb.1 hv).1
  have hwi : ContDiff ℝ ∞ wi := (gpSplice_props hs hp hw).1
  have hV : ContDiff ℝ ∞ V := (gpSplice_props hq hvi hbd).1
  have hZ : ContDiff ℝ ∞ Z := (gpSplice_props hq hwi hpd).1
  have hf' : ∀ y, perpGrad p y = fluxVec B b y := hf
  have hbase : ∀ x : ℝ, s ≤ x → gpMass x (gpError D b p) ≤ W * E := by
    intro x hx
    exact (gpMode_base_mass hP hC havg hdata h₀ he hf hx).trans hUW
  have hscaled : gpMass q (gpError D bd pd) ≤ W * E := by
    have he' : gpError D bd pd = fun y => d • gpError D b p y :=
      funext (gpError_scale hb.1 hp d)
    rw [he', gpMass_smul _ _ hd.le]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hd₁).trans
      (hbase q (by linarith))
  have hlo' : gpMass s (gpError D vi wi) ≤ (12 + 2 * Q) * (W * E) :=
    gpMode_splice_mass hD hs hQ hM hb.1 hv hp hw (hcut s hs)
      (hbase s le_rfl) (hlo.trans hKW)
      (gpMeanSq_mono_bound hclo (mul_pos hK hE).le hKW)
  have hhi' : gpMass q (gpError D (gpSplice q v bd) (gpSplice q w pd)) ≤
      (12 + 2 * Q) * (W * E) :=
    gpMode_splice_mass hD hq hQ hM hv hbd hw hpd (hcut q hq)
      (hhi.trans hKW) hscaled
      (gpMeanSq_mono_bound hchi (mul_pos hK hE).le hKW)
  have hlow_eq : ∀ y : Euc 2, ‖y‖ < q →
      gpError D V Z y = gpError D vi wi y := by
    intro y hy
    exact gpError_local (gpSplice_inner hq hvi hbd hy)
      (gpSplice_inner hq hwi hpd hy)
  have hhigh_eq : ∀ y : Euc 2, q ≤ ‖y‖ →
      gpError D V Z y =
        gpError D (gpSplice q v bd) (gpSplice q w pd) y := by
    intro y hy
    have hv' : vi =ᶠ[𝓝 y] v := gpSplice_outer hs b v (hsq.le.trans hy)
    have hw' : wi =ᶠ[𝓝 y] w := gpSplice_outer hs p w (hsq.le.trans hy)
    apply gpError_local
    · filter_upwards [hv'] with z hz
      change gpSplice q vi bd z = gpSplice q v bd z
      unfold gpSplice
      rw [hz]
    · filter_upwards [hw'] with z hz
      change gpSplice q wi pd z = gpSplice q w pd z
      unfold gpSplice
      rw [hz]
  refine ⟨V, Z, hV, hZ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    change ‖y‖ ≤ s at hy
    change gpSplice q vi bd y = b y
    rw [(gpSplice_props hq hvi hbd).2.1 y (by linarith)]
    exact (gpSplice_props hs hb.1 hv).2.1 y hy
  · intro y hy
    change T ≤ ‖y‖ at hy
    exact (gpSplice_props hq hvi hbd).2.2 y (hqt.le.trans hy)
  · intro y hy
    change ‖y‖ < s at hy
    rw [hlow_eq y (by linarith)]
    have hi : gpError D vi wi y = gpError D b p y :=
      gpError_local (gpSplice_inner hs hb.1 hv hy)
        (gpSplice_inner hs hp hw hy)
    rw [hi]
    unfold gpError
    rw [hf']
    unfold fluxVec
    rw [gpMode_core_eq hdata y hy, sub_self]
  · intro y hy
    change T ≤ ‖y‖ at hy
    have hi : gpError D V Z y = gpError D bd pd y :=
      gpError_local (gpSplice_outer hq vi bd (hqt.le.trans hy))
        (gpSplice_outer hq wi pd (hqt.le.trans hy))
    rw [hi]
    change gpError D (fun z => d * b z) (fun z => d * p z) y =
      d • (fluxVec D b y - fluxVec B b y)
    rw [gpError_scale hb.1 hp]
    unfold gpError
    rw [hf']
  · change gpMass s (gpError D V Z) ≤ (12 + 2 * Q) * W * E
    rw [gpMass_on_annulus (G := gpError D vi wi)
      (fun y hy => hlow_eq y (hy.2.trans_lt hsq)), mul_assoc]
    exact hlo'
  · change gpMass q (gpError D V Z) ≤ (12 + 2 * Q) * W * E
    rw [gpMass_on_annulus
      (G := gpError D (gpSplice q v bd) (gpSplice q w pd))
      (fun y hy => hhigh_eq y hy.1), mul_assoc]
    exact hhi'
  · intro x hx hx'
    change 2 * s ≤ x at hx
    change x < q at hx'
    have hx₀ : 0 < x := by linarith
    have he' : gpPiece x (min (2 * x) q) (gpError D V Z) =
        gpPiece x (min (2 * x) q) (gpError D v w) := by
      apply gpPiece_on_region
      intro y hy hy'
      rw [hlow_eq y (hy'.trans_le (min_le_right _ _))]
      exact gpError_local (gpSplice_outer hs b v (hx.trans hy))
        (gpSplice_outer hs p w (hx.trans hy))
    let m := η ^ 2 * gpFactor a c η (2 * s) x + (l : ℝ) / x
    have hm : 0 ≤ m := by unfold m gpFactor; positivity
    have hconst : K ≤ (12 + 2 * Q) * W := by
      have hkw : K ≤ W := by unfold W; linarith
      linarith [mul_pos hQ hW]
    change gpMass x (gpPiece x (min (2 * x) q) (gpError D V Z)) ≤
      (12 + 2 * Q) * W * m
    rw [he']
    exact (gpPiece_mass_le (min_le_left _ _) (gpError_cont hD.1 hv hw)).trans
      ((hmid x hx hx').trans (mul_le_mul_of_nonneg_right hconst hm))

private lemma gpMode_local (hPDE : ClassicalEllipticPDE) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {l L : ℕ} {r η : ℝ} {B D : GPMatrix} {b b' : GPScalar},
      GPLayerData l L r η B D b b' →
      ∀ (a c : ℝ), a ∈ Set.Icc (7 / 8 : ℝ) (9 / 8) →
        c ∈ Set.Icc (15 / 16 : ℝ) (17 / 16) →
        homMatrix hPDE (l : ℝ) B = a • (1 : Mat 2) →
        (∀ M : Mat 2, M.IsSymm → Matrix.trace M = 0 → matOpNorm M ≤ 1 →
          ∀ t : ℝ, |t| ≤ 1 / 8 →
          matOpNorm (homMatrix hPDE (l : ℝ) (fun z => B z + t • M) -
            (a • 1 + (c * t) • M)) ≤ 64 * t ^ 2) →
        ∀ R : ℝ, 2 * ((L : ℝ) / 8) ≤ R →
          let s := r * (L : ℝ)
          let T := (L : ℝ) / 8
          let d := gpFactor a c η (2 * s) T
          ∃ (v : GPScalar) (P : ℝ → GPScalar → ℝ),
            ContDiff ℝ ∞ v ∧
            (∀ y : Euc 2, ‖y‖ ≤ s → v y = b y) ∧
            (∀ y : Euc 2, T ≤ ‖y‖ → v y = d * b y) ∧
            GPResidual s R (C * (η + (l : ℝ) / (2 * s)))
              (fun φ => gpWork R D v φ - d * gpTail R T B D b φ -
                (P T φ - P (2 * s) φ)) ∧
            ∀ x : ℝ, 2 * s ≤ x → x < T →
              GPResidual x R
                (C * (η ^ 2 * gpFactor a c η (2 * s) x + (l : ℝ) / x))
                (fun φ => P (min (2 * x) T) φ - P x φ) := by
  obtain ⟨C, hC, hpatch⟩ := gpMode_patch hPDE
  refine ⟨2 * C, by positivity, ?_⟩
  intro l L r η B D b b' hdata a c ha hc hhom htaylor R hR
  obtain ⟨v, p, hv, hp, hvi, hvo, hzero, htail, hlo, hhi, hmid⟩ :=
    hpatch hdata a c ha hc hhom htaylor
  obtain ⟨hl, hL, _, hr, hr', _, hη, _, _, hD, _⟩ := hdata
  let s := r * (L : ℝ)
  let T := (L : ℝ) / 8
  let d := gpFactor a c η (2 * s) T
  let F := gpError D v p
  let P : ℝ → GPScalar → ℝ := fun x => gpPair (min x (T / 2)) F
  let E := η + (l : ℝ) / (2 * s)
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hs : 0 < s := mul_pos hr hL'
  have hT : 0 < T := by unfold T; positivity
  have hsT : 2 * s < T / 2 := by
    unfold s T
    nlinarith [mul_lt_mul_of_pos_right hr' hL']
  change 2 * T ≤ R at hR
  have hR' : 0 < R := by linarith
  have hF : Continuous F := gpError_cont hD.1 hv hp
  have h₁ : GPResidual s R (C * E)
      (fun φ => gpPair (2 * s) F φ - gpPair s F φ) :=
    gpResidual_shell hs.le (by linarith) hF hlo
  have h₂ : GPResidual (T / 2) R (C * E)
      (fun φ => gpPair T F φ - gpPair (T / 2) F φ) := by
    have h := gpResidual_shell (show 0 ≤ T / 2 by linarith)
      (show 2 * (T / 2) ≤ R by linarith) hF hhi
    rw [show 2 * (T / 2) = T by ring] at h
    exact h
  have hwork : ∀ φ, GPTest R φ →
      gpWork R D v φ - d * gpTail R T B D b φ = gpPair T F φ := by
    intro φ hφ
    have hfull : gpPair R F φ = gpWork R D v φ :=
      gpPair_error hR' hD.1 hv hp hφ
    have he : gpPair R F φ - gpPair T F φ = d * gpTail R T B D b φ := by
      rw [gpPair_diff hF hφ.1 (show T ≤ R by linarith)]
      unfold gpTail
      rw [← integral_const_mul]
      apply setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball)
      intro y hy
      have hy' : T ≤ ‖y‖ := by simpa [Metric.mem_ball] using hy.2
      change inner ℝ (gpError D v p y) (gradVec φ y) =
        d * inner ℝ (fluxVec D b y - fluxVec B b y) (gradVec φ y)
      rw [htail y hy', real_inner_smul_left]
    linarith
  refine ⟨v, P, hv, hvi, hvo, ?_, ?_⟩
  · refine gpResidual_combine h₁ h₂ (show s ≤ T / 2 by linarith)
      (show (0 : ℝ) ≤ 1 by norm_num) ?_ ?_
    · intro φ hφ
      change gpWork R D v φ - d * gpTail R T B D b φ -
          (P T φ - P (2 * s) φ) =
        gpPair (2 * s) F φ - gpPair s F φ +
          1 * (gpPair T F φ - gpPair (T / 2) F φ)
      rw [hwork φ hφ]
      unfold P
      rw [min_eq_right (show T / 2 ≤ T by linarith), min_eq_left hsT.le,
        gpPair_zero (F := F) (R := s) hzero φ]
      ring
    · change C * E + 1 * (C * E) ≤ 2 * C * E
      linarith
  · intro x hsx hxt
    change 2 * s ≤ x at hsx
    change x < T at hxt
    have hx : 0 < x := by linarith
    let M := η ^ 2 * gpFactor a c η (2 * s) x + (l : ℝ) / x
    have hM : 0 ≤ M := by
      unfold M gpFactor
      positivity
    change GPResidual x R (2 * C * M)
      (fun φ => P (min (2 * x) T) φ - P x φ)
    by_cases h : x < T / 2
    · have hr' : GPResidual x R (C * M)
          (fun φ => gpPair (min (2 * x) (T / 2)) F φ - gpPair x F φ) :=
        gpResidual_piece (le_min (by linarith) h.le) (min_le_left _ _)
          (by linarith) hF (hmid x hsx h)
      refine gpResidual_congr hr' ?_ ?_
      · intro φ _
        unfold P
        rw [min_assoc, min_eq_right (show T / 2 ≤ T by linarith),
          min_eq_left h.le]
      · linarith [mul_nonneg hC.le hM]
    · apply gpResidual_zero _ (by positivity)
      intro φ _
      have h₁ : T / 2 ≤ x := le_of_not_gt h
      have h₂ : T / 2 ≤ min (2 * x) T := le_min (by linarith) (by linarith)
      unfold P
      rw [min_eq_right h₂, min_eq_right h₁, sub_self]

private lemma gpMode_layer (hPDE : ClassicalEllipticPDE) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {l L : ℕ} {r η : ℝ} {B D : GPMatrix} {b b' : GPScalar},
      GPLayerData l L r η B D b b' →
      ∀ (a c : ℝ), a ∈ Set.Icc (7 / 8 : ℝ) (9 / 8) →
        c ∈ Set.Icc (15 / 16 : ℝ) (17 / 16) →
        homMatrix hPDE (l : ℝ) B = a • (1 : Mat 2) →
        (∀ M : Mat 2, M.IsSymm → Matrix.trace M = 0 → matOpNorm M ≤ 1 →
          ∀ t : ℝ, |t| ≤ 1 / 8 →
          matOpNorm (homMatrix hPDE (l : ℝ) (fun z => B z + t • M) -
            (a • 1 + (c * t) • M)) ≤ 64 * t ^ 2) →
        ∀ R : ℝ, 2 * ((L : ℝ) / 8) ≤ R →
          let s := r * (L : ℝ)
          let T := (L : ℝ) / 8
          let d := gpFactor a c η (2 * s) T
          ∃ v : GPScalar, ContDiff ℝ ∞ v ∧
            (∀ y : Euc 2, ‖y‖ ≤ s → v y = b y) ∧
            (∀ y : Euc 2, T ≤ ‖y‖ → v y = d * b y) ∧
            GPResidual s R (C * (η + (l : ℝ) / (2 * s)))
              (fun φ => gpWork R D v φ - d * gpTail R T B D b φ) := by
  obtain ⟨C, hC, hlocal⟩ := gpMode_local hPDE
  refine ⟨9 * C, by positivity, ?_⟩
  intro l L r η B D b b' hdata a c ha hc hhom htaylor R hR
  obtain ⟨v, P, hv, hvi, hvo, hcollar, hmain⟩ :=
    hlocal hdata a c ha hc hhom htaylor R hR
  obtain ⟨hl, hL, _, hr, hr', _, hη, hη', _⟩ := hdata
  let s := r * (L : ℝ)
  let T := (L : ℝ) / 8
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hs : 0 < s := mul_pos hr hL'
  have hsT : 2 * s < T := by
    unfold s T
    nlinarith [mul_lt_mul_of_pos_right hr' hL']
  have hres := gpResidual_dyadic ha hc hη hη'
    (show 0 < 2 * s by positivity) hsT hC
    (show 0 ≤ (l : ℝ) by positivity) P hmain
  refine ⟨v, hv, hvi, hvo, ?_⟩
  refine gpResidual_combine hcollar hres (show s ≤ 2 * s by linarith)
    (show (0 : ℝ) ≤ 1 by norm_num) ?_ ?_
  · intro φ _
    ring
  · have he : 0 ≤ (l : ℝ) / (2 * s) := by positivity
    change C * (η + (l : ℝ) / (2 * s)) +
      1 * (C * (8 * η + 2 * ((l : ℝ) / (2 * s)))) ≤
      9 * C * (η + (l : ℝ) / (2 * s))
    linarith [mul_nonneg hC.le he]

private def GPTransfer (A : GPMatrix) (b b' : GPScalar)
    (s T R E H C : ℝ) (last : Prop) [Decidable last] : Prop :=
  ∃ (d : ℝ) (v : GPScalar),
    0 < d ∧ d ≤ 1 ∧ d * Real.exp ((1 / 2 : ℝ) * H) ≤ 1 ∧
    ContDiff ℝ ∞ v ∧
    (∀ y : Euc 2, ‖y‖ ≤ s → v y = b y) ∧
    (¬last → ∀ y : Euc 2, T ≤ ‖y‖ → v y = d * b' y) ∧
    (last → ∀ y ∈ Metric.sphere (0 : Euc 2) R, v y = d * y 0) ∧
    GPResidual s R (C * E + if last then C * d else 0) (gpWork R A v)

private lemma gpSingle_scale (hPDE : ClassicalEllipticPDE) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {l L : ℕ} {r η : ℝ} {B D : GPMatrix} {b b' : GPScalar},
      GPLayerData l L r η B D b b' →
      ∀ (R : ℝ) (last : Prop) [Decidable last],
        (last → R = 2 * ((L : ℝ) / 8)) →
        (¬last → 2 * (L : ℝ) ≤ R) →
        GPTransfer D b b' (r * (L : ℝ)) (2 * (L : ℝ)) R
          (η + (l : ℝ) / (2 * (r * (L : ℝ))))
          (η * Real.log (((L : ℝ) / 8) / (2 * (r * (L : ℝ))))) C last := by
  obtain ⟨Cm, hCm, hm⟩ := gpMode_layer hPDE
  obtain ⟨Ct, hCt, ht⟩ := gpOuter_layer hPDE
  obtain ⟨_, _, hhom⟩ := hom_perturbation_D6 hPDE
  refine ⟨Cm + Ct, add_pos hCm hCt, ?_⟩
  intro l L r η B D b b' hdata R last inst hlast hmore
  have hdata' := hdata
  obtain ⟨hl, hL, _, hr, hr', _, hη, _, hB, hD, _, hb, _⟩ := hdata'
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  let s := r * (L : ℝ)
  let T := (L : ℝ) / 8
  have hs : 0 < s := mul_pos hr hL'
  have hsT : 2 * s < T := by
    unfold s T
    nlinarith [mul_lt_mul_of_pos_right hr' hL']
  have hTR : 2 * T ≤ R := by
    by_cases h : last
    · exact (hlast h).ge
    · unfold T
      linarith [hmore h]
  obtain ⟨a, c, ha, hc, hhomB, htaylor, _⟩ :=
    hhom (l : ℝ) hl' B hB.1 hB.2.2.1 hB.2.2.2.1 hB.2.1
      (1 / 8) (by norm_num) le_rfl hB.2.2.2.2.1
  have ha' : a ∈ Set.Icc (7 / 8 : ℝ) (9 / 8) := by
    constructor <;> linarith [ha.1, ha.2]
  have hc' : c ∈ Set.Icc (15 / 16 : ℝ) (17 / 16) := by
    constructor <;> linarith [hc.1, hc.2]
  let d := gpFactor a c η (2 * s) T
  obtain ⟨hd, hd1, hdexp⟩ :=
    gpFactor_bounds ha' hc' hη (show 0 < 2 * s by positivity) hsT.le
  obtain ⟨u, hu, hui, huo, hresu⟩ :=
    hm hdata a c ha' hc' hhomB htaylor R hTR
  obtain ⟨v, hv, hvi, hvo, hvb, hresv⟩ :=
    ht hdata R last hlast hmore
  refine ⟨d, gpJoin u v b d, hd, hd1, hdexp, gpJoin_smooth d hu hv hb.1,
    ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hyt : ‖y‖ ≤ T := by
      change ‖y‖ ≤ s at hy
      linarith
    unfold gpJoin
    rw [hui y hy, hvi y hyt]
    ring
  · intro hn y hy
    have hyt : T ≤ ‖y‖ := by
      unfold T
      linarith
    unfold gpJoin
    rw [huo y hyt, hvo hn y hy]
    change d * b y + d * (b' y - b y) = d * b' y
    ring
  · intro h y hy
    have hnorm : ‖y‖ = R := by simpa [Metric.mem_sphere] using hy
    have hyt : T ≤ ‖y‖ := by linarith
    unfold gpJoin
    rw [huo y hyt, hvb h y hy]
    change d * b y + d * (y 0 - b y) = d * y 0
    ring
  · refine gpResidual_combine hresu hresv (show s ≤ T by linarith) hd.le ?_ ?_
    · intro φ hφ
      rw [gpWork_join hD.1 hD.1 hu hv hb.1 hφ.1 (fun _ => Or.inl rfl)]
      change gpWork R D u φ + d * (gpWork R D v φ - gpWork R D b φ) =
        gpWork R D u φ - d * gpTail R T B D b φ +
          d * (gpWork R D v φ - gpWork R D b φ + gpTail R T B D b φ)
      ring
    · have he : 0 ≤ (l : ℝ) / (2 * s) := by positivity
      have hde : d * (Ct * η) ≤ Ct * η :=
        mul_le_of_le_one_left (mul_nonneg hCt.le hη.le) hd1
      have hce := mul_nonneg hCt.le he
      have hdm := mul_nonneg hCm.le hd.le
      change Cm * (η + (l : ℝ) / (2 * s)) +
          d * (Ct * (η + if last then 1 else 0)) ≤
        (Cm + Ct) * (η + (l : ℝ) / (2 * s)) +
          if last then (Cm + Ct) * d else 0
      by_cases h : last
      · rw [if_pos h, if_pos h]
        linarith
      · rw [if_neg h, if_neg h]
        linarith

private lemma gpIcc_succ {j k : ℕ} (h : j ≤ k + 1) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc j (k + 1), f i) =
      (∑ i ∈ Finset.Icc j k, f i) + f (k + 1) := by
  have he : Finset.Icc j (k + 1) = insert (k + 1) (Finset.Icc j k) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [he, Finset.sum_insert (by simp), add_comm]

private lemma gpIterate_ordered
    (A : ℕ → GPMatrix) (b : ℕ → GPScalar)
    (s T E H : ℕ → ℝ) (R C : ℝ) (j₀ J : ℕ)
    (hj₀ : 1 ≤ j₀) (hjJ : j₀ ≤ J) (hC : 0 < C)
    (hA : ∀ i, IsSmoothMat (A i))
    (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hzero : ∀ i φ, GPTest R φ → gpWork R (A i) (b i) φ = 0)
    (hE : ∀ i, 1 ≤ i → 0 ≤ E i)
    (hs : ∀ i, j₀ ≤ i → i ≤ J → s j₀ ≤ s i)
    (hT : Monotone T)
    (hnest : ∀ k, j₀ ≤ k + 1 → k + 1 ≤ J → T k < s (k + 1))
    (hmatch : ∀ k, j₀ ≤ k + 1 → k + 1 ≤ J →
      ∀ y : Euc 2, ‖y‖ ≤ T k → A (k + 1) y = A k y)
    (hR : ∀ k, j₀ ≤ k + 1 → k + 1 ≤ J → s (k + 1) ≤ R)
    (hstep : ∀ k, j₀ ≤ k + 1 → k + 1 ≤ J →
      GPTransfer (A (k + 1)) (b k) (b (k + 1)) (s (k + 1)) (T (k + 1))
        R (E (k + 1)) (H (k + 1)) C (k + 1 = J)) :
    ∃ (γ : ℝ) (u : GPScalar),
      0 < γ ∧
      γ * Real.exp ((1 / 2 : ℝ) * ∑ i ∈ Finset.Icc j₀ J, H i) ≤ 1 ∧
      ContDiff ℝ ∞ u ∧
      (∀ y : Euc 2, ‖y‖ < s j₀ → u y = b (j₀ - 1) y) ∧
      (∀ y ∈ Metric.sphere (0 : Euc 2) R, u y = γ * y 0) ∧
      GPResidual (s j₀) R
        (C * (∑ i ∈ Finset.Icc j₀ J, E i) + C * γ) (gpWork R (A J) u) := by
  let Inv : ℕ → Prop := fun i =>
    ∃ (γ : ℝ) (u : GPScalar),
      0 < γ ∧ γ ≤ 1 ∧
      γ * Real.exp ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc j₀ i, H k) ≤ 1 ∧
      ContDiff ℝ ∞ u ∧
      (∀ y : Euc 2, ‖y‖ < s j₀ → u y = b (j₀ - 1) y) ∧
      (i < J → ∀ y : Euc 2, T i ≤ ‖y‖ → u y = γ * b i y) ∧
      (i = J → ∀ y ∈ Metric.sphere (0 : Euc 2) R, u y = γ * y 0) ∧
      GPResidual (s j₀) R
        (C * (∑ k ∈ Finset.Icc j₀ i, E k) + if i = J then C * γ else 0)
        (gpWork R (A i) u)
  have hi : ∀ i, j₀ - 1 ≤ i → i ≤ J → Inv i := by
    intro i hji
    induction i, hji using Nat.le_induction with
    | base =>
      intro _
      have hne : j₀ - 1 ≠ J := by omega
      have he : Finset.Icc j₀ (j₀ - 1) = ∅ :=
        Finset.Icc_eq_empty_of_lt (by omega)
      refine ⟨1, b (j₀ - 1), zero_lt_one, le_rfl, ?_, hb _, ?_, ?_, ?_, ?_⟩
      · simp [he]
      · intro y _
        rfl
      · intro _ y _
        simp
      · intro h
        exact (hne h).elim
      · exact gpResidual_zero (hzero _) (by simp [he, hne])
    | succ k hk ih =>
      intro hkJ
      have hjk : j₀ ≤ k + 1 := by omega
      have hklt : k < J := by omega
      obtain ⟨γ, u, hγ, hγ1, hγe, hu, hui, huo, _, hres⟩ := ih hklt.le
      obtain ⟨d, v, hd, hd1, hde, hv, hvi, hvo, hvb, hres'⟩ :=
        hstep k hjk hkJ
      have hout := huo hklt
      have hsk := hs (k + 1) hjk hkJ
      have htk := hnest k hjk hkJ
      have hgr : ∀ y : Euc 2,
          A (k + 1) y = A k y ∨ gradVec u y = γ • gradVec (b k) y := by
        intro y
        rcases le_or_gt ‖y‖ (T k) with hy | hy
        · exact Or.inl (hmatch k hjk hkJ y hy)
        · right
          apply gpGrad_smul_of_eventuallyEq (hb k)
          filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hy] with z hz
          exact hout z (le_of_lt hz)
      refine ⟨γ * d, gpJoin u v (b k) γ, mul_pos hγ hd,
        mul_le_one₀ hγ1 hd.le hd1, ?_, gpJoin_smooth γ hu hv (hb k),
        ?_, ?_, ?_, ?_⟩
      · rw [gpIcc_succ hjk H, mul_add, Real.exp_add]
        calc
          γ * d * (Real.exp ((1 / 2 : ℝ) * ∑ i ∈ Finset.Icc j₀ k, H i) *
              Real.exp ((1 / 2 : ℝ) * H (k + 1))) =
              (γ * Real.exp ((1 / 2 : ℝ) * ∑ i ∈ Finset.Icc j₀ k, H i)) *
              (d * Real.exp ((1 / 2 : ℝ) * H (k + 1))) := by ring
          _ ≤ 1 := mul_le_one₀ hγe (by positivity) hde
      · intro y hy
        unfold gpJoin
        rw [hui y hy, hvi y (hy.le.trans hsk)]
        ring
      · intro hlt y hy
        have hle : T k ≤ ‖y‖ := (hT (Nat.le_succ k)).trans hy
        unfold gpJoin
        rw [hout y hle, hvo (by omega) y hy]
        ring
      · intro he y hy
        have hyn : ‖y‖ = R := by simpa [Metric.mem_sphere] using hy
        have hle : T k ≤ ‖y‖ := by linarith [hR k hjk hkJ]
        unfold gpJoin
        rw [hout y hle, hvb he y hy]
        ring
      · refine gpResidual_combine hres hres' hsk hγ.le ?_ ?_
        · intro φ hφ
          rw [gpWork_join (hA _) (hA _) hu hv (hb k) hφ.1 hgr,
            hzero k φ hφ, sub_zero]
        · rw [if_neg hklt.ne, gpIcc_succ hjk E]
          have he := hE (k + 1) (by omega)
          have hce := mul_nonneg hC.le he
          have hge := mul_le_of_le_one_left hce hγ1
          by_cases h : k + 1 = J
          · rw [if_pos h, if_pos h]
            linarith
          · rw [if_neg h, if_neg h]
            linarith
  obtain ⟨γ, u, hγ, _, he, hu, hui, _, hub, hres⟩ := hi J (by omega) le_rfl
  refine ⟨γ, u, hγ, he, hu, hui, hub rfl, ?_⟩
  rw [if_pos (show J = J from rfl)] at hres
  exact hres

private lemma gpScale_separation {w : ℝ → ℝ} {K₀ : ℕ}
    (S : DyadicScales w K₀) (j : ℕ) (hj : 1 ≤ j) :
    S.r_j j < 1 / 64 ∧
    16 * (S.L (j - 1) : ℝ) ≤ S.r_j j * (S.L j : ℝ) := by
  obtain ⟨hr, hr'⟩ := S.r_j_bounds j hj
  have hsmall : S.r_j j < 1 / 64 := by
    apply hr'.trans
    norm_num
  have hratio := S.eps_j_eq_ratio j hj
  have he : S.eps_j j < 1 / 32 := by linarith [hratio.2]
  have hpos : 0 < S.R_minus j := by
    linarith [(S.nesting j hj).2.2.1]
  rw [hratio.1] at he
  have hl := (div_lt_iff₀ hpos).mp he
  exact ⟨hsmall, by linarith [(S.nesting j hj).2.1]⟩

private lemma gpScale_Lmono {w : ℝ → ℝ} {K₀ : ℕ}
    (S : DyadicScales w K₀) : Monotone S.L := by
  apply monotone_nat_of_le_succ
  intro i
  apply Nat.le_of_dvd (S.hL_pos (i + 1))
  simpa using S.hL_dvd (i + 1) (by omega)

private lemma gpScale_inner_mono {w : ℝ → ℝ} {K₀ : ℕ}
    (S : DyadicScales w K₀) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    S.r_j i * (S.L i : ℝ) ≤ S.r_j j * (S.L j : ℝ) := by
  rcases hij.eq_or_lt with h | h
  · subst j
    exact le_rfl
  · have hL : (S.L i : ℝ) ≤ (S.L (j - 1) : ℝ) := by
      exact_mod_cast gpScale_Lmono S (show i ≤ j - 1 by omega)
    have hn := S.nesting i hi
    have hn' := (S.nesting j (by omega)).1
    obtain ⟨_, h₁, h₂, h₃, h₄, h₅, h₆, h₇, _⟩ := hn
    linarith

private lemma gpScale_eta_le {w : ℝ → ℝ} {K₀ : ℕ}
    (S : DyadicScales w K₀) {c : ℝ} (hc : 0 ≤ c)
    (j : ℕ) (hj : 1 ≤ j) :
    c * (2 : ℝ) ^ (-(S.k j : ℤ)) ≤ c * (2 : ℝ) ^ (-(S.k 1 : ℤ)) := by
  have hk : S.k 1 ≤ S.k j := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact ih.trans (S.hk_mono i hi).le
  apply mul_le_mul_of_nonneg_left _ hc
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

private lemma gpTrunc_succ (η r L : ℕ → ℝ) (k : ℕ) (y : Euc 2) :
    limitPeriodicTrunc η r L (k + 1) y =
      limitPeriodicTrunc η r L k y +
        η (k + 1) • hexBump (r (k + 1)) ((L (k + 1))⁻¹ • y) := by
  have he : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold limitPeriodicTrunc
  rw [he, Finset.sum_insert (by simp)]
  abel

private lemma gpMedium_of_bounds {L : ℕ} {A : GPMatrix} {δ : ℝ}
    (hδ : δ < 1 / 4)
    (h : IsSmoothMat A ∧ (∀ y, (A y).IsSymm) ∧
      IsHexPeriodic (L : ℝ) A ∧ IsD6Invariant A ∧
      (∀ y, matOpNorm (A y - 1) ≤ δ / 8) ∧
      IsSymmElliptic A (1 - δ) (1 + δ)) :
    GPMedium L A := by
  obtain ⟨hs, hsym, hp, hd, hn, he⟩ := h
  refine ⟨hs, hsym, hp, hd, ?_, hsym, ?_⟩
  · intro y
    linarith [hn y]
  · intro y ξ
    obtain ⟨hlo, hhi⟩ := he.2 y ξ
    have hsq := sq_nonneg ‖ξ‖
    constructor
    · exact (mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 1 - δ)
        hsq).trans hlo
    · exact hhi.trans (mul_le_mul_of_nonneg_right (by linarith : 1 + δ ≤ 2) hsq)

/-- **Lemma 4.3 (`lem:profile`)**: For any dyadic scales `S` (with `η₁ ≤ η_*`) and any
`1 ≤ j₀ ≤ J`, constructs the explicitly glued smooth two-scale approximation `w_tilde`
on `B_{2 R_J^+}(0)` and its finite dyadic divergence-form residual decomposition `F = ∑_m F_m`
satisfying the core lower bound and summable dyadic bound (4.8). -/
theorem glued_profile_residual (hPDE : ClassicalEllipticPDE) :
    ∃ (η_star C₃ : ℝ), 0 < η_star ∧ η_star < 1 / 8 ∧ 0 < C₃ ∧
    ∀ {w : ℝ → ℝ} (hw_anti : AntitoneOn w (Set.Ici 1))
      {K₀ : ℕ} (S : DyadicScales w K₀)
      {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4),
      let c₀ : ℝ := min (1 / 4 : ℝ) (δ / 4)
      let η : ℕ → ℝ := fun j => c₀ * (2 : ℝ) ^ (-(S.k j : ℤ))
      let Lr : ℕ → ℝ := fun j => (S.L j : ℝ)
      let A := limitPeriodicField η S.r_j Lr
      η 1 ≤ η_star →
      ∀ (j₀ J : ℕ), 1 ≤ j₀ → j₀ ≤ J →
        ∃ (γ_top : ℝ) (w_tilde : Euc 2 → ℝ)
          (N : ℕ) (ρ : Fin N → ℝ) (F : Fin N → Euc 2 → Euc 2),
          0 < γ_top ∧
          1 / γ_top ≥ Real.exp ((1 / 2 : ℝ) *
            ∑ j ∈ Finset.Icc j₀ J, η j * Real.log (S.R_plus j / S.R_minus j)) ∧
          ContDiffOn ℝ ∞ w_tilde (Metric.closedBall (0 : Euc 2) (2 * S.R_plus J)) ∧
          (∀ y ∈ Metric.sphere (0 : Euc 2) (2 * S.R_plus J), w_tilde y = γ_top * y 0) ∧
          (3 / 4 : ℝ) ≤ ballL2GradAvg (S.r_j j₀ * Lr j₀) w_tilde ∧
          (∀ m : Fin N, S.r_j j₀ * Lr j₀ ≤ ρ m ∧ 2 * ρ m ≤ 2 * S.R_plus J) ∧
          (∀ m : Fin N, AEStronglyMeasurable (F m)
            (volume.restrict (closedAnnulus (ρ m) (2 * ρ m)))) ∧
          (∀ m : Fin N, IntegrableOn (fun y => ‖F m y‖ ^ 2)
            (closedAnnulus (ρ m) (2 * ρ m)) volume) ∧
          (∀ m : Fin N, ∀ y : Euc 2, y ∉ closedAnnulus (ρ m) (2 * ρ m) → F m y = 0) ∧
          (∀ φ : Euc 2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ Metric.ball (0 : Euc 2) (2 * S.R_plus J) →
            (∫ y in Metric.ball (0 : Euc 2) (2 * S.R_plus J),
              inner ℝ (fluxVec A w_tilde y) (gradVec φ y)) =
              ∑ m : Fin N, ∫ y in closedAnnulus (ρ m) (2 * ρ m),
                inner ℝ (F m y) (gradVec φ y)) ∧
          (∑ m : Fin N,
            Real.sqrt ((volume (closedAnnulus (ρ m) (2 * ρ m))).toReal⁻¹ *
              (∫ y in closedAnnulus (ρ m) (2 * ρ m), ‖F m y‖ ^ 2))) ≤
            C₃ * (∑ j ∈ Finset.Icc j₀ J, (η j + S.eps_j j)) + C₃ * γ_top := by
  obtain ⟨C, hC, hscale⟩ := gpSingle_scale hPDE
  refine ⟨1 / 16, C, by norm_num, by norm_num, hC, ?_⟩
  intro w hw K₀ S δ hδ0 hδ1
  let c₀ : ℝ := min (1 / 4 : ℝ) (δ / 4)
  let η : ℕ → ℝ := fun j => c₀ * (2 : ℝ) ^ (-(S.k j : ℤ))
  let Lr : ℕ → ℝ := fun j => (S.L j : ℝ)
  let A := limitPeriodicField η S.r_j Lr
  let B := limitPeriodicTrunc η S.r_j Lr
  let s : ℕ → ℝ := fun j => S.r_j j * Lr j
  let T : ℕ → ℝ := fun j => 2 * Lr j
  let E : ℕ → ℝ := fun j => η j + S.eps_j j
  let H : ℕ → ℝ := fun j => η j * Real.log (S.R_plus j / S.R_minus j)
  dsimp only
  intro hη1 j₀ J hj₀ hjJ
  change η 1 ≤ 1 / 16 at hη1
  let R := 2 * S.R_plus J
  have hJ : 1 ≤ J := hj₀.trans hjJ
  have hc₀ : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hη : ∀ j, 0 < η j := by
    intro j
    exact mul_pos hc₀ (by positivity)
  have hL : ∀ j, 0 < Lr j := by
    intro j
    unfold Lr
    exact_mod_cast S.hL_pos j
  have hR : 0 < R := by
    unfold R DyadicScales.R_plus
    have h := S.hL_pos J
    positivity
  obtain ⟨htr, _, _, _, _, _, _, hloc, _⟩ :=
    dyadic_limitPeriodic_props hw S hδ0 hδ1
  have hmedium : ∀ i, GPMedium (S.L i) (B i) := by
    intro i
    exact gpMedium_of_bounds hδ1 (htr i)
  have hcells : ∀ i, ∃ b, GPCell (Lr i) (B i) b := by
    intro i
    have h := hmedium i
    exact gpCell_exists hPDE (hL i) h.1 h.2.2.1 h.2.2.2.2.2
  choose b hb using hcells
  have hzero : ∀ i φ, GPTest R φ → gpWork R (B i) (b i) φ = 0 :=
    fun i => gpCell_work hR (hmedium i).1 (hb i)
  have hE : ∀ i, 1 ≤ i → 0 ≤ E i := by
    intro i _
    exact add_nonneg (hη i).le (Real.sqrt_nonneg _)
  have hsm : ∀ i, j₀ ≤ i → i ≤ J → s j₀ ≤ s i :=
    fun _ hi _ => gpScale_inner_mono S hj₀ hi
  have hn : ∀ k, j₀ ≤ k + 1 → k + 1 ≤ J → T k < s (k + 1) := by
    intro k _ _
    have h := (S.nesting (k + 1) (by omega)).1
    simpa [T, s, Lr] using h
  have hloc' : ∀ i y, ‖y‖ < s (i + 1) → A y = B i y := hloc
  have hmatch : ∀ k, j₀ ≤ k + 1 → k + 1 ≤ J →
      ∀ y : Euc 2, ‖y‖ ≤ T k → B (k + 1) y = B k y := by
    intro k hk hkJ y hy
    have hy' := hy.trans_lt (hn k hk hkJ)
    have hy'' : ‖y‖ < s (k + 1 + 1) :=
      hy'.trans_le (gpScale_inner_mono S (by omega) (by omega))
    exact (hloc' (k + 1) y hy'').symm.trans (hloc' k y hy')
  have hsR : ∀ k, j₀ ≤ k + 1 → k + 1 ≤ J → s (k + 1) ≤ R := by
    intro k _ hkJ
    have hle : s (k + 1) ≤ s J := gpScale_inner_mono S (by omega) hkJ
    apply hle.trans
    obtain ⟨_, h₁, h₂, h₃, h₄, h₅, _⟩ := S.nesting J hJ
    change S.r_j J * (S.L J : ℝ) ≤ 2 * S.R_plus J
    linarith
  have hstep : ∀ k, j₀ ≤ k + 1 → k + 1 ≤ J →
      GPTransfer (B (k + 1)) (b k) (b (k + 1)) (s (k + 1)) (T (k + 1))
        R (E (k + 1)) (H (k + 1)) C (k + 1 = J) := by
    intro k hk hkJ
    have hj : 1 ≤ k + 1 := by omega
    have hsep := gpScale_separation S (k + 1) hj
    have hdiv : S.L k ∣ S.L (k + 1) := by
      simpa using S.hL_dvd (k + 1) hj
    have h16 : 16 * (S.L k : ℝ) ≤ S.r_j (k + 1) * (S.L (k + 1) : ℝ) := by
      simpa using hsep.2
    have hηj : η (k + 1) ≤ 1 / 16 :=
      (gpScale_eta_le S hc₀.le (k + 1) hj).trans hη1
    have hdata : GPLayerData (S.L k) (S.L (k + 1)) (S.r_j (k + 1))
        (η (k + 1)) (B k) (B (k + 1)) (b k) (b (k + 1)) :=
      ⟨S.hL_pos _, S.hL_pos _, hdiv, (S.r_j_bounds _ hj).1, hsep.1,
        h16, hη _, hηj, hmedium _, hmedium _, gpTrunc_succ η S.r_j Lr k,
        hb k, hb (k + 1)⟩
    have hlast : k + 1 = J → R = 2 * ((S.L (k + 1) : ℝ) / 8) := by
      intro h
      rw [h]
      rfl
    have hmore : k + 1 ≠ J → 2 * (S.L (k + 1) : ℝ) ≤ R := by
      intro hne
      have hl : (S.L (k + 1) : ℝ) ≤ (S.L (J - 1) : ℝ) := by
        exact_mod_cast gpScale_Lmono S (show k + 1 ≤ J - 1 by omega)
      obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, _⟩ := S.nesting J hJ
      unfold R
      linarith
    have htransfer := hscale hdata R (k + 1 = J) hlast hmore
    have hminus : S.R_minus (k + 1) =
        2 * (S.r_j (k + 1) * (S.L (k + 1) : ℝ)) := by
      unfold DyadicScales.R_minus
      ring
    have heps : S.eps_j (k + 1) =
        (S.L k : ℝ) / (2 * (S.r_j (k + 1) * (S.L (k + 1) : ℝ))) := by
      rw [(S.eps_j_eq_ratio (k + 1) hj).1, hminus]
      simp
    unfold E H
    rw [heps, hminus]
    exact htransfer
  have hTmono : Monotone T := by
    intro i j hij
    unfold T Lr
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact_mod_cast gpScale_Lmono S hij
  obtain ⟨γ, u, hγ, hexp, hu, hui, hub, hres⟩ :=
    gpIterate_ordered B b s T E H R C j₀ J hj₀ hjJ hC
      (fun i => (hmedium i).1) (fun i => (hb i).1) hzero hE hsm hTmono hn
      hmatch hsR hstep
  obtain ⟨N, ρ, F, hgood, hwk, hmass⟩ := hres
  have hcore : (3 / 4 : ℝ) ≤ ballL2GradAvg (s j₀) u :=
    gpCell_core (hL (j₀ - 1)) (gpScale_separation S j₀ hj₀).2
      (hb (j₀ - 1)) hui
  have hfinal : ∀ y ∈ Metric.ball (0 : Euc 2) R, A y = B J y := by
    intro y hy
    have hyn : ‖y‖ < R := by simpa [Metric.mem_ball] using hy
    apply hloc'
    obtain ⟨_, _, _, _, _, _, h₆, h₇, h₈⟩ := S.nesting J hJ
    change ‖y‖ < S.r_j (J + 1) * (S.L (J + 1) : ℝ)
    unfold R at hyn
    linarith
  refine ⟨γ, u, N, ρ, F, hγ, ?_, hu.contDiffOn, hub, hcore,
    ?_, ?_, ?_, ?_, ?_, hmass⟩
  · change Real.exp ((1 / 2 : ℝ) * ∑ i ∈ Finset.Icc j₀ J, H i) ≤ 1 / γ
    rw [le_div_iff₀ hγ, mul_comm]
    exact hexp
  · intro m
    exact ⟨(hgood m).1, (hgood m).2.1⟩
  · intro m
    exact (hgood m).2.2.1
  · intro m
    exact (hgood m).2.2.2.1
  · intro m
    exact (hgood m).2.2.2.2
  · intro φ hφ hc hsupp
    have hw' := hwk φ ⟨hφ, hc, hsupp⟩
    change gpWork R A u φ = ∑ m : Fin N, gpShellWork (ρ m) (F m) φ
    rw [← hw']
    unfold gpWork
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    simp only [fluxVec, hfinal y hy]

end AlmostPeriodicLipschitzFailure
