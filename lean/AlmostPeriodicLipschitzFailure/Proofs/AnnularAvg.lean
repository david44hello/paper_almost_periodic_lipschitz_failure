module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import AlmostPeriodicLipschitzFailure.Defs.Basic
public import AlmostPeriodicLipschitzFailure.Proofs.IBPAndPoincare
import Mathlib

@[expose] public section

open scoped ContDiff RealInnerProductSpace
open Filter MeasureTheory Set Topology

namespace AlmostPeriodicLipschitzFailure

/-!
# Lemma 4.2: Annular `L²` Average of `θ`-Dependent Periodic Functions
-/

private noncomputable def annPoint (L a b : ℝ) : Euc 2 :=
  (L * a) • vHex1 + (L * b) • vHex2

private noncomputable def annU (L : ℝ) (y : Euc 2) : ℝ :=
  y 0 / L - y 1 / L / Real.sqrt 3

private noncomputable def annV (L : ℝ) (y : Euc 2) : ℝ :=
  2 * (y 1 / L / Real.sqrt 3)

private lemma annPoint_zero (L a b : ℝ) :
    annPoint L a b 0 = (L * a) * 1 + (L * b) * (1 / 2) := by
  rfl

private lemma annPoint_one (L a b : ℝ) :
    annPoint L a b 1 = (L * a) * 0 + (L * b) * (Real.sqrt 3 / 2) := by
  rfl

private lemma ann_coord_continuous (i : Fin 2) :
    Continuous (fun y : Euc 2 => y i) := by
  exact (continuous_apply i).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous

private lemma ann_coordinates {L : ℝ} (hL : 0 < L) (a b : ℝ) :
    annU L (annPoint L a b) = a ∧ annV L (annPoint L a b) = b := by
  have hs : 0 < Real.sqrt 3 := by positivity
  unfold annU annV
  rw [annPoint_zero, annPoint_one]
  constructor <;> field_simp <;> ring

private lemma ann_reconstruct {L : ℝ} (hL : 0 < L) (y : Euc 2) :
    annPoint L (annU L y) (annV L y) = y := by
  have hs : 0 < Real.sqrt 3 := by positivity
  ext i
  fin_cases i
  · change annPoint L (annU L y) (annV L y) 0 = y 0
    rw [annPoint_zero]
    unfold annU annV
    field_simp <;> ring
  · change annPoint L (annU L y) (annV L y) 1 = y 1
    rw [annPoint_one]
    unfold annU annV
    field_simp <;> ring

private lemma ann_cell_measurable {L : ℝ} (hL : 0 < L) :
    MeasurableSet (hexCell L) := by
  have hu : Continuous (annU L) :=
    ((ann_coord_continuous 0).div_const L).sub
      (((ann_coord_continuous 1).div_const L).div_const (Real.sqrt 3))
  have hv : Continuous (annV L) :=
    continuous_const.mul
      (((ann_coord_continuous 1).div_const L).div_const (Real.sqrt 3))
  have he : hexCell L =
      (annU L ⁻¹' Ico (0 : ℝ) 1) ∩ (annV L ⁻¹' Ico (0 : ℝ) 1) := by
    ext y
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      change annU L (annPoint L a b) ∈ Ico (0 : ℝ) 1 ∧
        annV L (annPoint L a b) ∈ Ico (0 : ℝ) 1
      rw [(ann_coordinates hL a b).1, (ann_coordinates hL a b).2]
      exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      exact ⟨annU L y, ha, annV L y, hb, (ann_reconstruct hL y).symm⟩
  rw [he]
  exact (measurableSet_Ico.preimage hu.measurable).inter
    (measurableSet_Ico.preimage hv.measurable)

private lemma ann_cell_integrable (L : ℝ) {f : Euc 2 → ℝ} (hf : Continuous f) :
    IntegrableOn f (hexCell L) volume := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let P : ℝ × ℝ → Euc 2 := fun p => annPoint L p.1 p.2
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hP : Continuous P := by
    unfold P annPoint
    fun_prop
  have hs : hexCell L ⊆ P '' K := by
    rintro y ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), ⟨⟨ha.1, ha.2.le⟩, ⟨hb.1, hb.2.le⟩⟩, rfl⟩
  exact (hf.continuousOn.integrableOn_compact (hK.image hP)).mono_set hs

private lemma ann_norm_sq (y : Euc 2) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [pow_two, Real.inner_apply]

private lemma ann_compact (ρ : ℝ) :
    IsCompact (closedAnnulus ρ (2 * ρ)) := by
  have hc : IsClosed (closedAnnulus ρ (2 * ρ)) :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  apply (isCompact_closedBall (0 : Euc 2) (2 * ρ)).of_isClosed_subset hc
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hy.2

private lemma ann_volume_lower {ρ : ℝ} (hρ : 0 < ρ) :
    (Real.sqrt 3 / 2) * (ρ / 8) ^ 2 ≤
      (volume (closedAnnulus ρ (2 * ρ))).toReal := by
  let T : Euc 2 → Euc 2 := fun y => y + (-ρ) • vHex1
  have hT : MeasurePreserving T volume volume :=
    measurePreserving_add_right volume _
  have hr : 0 < ρ / 8 := by positivity
  have hs : Real.sqrt 3 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hsub : T ⁻¹' hexCell (ρ / 8) ⊆ closedAnnulus ρ (2 * ρ) := by
    intro y hy
    obtain ⟨a, ha, b, hb, he⟩ := hy
    have he0 : y 0 + (-ρ) * 1 =
        (ρ / 8 * a) * 1 + (ρ / 8 * b) * (1 / 2) :=
      congrArg (fun x : Euc 2 => x 0) he
    have he1 : y 1 + (-ρ) * 0 =
        (ρ / 8 * a) * 0 + (ρ / 8 * b) * (Real.sqrt 3 / 2) :=
      congrArg (fun x : Euc 2 => x 1) he
    have ha0 := mul_nonneg hr.le ha.1
    have hb0 := mul_nonneg hr.le hb.1
    have ha1 := mul_le_mul_of_nonneg_left ha.2.le hr.le
    have hb1 := mul_le_mul_of_nonneg_left hb.2.le hr.le
    have hb2 := mul_le_mul_of_nonneg_left hs hb0
    have hb3 := mul_nonneg hb0 (Real.sqrt_nonneg 3)
    have hy0 : ρ ≤ y 0 := by
      linarith only [he0, ha0, hb0]
    have hy0' : y 0 ≤ 3 * ρ / 2 := by
      linarith only [he0, ha1, hb1, hρ]
    have hy1 : 0 ≤ y 1 := by
      linarith only [he1, hb3]
    have hy1' : y 1 ≤ ρ := by
      linarith only [he1, hb1, hb2, hρ]
    have h0 : 0 ≤ y 0 := hρ.le.trans hy0
    constructor
    · apply (sq_le_sq₀ hρ.le (norm_nonneg y)).mp
      rw [ann_norm_sq]
      exact ((sq_le_sq₀ hρ.le h0).mpr hy0).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    · apply (sq_le_sq₀ (norm_nonneg y) (by positivity : 0 ≤ 2 * ρ)).mp
      rw [ann_norm_sq]
      have h0sq : (y 0) ^ 2 ≤ (3 * ρ / 2) ^ 2 :=
        (sq_le_sq₀ h0 (by positivity)).mpr hy0'
      have h1sq : (y 1) ^ 2 ≤ ρ ^ 2 :=
        (sq_le_sq₀ hy1 hρ.le).mpr hy1'
      nlinarith only [h0sq, h1sq, sq_nonneg ρ]
  have hm : volume (T ⁻¹' hexCell (ρ / 8)) ≤
      volume (closedAnnulus ρ (2 * ρ)) := measure_mono hsub
  rw [hT.measure_preimage (ann_cell_measurable hr).nullMeasurableSet] at hm
  have hreal := ENNReal.toReal_mono (ann_compact ρ).measure_lt_top.ne hm
  rw [volume_hexCell hr] at hreal
  exact hreal

private lemma ann_coord_bound {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    {y : Euc 2} (hy : y ∈ closedAnnulus ρ (2 * ρ)) :
    |annU L y| ≤ 4 * (ρ / L) ∧ |annV L y| ≤ 4 * (ρ / L) := by
  have hc (i : Fin 2) : |y i / L| ≤ 2 * (ρ / L) := by
    have hi : |y i| ≤ ‖y‖ := by
      apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg y)).mp
      rw [sq_abs, ann_norm_sq]
      fin_cases i
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    rw [abs_div, abs_of_pos hL, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hi.trans hy.2) hL.le
  have hs : 1 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
      Real.sqrt_nonneg 3]
  have hs' : 0 < Real.sqrt 3 := by positivity
  have h1 : |y 1 / L / Real.sqrt 3| ≤ 2 * (ρ / L) := by
    rw [abs_div, abs_of_pos hs']
    apply (div_le_iff₀ hs').mpr
    exact (hc 1).trans (le_mul_of_one_le_right (by positivity) hs)
  have h0 := abs_le.mp (hc 0)
  have h2 := abs_le.mp h1
  unfold annU annV
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [h0.1, h0.2, h2.1, h2.2]

private lemma ann_grid {L ρ : ℝ} (hL : 0 < L) (hρL : 4 * L ≤ ρ) :
    ∃ S : Finset (ℤ × ℤ),
      (S.card : ℝ) ≤ (11 * (ρ / L)) ^ 2 ∧
      ∀ y ∈ closedAnnulus ρ (2 * ρ), ∃ i ∈ S,
        y + L • hexLatticeVec i.1 i.2 ∈ hexCell L := by
  have hρ : 0 < ρ := by linarith
  let t := ρ / L
  have ht : 4 ≤ t := (le_div_iff₀ hL).mpr hρL
  let k : ℤ := ⌊5 * t⌋
  let I := Finset.Icc (-k) k
  have hklo : 5 * t < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hkhi : (k : ℝ) ≤ 5 * t := Int.floor_le _
  have hk : 0 ≤ k := by
    have h : (0 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast h
  have hcard : (I.card : ℝ) ≤ 11 * t := by
    unfold I
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith
  have hmem (s : ℝ) (hs : |s| ≤ 4 * t) : -⌊s⌋ ∈ I := by
    have hs' := abs_le.mp hs
    rw [show I = Finset.Icc (-k) k from rfl, Finset.mem_Icc]
    constructor
    · apply neg_le_neg
      exact Int.floor_mono (by linarith : s ≤ 5 * t)
    · have hc : ((-⌊s⌋ : ℤ) : ℝ) ≤ (k : ℝ) := by
        push_cast
        linarith [Int.lt_floor_add_one s, hs'.1]
      exact_mod_cast hc
  refine ⟨I ×ˢ I, ?_, ?_⟩
  · rw [Finset.card_product, Nat.cast_mul]
    change (I.card : ℝ) * (I.card : ℝ) ≤ (11 * t) ^ 2
    rw [pow_two]
    exact mul_le_mul hcard hcard (by positivity) (by linarith)
  · intro y hy
    let a := annU L y
    let b := annV L y
    obtain ⟨ha, hb⟩ := ann_coord_bound hL hρ hy
    refine ⟨(-⌊a⌋, -⌊b⌋), Finset.mem_product.mpr ⟨hmem a ha, hmem b hb⟩, ?_⟩
    have hfrac (s : ℝ) : s - (⌊s⌋ : ℝ) ∈ Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le s), by linarith [Int.lt_floor_add_one s]⟩
    refine ⟨a - (⌊a⌋ : ℝ), hfrac a, b - (⌊b⌋ : ℝ), hfrac b, ?_⟩
    change y + L • hexLatticeVec (-⌊a⌋) (-⌊b⌋) =
      annPoint L (a - (⌊a⌋ : ℝ)) (b - (⌊b⌋ : ℝ))
    calc
      _ = annPoint L a b + L • hexLatticeVec (-⌊a⌋) (-⌊b⌋) :=
        congrArg (fun x => x + L • hexLatticeVec (-⌊a⌋) (-⌊b⌋))
          (ann_reconstruct hL y).symm
      _ = _ := by
        simp only [annPoint, hexLatticeVec, Int.cast_neg, sub_eq_add_neg,
          smul_add, smul_smul, mul_add, add_smul]
        abel

private lemma ann_periodic_integral {L ρ : ℝ} (hL : 0 < L) (hρL : 4 * L ≤ ρ)
    {F : Euc 2 → ℝ} (hc : Continuous F) (hn : ∀ y, 0 ≤ F y)
    (hp : IsHexPeriodic L F) :
    (∫ y in closedAnnulus ρ (2 * ρ), F y) ≤
      (11 * (ρ / L)) ^ 2 * (∫ z in hexCell L, F z) := by
  classical
  obtain ⟨S, hcard, hcover⟩ := ann_grid hL hρL
  let A := closedAnnulus ρ (2 * ρ)
  let f := (hexCell L).indicator F
  let T : ℤ × ℤ → Euc 2 → Euc 2 :=
    fun i y => y + L • hexLatticeVec i.1 i.2
  let G : ℤ × ℤ → Euc 2 → ℝ := fun i y => f (T i y)
  have hm : MeasurableSet (hexCell L) := ann_cell_measurable hL
  have hA : IsCompact A := ann_compact ρ
  have hf : Integrable f volume :=
    (integrable_indicator_iff hm).mpr (ann_cell_integrable L hc)
  have hT (i : ℤ × ℤ) : MeasurePreserving (T i) volume volume :=
    measurePreserving_add_right volume _
  have hG (i : ℤ × ℤ) : Integrable (G i) volume := by
    change Integrable (f ∘ T i) volume
    exact memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving (hT i))
  have hGn (i : ℤ × ℤ) (y : Euc 2) : 0 ≤ G i y := by
    change 0 ≤ (hexCell L).indicator F (T i y)
    by_cases hi : T i y ∈ hexCell L
    · rw [Set.indicator_of_mem hi]
      exact hn _
    · rw [Set.indicator_of_notMem hi]
  have hGe (i : ℤ × ℤ) : (∫ y, G i y) = ∫ z in hexCell L, F z := by
    have hfm : AEStronglyMeasurable f (Measure.map (T i) volume) := by
      rw [(hT i).map_eq]
      exact hf.aestronglyMeasurable
    have he := integral_map (hT i).measurable.aemeasurable hfm
    rw [(hT i).map_eq] at he
    exact he.symm.trans (integral_indicator hm)
  have hsum : Integrable (fun y => ∑ i ∈ S, G i y) volume := by
    apply integrable_finsetSum
    intro i _
    exact hG i
  have hAi : Integrable (A.indicator F) volume :=
    (integrable_indicator_iff hA.measurableSet).mpr
      (hc.continuousOn.integrableOn_compact hA)
  have hmajor : A.indicator F ≤ fun y => ∑ i ∈ S, G i y := by
    intro y
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy]
      obtain ⟨i, hi, hiy⟩ := hcover y hy
      have he : G i y = F y := by
        change (hexCell L).indicator F (T i y) = F y
        rw [Set.indicator_of_mem (show T i y ∈ hexCell L from hiy)]
        exact hp y i.1 i.2
      exact he.ge.trans
        (Finset.single_le_sum (f := fun j => G j y) (fun j _ => hGn j y) hi)
    · rw [Set.indicator_of_notMem hy]
      exact Finset.sum_nonneg fun i _ => hGn i y
  have hcell : 0 ≤ ∫ z in hexCell L, F z :=
    integral_nonneg hn
  calc
    (∫ y in closedAnnulus ρ (2 * ρ), F y) =
        ∫ y, A.indicator F y := (integral_indicator hA.measurableSet).symm
    _ ≤ ∫ y, ∑ i ∈ S, G i y := integral_mono hAi hsum hmajor
    _ = ∑ i ∈ S, ∫ y, G i y :=
      integral_finsetSum S (fun i _ => hG i)
    _ = (S.card : ℝ) * (∫ z in hexCell L, F z) := by
      simp_rw [hGe]
      simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hcell

private lemma ann_cell_energy {L M : ℝ} (hL : 0 < L)
    {f k : Euc 2 → ℝ} (hf : Continuous f) (hk : Continuous k)
    (hb : Real.sqrt ((volume (hexCell L)).toReal⁻¹ *
        (∫ z in hexCell L, (f z) ^ 2)) +
      Real.sqrt ((volume (hexCell L)).toReal⁻¹ *
        (∫ z in hexCell L, (k z) ^ 2)) ≤ M) :
    (∫ z in hexCell L, (f z) ^ 2 + (k z) ^ 2) ≤
      2 * (volume (hexCell L)).toReal * M ^ 2 := by
  have hv : 0 < (volume (hexCell L)).toReal := by
    rw [volume_hexCell hL]
    positivity
  have haux (x : ℝ)
      (hx : Real.sqrt ((volume (hexCell L)).toReal⁻¹ * x) ≤ M) :
      x ≤ M ^ 2 * (volume (hexCell L)).toReal := by
    have h := (Real.sqrt_le_iff.mp hx).2
    rw [← div_eq_inv_mul] at h
    exact (div_le_iff₀ hv).mp h
  have h1 := haux (∫ z in hexCell L, (f z) ^ 2)
    ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hb)
  have h2 := haux (∫ z in hexCell L, (k z) ^ 2)
    ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hb)
  have hf2 : IntegrableOn (fun z => (f z) ^ 2) (hexCell L) volume :=
    ann_cell_integrable L (hf.pow 2)
  have hk2 : IntegrableOn (fun z => (k z) ^ 2) (hexCell L) volume :=
    ann_cell_integrable L (hk.pow 2)
  rw [integral_add hf2 hk2]
  linarith only [h1, h2]

private lemma ann_deriv_continuous {g : Euc 2 → ℝ → ℝ}
    (hg : ContDiff ℝ 1 (fun p : Euc 2 × ℝ => g p.1 p.2)) :
    Continuous (fun p : Euc 2 × ℝ => deriv (g p.1) p.2) := by
  let G : Euc 2 × ℝ → ℝ := fun p => g p.1 p.2
  have hG : ContDiff ℝ 1 G := hg
  have he : (fun p : Euc 2 × ℝ => deriv (g p.1) p.2) =
      fun p => fderiv ℝ G p ((0 : Euc 2), (1 : ℝ)) := by
    funext p
    have ht : HasDerivAt (fun t : ℝ => (p.1, t))
        ((0 : Euc 2), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    have hd : HasFDerivAt G (fderiv ℝ G (p.1, p.2)) (p.1, p.2) :=
      (hG.differentiable (by norm_num) (p.1, p.2)).hasFDerivAt
    exact (hd.comp_hasDerivAt p.2 ht).deriv
  rw [he]
  exact (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma ann_angular_estimate {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {θ : ℝ} (hθ : -Real.pi ≤ θ) (hθ' : θ ≤ Real.pi) :
    (f θ) ^ 2 ≤
      ((f (-Real.pi)) ^ 2 + (deriv f (-Real.pi)) ^ 2) +
      ∫ t in Icc (-Real.pi) Real.pi, (f t) ^ 2 + (deriv f t) ^ 2 := by
  let d : ℝ → ℝ := fun t => deriv f t * f t + f t * deriv f t
  let F : ℝ → ℝ := fun t => (f t) ^ 2 + (deriv f t) ^ 2
  have hc : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hd : Continuous d :=
    (hc.mul hf.continuous).add (hf.continuous.mul hc)
  have hF : Continuous F := (hf.continuous.pow 2).add (hc.pow 2)
  have hder (t : ℝ) : HasDerivAt f (deriv f t) t :=
    (hf.differentiable (by norm_num) t).hasDerivAt
  have hftc : (∫ t in (-Real.pi)..θ, d t) =
      f θ * f θ - f (-Real.pi) * f (-Real.pi) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => f t * f t)
    · intro t _
      exact (hder t).mul (hder t)
    · exact hd.intervalIntegrable _ _
  rw [intervalIntegral.integral_of_le hθ] at hftc
  have hsub : Ioc (-Real.pi) θ ⊆ Icc (-Real.pi) Real.pi :=
    fun _ ht => ⟨ht.1.le, ht.2.trans hθ'⟩
  have hFi : IntegrableOn F (Icc (-Real.pi) Real.pi) volume :=
    hF.continuousOn.integrableOn_compact isCompact_Icc
  have hdi : IntegrableOn d (Ioc (-Real.pi) θ) volume :=
    (hd.continuousOn.integrableOn_compact
      (isCompact_Icc : IsCompact (Icc (-Real.pi) θ))).mono_set Ioc_subset_Icc_self
  have hmono : (∫ t in Ioc (-Real.pi) θ, d t) ≤
      ∫ t in Ioc (-Real.pi) θ, F t := by
    apply integral_mono hdi (hFi.mono_set hsub)
    intro t
    dsimp [d, F]
    nlinarith only [sq_nonneg (f t - deriv f t)]
  have hle : (∫ t in Ioc (-Real.pi) θ, F t) ≤
      ∫ t in Icc (-Real.pi) Real.pi, F t := by
    apply setIntegral_mono_set hFi
    · exact Eventually.of_forall fun t =>
        add_nonneg (sq_nonneg (f t)) (sq_nonneg (deriv f t))
    · exact Eventually.of_forall fun _ ht => hsub ht
  change (f θ) ^ 2 ≤
    ((f (-Real.pi)) ^ 2 + (deriv f (-Real.pi)) ^ 2) +
      ∫ t in Icc (-Real.pi) Real.pi, F t
  linarith only [hftc, hmono, hle, sq_nonneg (deriv f (-Real.pi))]

private lemma ann_angle_measurable :
    Measurable (fun y : Euc 2 => Complex.arg ⟨y 0, y 1⟩) := by
  have he : (fun y : Euc 2 => (⟨y 0, y 1⟩ : ℂ)) =
      fun y : Euc 2 => (y 0 : ℂ) + (y 1 : ℂ) * Complex.I := by
    funext y
    apply Complex.ext <;> simp
  have hc : Continuous (fun y : Euc 2 => (⟨y 0, y 1⟩ : ℂ)) := by
    rw [he]
    have h0 := ann_coord_continuous 0
    have h1 := ann_coord_continuous 1
    fun_prop
  exact Complex.measurable_arg.comp hc.measurable

private lemma ann_integrate_energy {A : Set (Euc 2)} (hA : IsCompact A)
    {F : Euc 2 → ℝ → ℝ} (hc : Continuous (Function.uncurry F))
    {p : Euc 2 → ℝ} (hm : Measurable p) (hn : ∀ y, 0 ≤ p y)
    (hp : ∀ y, p y ≤ F y (-Real.pi) +
      ∫ t in Icc (-Real.pi) Real.pi, F y t)
    {B : ℝ} (hb : ∀ t, (∫ y in A, F y t) ≤ B) :
    IntegrableOn p A volume ∧
      (∫ y in A, p y) ≤ (1 + 2 * Real.pi) * B := by
  let J := Icc (-Real.pi) Real.pi
  have hJ : IsCompact J := isCompact_Icc
  have hprod : Integrable (Function.uncurry F)
      ((volume.restrict A).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (hA.prod hJ)
  have hy : Integrable (fun y => ∫ t in J, F y t) (volume.restrict A) := by
    first
    | exact hprod.integral_prod_left
    | exact hprod.integral_prod_right
  have ht : Integrable (fun t => ∫ y in A, F y t) (volume.restrict J) := by
    first
    | exact hprod.integral_prod_right
    | exact hprod.integral_prod_left
  have hbase : Integrable (fun y => F y (-Real.pi)) (volume.restrict A) := by
    have hcont : Continuous (fun y => F y (-Real.pi)) :=
      hc.comp (continuous_id.prodMk continuous_const)
    exact hcont.continuousOn.integrableOn_compact hA
  have henv : Integrable (fun y => F y (-Real.pi) + ∫ t in J, F y t)
      (volume.restrict A) := hbase.add hy
  have hpi : Integrable p (volume.restrict A) := by
    apply henv.mono' hm.aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (hn y)]
    exact hp y
  have hswap : (∫ y in A, ∫ t in J, F y t) =
      ∫ t in J, ∫ y in A, F y t :=
    integral_integral_swap hprod
  have hconst : Integrable (fun _ : ℝ => B) (volume.restrict J) :=
    continuous_const.continuousOn.integrableOn_compact hJ
  have hvol : volume.real J = 2 * Real.pi := by
    unfold Measure.real J
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  refine ⟨hpi, ?_⟩
  calc
    (∫ y in A, p y) ≤ ∫ y in A, F y (-Real.pi) + ∫ t in J, F y t :=
      integral_mono hpi henv hp
    _ = (∫ y in A, F y (-Real.pi)) + ∫ y in A, ∫ t in J, F y t :=
      integral_add hbase hy
    _ = (∫ y in A, F y (-Real.pi)) + ∫ t in J, ∫ y in A, F y t := by
      rw [hswap]
    _ ≤ B + ∫ _t in J, B :=
      add_le_add (hb _) (integral_mono ht hconst hb)
    _ = (1 + 2 * Real.pi) * B := by
      rw [setIntegral_const, hvol, smul_eq_mul]
      ring

/-- **Lemma 4.2 (`lem:ann-avg`)**: Annular `L²`-average bound for `θ`-dependent
`L Λ_hex`-periodic functions on `D = {ρ ≤ |y| ≤ 2ρ}` (`ρ ≥ 4L`) via 1D FTC + Fubini. -/
theorem annular_avg_bound :
    ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ (L ρ : ℝ), 0 < L → 4 * L ≤ ρ →
    ∀ (g : Euc 2 → ℝ → ℝ) (M : ℝ), 0 ≤ M →
      (∀ θ, ContDiff ℝ ∞ (fun z => g z θ)) →
      (∀ z, ContDiff ℝ 1 (fun θ => g z θ)) →
      ContDiff ℝ 1 (fun p : Euc 2 × ℝ => g p.1 p.2) →
      (∀ θ, IsHexPeriodic L (fun z => g z θ)) →
      (∀ z θ, g z (θ + 2 * Real.pi) = g z θ) →
      (∀ θ : ℝ,
        Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, (g z θ) ^ 2)) +
        Real.sqrt ((volume (hexCell L)).toReal⁻¹ * (∫ z in hexCell L, (deriv (fun s => g z s) θ) ^ 2)) ≤ M) →
      IntegrableOn (fun y : Euc 2 => (g y (Complex.arg ⟨y 0, y 1⟩)) ^ 2)
        (closedAnnulus ρ (2 * ρ)) volume ∧
      Real.sqrt ((volume (closedAnnulus ρ (2 * ρ))).toReal⁻¹ *
        (∫ y in closedAnnulus ρ (2 * ρ), (g y (Complex.arg ⟨y 0, y 1⟩)) ^ 2)) ≤ C₂ * M := by
  let D : ℝ := 121 * 2 * 64 * (1 + 2 * Real.pi)
  have hD : 0 < D := by
    unfold D
    positivity
  refine ⟨Real.sqrt D, Real.sqrt_pos.2 hD, ?_⟩
  intro L ρ hL hρL g M hM hgZ hgθ hg hgper _hgθper havg
  have hρ : 0 < ρ := by linarith
  let A := closedAnnulus ρ (2 * ρ)
  let F : Euc 2 → ℝ → ℝ :=
    fun y t => (g y t) ^ 2 + (deriv (g y) t) ^ 2
  let p : Euc 2 → ℝ :=
    fun y => (g y (Complex.arg ⟨y 0, y 1⟩)) ^ 2
  let B : ℝ := (11 * (ρ / L)) ^ 2 *
    (2 * (volume (hexCell L)).toReal * M ^ 2)
  have hd := ann_deriv_continuous hg
  have hF : Continuous (Function.uncurry F) :=
    (hg.continuous.pow 2).add (hd.pow 2)
  have hFc (t : ℝ) : Continuous (fun y => F y t) :=
    hF.comp (continuous_id.prodMk continuous_const)
  have hFn (t : ℝ) (y : Euc 2) : 0 ≤ F y t :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hFp (t : ℝ) : IsHexPeriodic L (fun y => F y t) := by
    intro y n₁ n₂
    have he : g (y + L • hexLatticeVec n₁ n₂) = g y :=
      funext fun s => hgper s y n₁ n₂
    change F (y + L • hexLatticeVec n₁ n₂) t = F y t
    unfold F
    rw [he]
  have hcell (t : ℝ) :
      (∫ z in hexCell L, F z t) ≤
        2 * (volume (hexCell L)).toReal * M ^ 2 := by
    have hdt : Continuous (fun y => deriv (g y) t) :=
      hd.comp (continuous_id.prodMk continuous_const)
    exact ann_cell_energy hL (hgZ t).continuous hdt (havg t)
  have hb (t : ℝ) : (∫ y in A, F y t) ≤ B := by
    apply (ann_periodic_integral hL hρL (hFc t) (hFn t) (hFp t)).trans
    exact mul_le_mul_of_nonneg_left (hcell t) (sq_nonneg _)
  have hm : Measurable p := by
    have hpair : Measurable (fun y : Euc 2 =>
        (y, Complex.arg ⟨y 0, y 1⟩)) :=
      measurable_id.prodMk ann_angle_measurable
    exact (hg.continuous.measurable.comp hpair).pow_const 2
  have hn (y : Euc 2) : 0 ≤ p y := sq_nonneg _
  have hp (y : Euc 2) : p y ≤ F y (-Real.pi) +
      ∫ t in Icc (-Real.pi) Real.pi, F y t := by
    exact ann_angular_estimate (hgθ y)
      (Complex.neg_pi_lt_arg (⟨y 0, y 1⟩ : ℂ)).le
      (Complex.arg_le_pi (⟨y 0, y 1⟩ : ℂ))
  obtain ⟨hpi, hbound⟩ :=
    ann_integrate_energy (ann_compact ρ) hF hm hn hp hb
  have hvlow : (Real.sqrt 3 / 2) * (ρ / 8) ^ 2 ≤ (volume A).toReal :=
    ann_volume_lower hρ
  have hv : 0 < (volume A).toReal :=
    lt_of_lt_of_le (by positivity) hvlow
  refine ⟨hpi, ?_⟩
  change Real.sqrt ((volume A).toReal⁻¹ * (∫ y in A, p y)) ≤
    Real.sqrt D * M
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hD.le, ← div_eq_inv_mul]
  apply (div_le_iff₀ hv).mpr
  apply hbound.trans
  calc
    (1 + 2 * Real.pi) * B =
        D * M ^ 2 * ((Real.sqrt 3 / 2) * (ρ / 8) ^ 2) := by
      unfold B D
      rw [volume_hexCell hL]
      field_simp <;> ring
    _ ≤ D * M ^ 2 * (volume A).toReal :=
      mul_le_mul_of_nonneg_left hvlow (by positivity)

end AlmostPeriodicLipschitzFailure
