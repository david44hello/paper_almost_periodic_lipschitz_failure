module
-- Copyright (C) the author 2026--now. See LICENSE.

public import AlmostPeriodicLipschitzFailure.Defs.Basic
public import AlmostPeriodicLipschitzFailure.Proofs.HexMedia
public import AlmostPeriodicLipschitzFailure.Proofs.IBPAndPoincare
public import AlmostPeriodicLipschitzFailure.Proofs.MaxPrinciple
public import AlmostPeriodicLipschitzFailure.Proofs.DirectSumLift
public import AlmostPeriodicLipschitzFailure.Proofs.SingleScale
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

open scoped ContDiff Pointwise RealInnerProductSpace
open Filter MeasureTheory Set Topology

namespace AlmostPeriodicLipschitzFailure

/-!
# Proof of Corollary 1.3: Continuous Liouville Quasiperiodic Counterexample
-/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith

private lemma volume_ball_two_toReal {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball (0 : Euc 2) r)).toReal = r ^ 2 * Real.pi ∧
    0 < (volume (Metric.ball (0 : Euc 2) r)).toReal := by
  have hvol : (volume (Metric.ball (0 : Euc 2) r)).toReal = r ^ 2 * Real.pi := by
    rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (sq_nonneg r),
      ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg r) Real.pi_pos.le)]
  exact ⟨hvol, by rw [hvol]; exact mul_pos (sq_pos_of_pos hr) Real.pi_pos⟩

private lemma norm_single_fin2 (l : Fin 2) :
    ‖(EuclideanSpace.single l (1 : ℝ) : Euc 2)‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single l (1 : ℝ) : Euc 2)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rcases fin2_cases l with rfl | rfl <;> norm_num [PiLp.single_apply]
  nlinarith [norm_nonneg (EuclideanSpace.single l (1 : ℝ) : Euc 2)]

private lemma toEuclideanLin_coord (M : Mat 2) (ξ : Euc 2) (k : Fin 2) :
    (Matrix.toEuclideanLin M ξ) k = M k 0 * ξ 0 + M k 1 * ξ 1 := by
  change (Matrix.mulVec M ξ.ofLp) k = M k 0 * ξ 0 + M k 1 * ξ 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma abs_entry_le_matOpNorm (M : Mat 2) (k l : Fin 2) :
    |M k l| ≤ matOpNorm M := by
  let e : Euc 2 := EuclideanSpace.single l (1 : ℝ)
  have he : ‖e‖ = 1 := norm_single_fin2 l
  have hcoord : (Matrix.toEuclideanLin M e) k = M k l := by
    rw [toEuclideanLin_coord]
    rcases fin2_cases l with rfl | rfl <;> simp [e, PiLp.single_apply]
  calc |M k l|
      = ‖(Matrix.toEuclideanLin M e) k‖ := by rw [hcoord, Real.norm_eq_abs]
    _ ≤ ‖Matrix.toEuclideanLin M e‖ := PiLp.norm_apply_le _ k
    _ = ‖(Matrix.toEuclideanLin M).toContinuousLinearMap e‖ := rfl
    _ ≤ ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ * ‖e‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = matOpNorm M := by rw [he, mul_one]; rfl

private lemma matOpNorm_le_two_mul_of_abs_entry_le (M : Mat 2) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k l : Fin 2, |M k l| ≤ B) : matOpNorm M ≤ 2 * B := by
  unfold matOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun ξ => ?_
  have hsq : ‖(Matrix.toEuclideanLin M).toContinuousLinearMap ξ‖ ^ 2 ≤ (2 * B * ‖ξ‖) ^ 2 := by
    change ‖Matrix.toEuclideanLin M ξ‖ ^ 2 ≤ (2 * B * ‖ξ‖) ^ 2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      toEuclideanLin_coord, toEuclideanLin_coord]
    have hξ : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have row_bd : ∀ k : Fin 2, |M k 0 * ξ 0 + M k 1 * ξ 1| ≤ B * (|ξ 0| + |ξ 1|) := fun k => by
      have h1 : |M k 0 * ξ 0| ≤ B * |ξ 0| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h k 0) (abs_nonneg _)
      have h2 : |M k 1 * ξ 1| ≤ B * |ξ 1| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h k 1) (abs_nonneg _)
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    have h0 := row_bd 0
    have h1 := row_bd 1
    have hsq0 : (M 0 0 * ξ 0 + M 0 1 * ξ 1) ^ 2 ≤ (B * (|ξ 0| + |ξ 1|)) ^ 2 := by
      rw [← sq_abs (M 0 0 * ξ 0 + M 0 1 * ξ 1)]
      nlinarith [abs_nonneg (M 0 0 * ξ 0 + M 0 1 * ξ 1), abs_nonneg (ξ 0), abs_nonneg (ξ 1)]
    have hsq1 : (M 1 0 * ξ 0 + M 1 1 * ξ 1) ^ 2 ≤ (B * (|ξ 0| + |ξ 1|)) ^ 2 := by
      rw [← sq_abs (M 1 0 * ξ 0 + M 1 1 * ξ 1)]
      nlinarith [abs_nonneg (M 1 0 * ξ 0 + M 1 1 * ξ 1), abs_nonneg (ξ 0), abs_nonneg (ξ 1)]
    have hcs : (|ξ 0| + |ξ 1|) ^ 2 ≤ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
      nlinarith [sq_nonneg (|ξ 0| - |ξ 1|), sq_abs (ξ 0), sq_abs (ξ 1)]
    calc (M 0 0 * ξ 0 + M 0 1 * ξ 1) ^ 2 + (M 1 0 * ξ 0 + M 1 1 * ξ 1) ^ 2
        ≤ 2 * B ^ 2 * (|ξ 0| + |ξ 1|) ^ 2 := by nlinarith
      _ ≤ 2 * B ^ 2 * (2 * (ξ 0 ^ 2 + ξ 1 ^ 2)) := by nlinarith [sq_nonneg B]
      _ = 4 * B ^ 2 * ‖ξ‖ ^ 2 := by rw [hξ]; ring
      _ = (2 * B * ‖ξ‖) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma matOpNorm_add_le (M N : Mat 2) :
    matOpNorm (M + N) ≤ matOpNorm M + matOpNorm N := by
  unfold matOpNorm
  rw [map_add, map_add]
  exact norm_add_le _ _

private lemma matOpNorm_smul (c : ℝ) (M : Mat 2) :
    matOpNorm (c • M) = |c| * matOpNorm M := by
  unfold matOpNorm
  rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs]

private lemma matOpNorm_sum_le {ι : Type*} (s : Finset ι) (F : ι → Mat 2) :
    matOpNorm (∑ i ∈ s, F i) ≤ ∑ i ∈ s, matOpNorm (F i) := by
  unfold matOpNorm
  rw [map_sum, map_sum]
  exact norm_sum_le s _

private lemma quadForm_bounds_of_entry_sub_one_le {M : Mat 2} {ε : ℝ}
    (hε : ∀ k l : Fin 2, |M k l - (1 : Mat 2) k l| ≤ ε) (ξ : Euc 2) :
    (1 - 2 * ε) * ‖ξ‖ ^ 2 ≤ quadForm M ξ ∧ quadForm M ξ ≤ (1 + 2 * ε) * ‖ξ‖ ^ 2 := by
  have hξ : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h00 : |M 0 0 - 1| ≤ ε := by simpa [Matrix.one_apply] using hε 0 0
  have h01 : |M 0 1| ≤ ε := by simpa [Matrix.one_apply] using hε 0 1
  have h10 : |M 1 0| ≤ ε := by simpa [Matrix.one_apply] using hε 1 0
  have h11 : |M 1 1 - 1| ≤ ε := by simpa [Matrix.one_apply] using hε 1 1
  have hd0 : |(M 0 0 - 1) * ξ 0 ^ 2| ≤ ε * ξ 0 ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (ξ 0))]
    exact mul_le_mul_of_nonneg_right h00 (sq_nonneg _)
  have hd1 : |(M 1 1 - 1) * ξ 1 ^ 2| ≤ ε * ξ 1 ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (ξ 1))]
    exact mul_le_mul_of_nonneg_right h11 (sq_nonneg _)
  have hcross : |(M 0 1 + M 1 0) * (ξ 0 * ξ 1)| ≤ ε * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
    rw [abs_le] at h01 h10
    have hsum : |M 0 1 + M 1 0| ≤ 2 * ε := by rw [abs_le]; constructor <;> linarith
    calc |(M 0 1 + M 1 0) * (ξ 0 * ξ 1)|
        = |M 0 1 + M 1 0| * (|ξ 0| * |ξ 1|) := by rw [abs_mul, abs_mul]
      _ ≤ (2 * ε) * (|ξ 0| * |ξ 1|) :=
          mul_le_mul_of_nonneg_right hsum (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ ε * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
          nlinarith [sq_nonneg (|ξ 0| - |ξ 1|), sq_abs (ξ 0), sq_abs (ξ 1)]
  rw [abs_le] at hd0 hd1 hcross
  have hq : quadForm M ξ =
      (ξ 0 ^ 2 + ξ 1 ^ 2) + (M 0 0 - 1) * ξ 0 ^ 2 +
        (M 0 1 + M 1 0) * (ξ 0 * ξ 1) + (M 1 1 - 1) * ξ 1 ^ 2 := by
    unfold quadForm
    simp only [Fin.sum_univ_two]
    ring
  rw [hq, hξ]
  constructor <;> linarith

private lemma inner_toEuclideanLin_eq_quadForm (M : Mat 2) (ξ : Euc 2) :
    inner ℝ (Matrix.toEuclideanLin M ξ) ξ = quadForm M ξ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply,
    toEuclideanLin_coord, toEuclideanLin_coord]
  unfold quadForm
  simp only [Fin.sum_univ_two]
  ring

private lemma isD6Matrix_neg_reflS : IsD6Matrix (-reflS) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq : rotPi3 * rotPi3 =
      !![-(1 / 2 : ℝ), -(Real.sqrt 3 / 2); Real.sqrt 3 / 2, -(1 / 2 : ℝ)] := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (simp [rotPi3, Matrix.mul_apply, Fin.sum_univ_two]; nlinarith [h3])
  have hcub : rotPi3 ^ 3 = (-1 : Mat 2) := by
    rw [pow_succ, sq, hsq]
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (simp [rotPi3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]; nlinarith [h3])
  refine ⟨⟨3, by omega⟩, true, ?_⟩
  simp [hcub]

private lemma neg_reflS_conj_apply (M : Mat 2) (k l : Fin 2) :
    ((-reflS) * M * (-reflS).transpose) k l =
      (if k = l then (1 : ℝ) else -1) * M k l := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases l with rfl | rfl <;>
    simp [reflS]

private lemma hexBump_lipschitz :
    ∃ C₀' : ℝ, 0 < C₀' ∧
      ∀ {r : ℝ}, 0 < r → r < 1 / 16 →
      ∀ u v : Euc 2, matOpNorm (hexBump r u - hexBump r v) ≤ (C₀' / r) * ‖u - v‖ := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hexBump_iteratedFDeriv_bound 1
  refine ⟨2 * C₁, by linarith, fun {r} hr0 hr1 u v => ?_⟩
  have h_smooth : IsSmoothMat (hexBump r) := (hexBump_props hr0 hr1).1
  have hentry : ∀ k l : Fin 2, |(hexBump r u - hexBump r v) k l| ≤ (C₁ / r) * ‖u - v‖ := by
    intro k l
    let g : Euc 2 → ℝ := fun z => hexBump r z k l
    have hg_diff : Differentiable ℝ g := (h_smooth k l).differentiable (by simp)
    have hg_bd : ∀ z ∈ (Set.univ : Set (Euc 2)), ‖fderiv ℝ g z‖ ≤ C₁ / r := by
      intro z _
      have h1 : ‖iteratedFDeriv ℝ 1 g z‖ ≤ C₁ * r ^ (-(1 : ℤ)) := by
        simpa [g] using hC₁ r hr0 hr1 z k l
      rw [norm_iteratedFDeriv_one, zpow_neg_one, ← div_eq_mul_inv] at h1
      exact h1
    have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hg_diff z) hg_bd (Set.mem_univ v) (Set.mem_univ u)
    simpa [g, Real.norm_eq_abs] using hmvt
  calc matOpNorm (hexBump r u - hexBump r v)
      ≤ 2 * ((C₁ / r) * ‖u - v‖) :=
        matOpNorm_le_two_mul_of_abs_entry_le _ (by positivity) hentry
    _ = (2 * C₁ / r) * ‖u - v‖ := by ring

private lemma radialMatVec_half_smul (x : Euc 2) :
    radialMatVec ((1 / 2 : ℝ) • x) = radialMatVec x := by
  by_cases hx : x = 0
  · simp [hx, radialMatVec]
  · have h2x : (1 / 2 : ℝ) • x ≠ 0 := smul_ne_zero (by norm_num) hx
    have hnorm : ‖(1 / 2 : ℝ) • x‖ ^ 2 = (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      norm_num
      ring
    have hr2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    unfold radialMatVec
    rw [if_neg h2x, if_neg hx]
    dsimp only
    rw [hnorm]
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (simp [PiLp.smul_apply]; field_simp [hr2]; ring)

private lemma scaledBump_smooth {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 16) :
    IsSmoothMat (fun x : Euc 2 => zetaBump r (‖x‖ / 2) • radialMatVec x) := by
  intro k l
  rw [contDiff_iff_contDiffAt]
  intro x₀
  by_cases hx₀ : ‖x₀‖ < 1
  · have hmem : Metric.ball (0 : Euc 2) 1 ∈ 𝓝 x₀ :=
      Metric.isOpen_ball.mem_nhds (by simpa using hx₀)
    have h_smooth : ContDiff ℝ ∞ (fun x : Euc 2 => hexBump r ((1 / 2 : ℝ) • x) k l) :=
      ((hexBump_props hr0 hr1).1 k l).comp (contDiff_const_smul (1 / 2 : ℝ))
    refine h_smooth.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with x hx
    have hx_norm : ‖x‖ < 1 := by simpa using hx
    have hhalf : ‖(1 / 2 : ℝ) • x‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      linarith
    have hloc := (hexBump_props hr0 hr1).2.2.2.2.2.1 ((1 / 2 : ℝ) • x) hhalf
    have hnorm2 : ‖(1 / 2 : ℝ) • x‖ = ‖x‖ / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      norm_num
      ring
    rw [hnorm2, radialMatVec_half_smul] at hloc
    rw [← hloc]
  · have hx₀_gt : 1 / 2 < ‖x₀‖ := by linarith
    have hopen : IsOpen {x : Euc 2 | 1 / 2 < ‖x‖} :=
      isOpen_lt continuous_const continuous_norm
    have hmem : {x : Euc 2 | 1 / 2 < ‖x‖} ∈ 𝓝 x₀ := hopen.mem_nhds hx₀_gt
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with x hx
    have hx4 : 1 / 4 ≤ ‖x‖ / 2 := by
      change 1 / 2 < ‖x‖ at hx
      linarith
    have hz : zetaBump r (‖x‖ / 2) = 0 := (zetaBump_props hr0 hr1).2.2.2.1 (‖x‖ / 2) hx4
    simp [hz]

private lemma cor13_ball_l2_add_le {ρ : ℝ} {f g : Euc 2 → ℝ}
    (hf : ContinuousOn f (Metric.closedBall (0 : Euc 2) ρ))
    (hg : ContinuousOn g (Metric.closedBall (0 : Euc 2) ρ)) :
    Real.sqrt (∫ x in Metric.ball (0 : Euc 2) ρ, (f x + g x) ^ 2) ≤
      Real.sqrt (∫ x in Metric.ball (0 : Euc 2) ρ, (f x) ^ 2) +
        Real.sqrt (∫ x in Metric.ball (0 : Euc 2) ρ, (g x) ^ 2) := by
  let B : Set (Euc 2) := Metric.ball (0 : Euc 2) ρ
  let K : Set (Euc 2) := Metric.closedBall (0 : Euc 2) ρ
  have hKc : IsCompact K := isCompact_closedBall (0 : Euc 2) ρ
  have hBK : B ⊆ K := Metric.ball_subset_closedBall
  have hf2 : IntegrableOn (fun x => (f x) ^ 2) B volume :=
    ((hf.pow 2).integrableOn_compact hKc).mono_set hBK
  have hg2 : IntegrableOn (fun x => (g x) ^ 2) B volume :=
    ((hg.pow 2).integrableOn_compact hKc).mono_set hBK
  have hfg : IntegrableOn (fun x => f x * g x) B volume :=
    ((hf.mul hg).integrableOn_compact hKc).mono_set hBK
  let Af : ℝ := Real.sqrt (∫ x in B, (f x) ^ 2)
  let Ag : ℝ := Real.sqrt (∫ x in B, (g x) ^ 2)
  have hAf0 : 0 ≤ Af := Real.sqrt_nonneg _
  have hAg0 : 0 ≤ Ag := Real.sqrt_nonneg _
  have hAf_sq : Af ^ 2 = ∫ x in B, (f x) ^ 2 :=
    Real.sq_sqrt (setIntegral_nonneg_of_ae (ae_of_all _ fun _ => sq_nonneg _))
  have hAg_sq : Ag ^ 2 = ∫ x in B, (g x) ^ 2 :=
    Real.sq_sqrt (setIntegral_nonneg_of_ae (ae_of_all _ fun _ => sq_nonneg _))
  have hcs_eps : ∀ ε : ℝ, 0 < ε → (∫ x in B, f x * g x) ≤ (Af + ε) * (Ag + ε) := by
    intro ε hε
    let a : ℝ := Af + ε
    let b : ℝ := Ag + ε
    have ha : 0 < a := by dsimp [a]; linarith
    have hb : 0 < b := by dsimp [b]; linarith
    have hab : 0 < 2 * a * b := by nlinarith
    have hint_lhs : IntegrableOn (fun x => (2 * a * b) * (f x * g x)) B volume :=
      hfg.const_mul (2 * a * b)
    have hint_rhs : IntegrableOn (fun x => b ^ 2 * (f x) ^ 2 + a ^ 2 * (g x) ^ 2) B volume :=
      (hf2.const_mul (b ^ 2)).add (hg2.const_mul (a ^ 2))
    have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_ball
      (fun x _ => by nlinarith [sq_nonneg (b * f x - a * g x)])
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add (hf2.const_mul (b ^ 2)) (hg2.const_mul (a ^ 2)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      ← hAf_sq, ← hAg_sq] at hmono
    have hbound : b ^ 2 * Af ^ 2 + a ^ 2 * Ag ^ 2 ≤ (2 * a * b) * (a * b) := by
      have h1 : Af ≤ a := by dsimp [a]; linarith
      have h2 : Ag ≤ b := by dsimp [b]; linarith
      have h1sq : Af ^ 2 ≤ a ^ 2 := by nlinarith
      have h2sq : Ag ^ 2 ≤ b ^ 2 := by nlinarith
      nlinarith [sq_nonneg a, sq_nonneg b]
    exact le_of_mul_le_mul_left (le_trans hmono hbound) hab
  have hcs : (∫ x in B, f x * g x) ≤ Af * Ag := by
    by_contra hlt
    push Not at hlt
    let D : ℝ := (∫ x in B, f x * g x) - Af * Ag
    have hD : 0 < D := by dsimp [D]; linarith
    let ε : ℝ := min (1 / 2) (D / (2 * (Af + Ag + 1)))
    have hden : 0 < 2 * (Af + Ag + 1) := by linarith
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hD hden)
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_D : ε ≤ D / (2 * (Af + Ag + 1)) := min_le_right _ _
    have hε_mul : ε * (2 * (Af + Ag + 1)) ≤ D := (le_div_iff₀ hden).1 hε_D
    have h1 := hcs_eps ε hε_pos
    nlinarith
  have hexp : (fun x : Euc 2 => (f x + g x) ^ 2) =
      fun x : Euc 2 => ((f x) ^ 2 + 2 * (f x * g x)) + (g x) ^ 2 := by
    funext x
    ring
  have hsum_le : (∫ x in B, (f x + g x) ^ 2) ≤ (Af + Ag) ^ 2 := by
    have h12 : IntegrableOn (fun x => (f x) ^ 2 + 2 * (f x * g x)) B volume :=
      hf2.add (hfg.const_mul 2)
    rw [hexp, MeasureTheory.integral_add h12 hg2,
      MeasureTheory.integral_add hf2 (hfg.const_mul 2),
      MeasureTheory.integral_const_mul, ← hAf_sq, ← hAg_sq]
    nlinarith
  have hs := Real.sqrt_le_sqrt hsum_le
  rwa [Real.sqrt_sq (by linarith)] at hs

/-- Consequence of Proposition 6.1 (`prop_single_scale`) on the `L²` norm of `v_per` over
`B_{32 r₀}(0)`. -/
private lemma single_scale_v_per_l2_lower (hPDE : ClassicalEllipticPDE) :
    ∃ η_ss : ℝ, 0 < η_ss ∧ η_ss < 1 / 8 ∧
    ∀ (L₀ : ℝ), 1 ≤ L₀ →
    ∀ (A₀ : Euc 2 → Mat 2),
      IsSmoothMat A₀ → IsHexPeriodic L₀ A₀ → IsD6Invariant A₀ →
      (∀ z, (A₀ z).IsSymm) → (∀ z, matOpNorm (A₀ z - 1) ≤ 1 / 8) →
    ∀ (η r₀ : ℝ), 0 < η → η ≤ η_ss → 0 < r₀ → r₀ < (2 : ℝ) ^ (-(100 : ℤ)) →
      ∃ (α_pos : ℝ) (C' : ℝ),
        (1 / 2 : ℝ) * η ≤ 1 - α_pos ∧ 1 - α_pos ≤ 2 * η ∧ 0 < C' ∧
        ∀ (R : ℝ), 4 * L₀ < R →
          let A_per : Euc 2 → Mat 2 :=
            fun x => A₀ (R • x) + η • (zetaBump r₀ (‖x‖ / 2) • radialMatVec x)
          ∀ (v_per : Euc 2 → ℝ),
            ContDiffOn ℝ ∞ v_per (Metric.closedBall (0 : Euc 2) 1) →
            IsClassicalEllipticSol A_per (Metric.ball (0 : Euc 2) 1) v_per →
            (∀ x ∈ Metric.sphere (0 : Euc 2) 1, v_per x = x 0) →
            C' * Real.sqrt (L₀ / R) ≤
              (2 : ℝ) ^ (-(11 : ℤ)) *
                Real.sqrt (volume (Metric.ball (0 : Euc 2) (32 * r₀))).toReal * r₀ ^ 2 →
            (2 : ℝ) ^ (-(10 : ℤ)) *
              Real.sqrt (volume (Metric.ball (0 : Euc 2) (32 * r₀))).toReal * r₀ ^ α_pos ≤
              Real.sqrt (∫ x in Metric.ball (0 : Euc 2) (32 * r₀), (v_per x) ^ 2) := by
  obtain ⟨η_ss, hη_ss_pos, hη_ss_lt, h_ss⟩ := prop_single_scale hPDE
  refine ⟨η_ss, hη_ss_pos, hη_ss_lt, ?_⟩
  intro L₀ hL₀ A₀ hA₀_s hA₀_p hA₀_d6 hA₀_sym hA₀_op η r₀ hη0 hη_le hr0 hr1
  obtain ⟨α_pos, v_hom, C', hv_hom_c, hα1, hα2, hC', h_low, h_err⟩ :=
    h_ss L₀ hL₀ A₀ hA₀_s hA₀_p hA₀_d6 hA₀_sym hA₀_op η r₀ hη0 hη_le hr0 hr1
  refine ⟨α_pos, C', hα1, hα2, hC', ?_⟩
  intro R hR A_per v_per hv_per_c hv_per_sol hv_per_bdry hC_bound
  let ρ : ℝ := 32 * r₀
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hr0_lt1 : r₀ < 1 := lt_trans hr1 (by norm_num)
  have hρ_lt1 : ρ < 1 := by
    have hnum : (32 : ℝ) * (2 : ℝ) ^ (-(100 : ℤ)) < 1 := by norm_num
    have hmul : (32 : ℝ) * r₀ < (32 : ℝ) * (2 : ℝ) ^ (-(100 : ℤ)) :=
      mul_lt_mul_of_pos_left hr1 (by norm_num)
    exact lt_trans hmul hnum
  have hV_pos : 0 < (volume (Metric.ball (0 : Euc 2) ρ)).toReal :=
    ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume (0 : Euc 2) hρ_pos))
      MeasureTheory.measure_ball_lt_top.ne
  have h_l2_err : ballL2Norm 1 (fun x => v_per x - v_hom x) ≤
      (2 : ℝ) ^ (-(11 : ℤ)) * Real.sqrt (volume (Metric.ball (0 : Euc 2) ρ)).toReal *
        r₀ ^ α_pos := by
    have h1 := le_trans (h_err R hR v_per hv_per_c hv_per_sol hv_per_bdry) hC_bound
    have hα_lt2 : α_pos < 2 := by linarith
    have hrpow_le : r₀ ^ 2 ≤ r₀ ^ α_pos := by
      have hr2 : r₀ ^ (2 : ℕ) = r₀ ^ (2 : ℝ) := (Real.rpow_natCast r₀ 2).symm
      rw [hr2]
      exact (Real.rpow_lt_rpow_of_exponent_gt hr0 hr0_lt1 hα_lt2).le
    exact le_trans h1 (mul_le_mul_of_nonneg_left hrpow_le
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have hdiff_int1 : IntegrableOn (fun x : Euc 2 => (v_per x - v_hom x) ^ 2)
      (Metric.ball (0 : Euc 2) 1) volume :=
    (((hv_per_c.continuousOn.sub hv_hom_c.continuousOn).pow 2).integrableOn_compact
      (isCompact_closedBall (0 : Euc 2) 1)).mono_set Metric.ball_subset_closedBall
  have hsub_err : Real.sqrt (∫ x in Metric.ball (0 : Euc 2) ρ, (v_per x - v_hom x) ^ 2) ≤
      (2 : ℝ) ^ (-(11 : ℤ)) * Real.sqrt (volume (Metric.ball (0 : Euc 2) ρ)).toReal *
        r₀ ^ α_pos := by
    refine le_trans ?_ h_l2_err
    unfold ballL2Norm
    refine Real.sqrt_le_sqrt ?_
    exact setIntegral_mono_set hdiff_int1 (ae_of_all _ fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall (Metric.ball_subset_ball hρ_lt1.le))
  have hhom_l2 : (2 : ℝ) ^ (-(9 : ℤ)) * Real.sqrt (volume (Metric.ball (0 : Euc 2) ρ)).toReal *
      r₀ ^ α_pos ≤ Real.sqrt (∫ x in Metric.ball (0 : Euc 2) ρ, (v_hom x) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left h_low
      (Real.sqrt_nonneg (volume (Metric.ball (0 : Euc 2) ρ)).toReal)
    rw [Real.sqrt_mul (inv_pos.2 hV_pos).le, Real.sqrt_inv] at hmul
    have hs_ne : Real.sqrt (volume (Metric.ball (0 : Euc 2) ρ)).toReal ≠ 0 :=
      (Real.sqrt_pos.2 hV_pos).ne'
    have hrhs : Real.sqrt (volume (Metric.ball (0 : Euc 2) ρ)).toReal *
        ((Real.sqrt (volume (Metric.ball (0 : Euc 2) ρ)).toReal)⁻¹ *
          Real.sqrt (∫ x in Metric.ball (0 : Euc 2) ρ, (v_hom x) ^ 2)) =
        Real.sqrt (∫ x in Metric.ball (0 : Euc 2) ρ, (v_hom x) ^ 2) := by
      rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
    rw [hrhs] at hmul
    linarith
  have hKsub : Metric.closedBall (0 : Euc 2) ρ ⊆ Metric.closedBall (0 : Euc 2) 1 :=
    Metric.closedBall_subset_closedBall hρ_lt1.le
  have hadd := cor13_ball_l2_add_le (hv_per_c.continuousOn.mono hKsub)
    ((hv_hom_c.continuousOn.sub hv_per_c.continuousOn).mono hKsub)
  have hsum_eq : (fun x : Euc 2 => (v_per x + (v_hom x - v_per x)) ^ 2) =
      fun x : Euc 2 => (v_hom x) ^ 2 := by funext x; ring
  have hsub_eq : (fun x : Euc 2 => (v_hom x - v_per x) ^ 2) =
      fun x : Euc 2 => (v_per x - v_hom x) ^ 2 := by funext x; ring
  dsimp only [Pi.sub_apply] at hadd
  rw [hsum_eq, hsub_eq] at hadd
  have hnonneg : 0 ≤ Real.sqrt (volume (Metric.ball (0 : Euc 2) ρ)).toReal * r₀ ^ α_pos :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hr0.le _)
  have hnum : (2 : ℝ) ^ (-(10 : ℤ)) + (2 : ℝ) ^ (-(11 : ℤ)) ≤ (2 : ℝ) ^ (-(9 : ℤ)) := by norm_num
  have hcomb : ((2 : ℝ) ^ (-(10 : ℤ)) + (2 : ℝ) ^ (-(11 : ℤ))) *
      (Real.sqrt (volume (Metric.ball (0 : Euc 2) ρ)).toReal * r₀ ^ α_pos) ≤
      (2 : ℝ) ^ (-(9 : ℤ)) *
      (Real.sqrt (volume (Metric.ball (0 : Euc 2) ρ)).toReal * r₀ ^ α_pos) :=
    mul_le_mul_of_nonneg_right hnum hnonneg
  linarith

/-! ### Smoothness, IBP, Maximum Principle, Energy, and Rescaling Helpers on `B_1(0)` -/

private lemma infty_add_one_le_infty : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  rw [← WithTop.coe_add]
  exact WithTop.coe_le_coe.mpr le_top

private lemma gradVec_contDiffOn_open {U : Set (Euc 2)} (hU : IsOpen U) {u : Euc 2 → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (gradVec u) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ u) U :=
    hu.fderiv_of_isOpen hU infty_add_one_le_infty
  refine contDiffOn_piLp' 2 fun i => ?_
  change ContDiffOn ℝ ∞ (fun y => fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ))) U
  exact hfd.clm_apply contDiffOn_const

private lemma fluxVec_contDiffOn_open {U : Set (Euc 2)} (hU : IsOpen U)
    {A : Euc 2 → Mat 2} (hA : IsSmoothMat A) {u : Euc 2 → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (fluxVec A u) U := by
  have hg : ContDiffOn ℝ ∞ (gradVec u) U := gradVec_contDiffOn_open hU hu
  refine contDiffOn_piLp' 2 fun k => ?_
  have hcoord : (fun y : Euc 2 => fluxVec A u y k) =
      fun y : Euc 2 => A y k 0 * (gradVec u y) 0 + A y k 1 * (gradVec u y) 1 := by
    funext y
    exact toEuclideanLin_coord (A y) (gradVec u y) k
  rw [hcoord]
  exact (((hA k 0).contDiffOn.mul ((contDiffOn_piLp 2).mp hg 0)).add
    ((hA k 1).contDiffOn.mul ((contDiffOn_piLp 2).mp hg 1)))

private lemma gradVec_cont_and_bdd_ball1 {u : Euc 2 → ℝ}
    (hu : ContDiffOn ℝ ∞ u (Metric.closedBall (0 : Euc 2) 1)) :
    ContinuousOn (gradVec u) (Metric.ball (0 : Euc 2) 1) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Metric.ball (0 : Euc 2) 1, ‖gradVec u y‖ ≤ M := by
  let B := Metric.ball (0 : Euc 2) 1
  let K := Metric.closedBall (0 : Euc 2) 1
  have hgrad_cont : ContinuousOn (gradVec u) B :=
    (gradVec_contDiffOn_open Metric.isOpen_ball (hu.mono Metric.ball_subset_closedBall)).continuousOn
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hK_uniq : UniqueDiffOn ℝ K := by
    refine uniqueDiffOn_convex (convex_closedBall (0 : Euc 2) 1) ⟨0, ?_⟩
    exact interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)
  have hfw_cont : ContinuousOn (fun y => ‖fderivWithin ℝ u K y‖) K :=
    (hu.continuousOn_fderivWithin hK_uniq h1).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Euc 2) 1).bddAbove_image hfw_cont
  let M : ℝ := max 0 (2 * M₀)
  refine ⟨hgrad_cont, M, le_max_left _ _, fun y hy => ?_⟩
  have hK_nhds : K ∈ 𝓝 y :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy) Metric.ball_subset_closedBall
  have hfw_eq : fderiv ℝ u y = fderivWithin ℝ u K y :=
    (fderivWithin_of_mem_nhds hK_nhds).symm
  have hnorm_fd : ‖fderiv ℝ u y‖ ≤ M₀ := by
    rw [hfw_eq]
    exact hM₀ ⟨y, Metric.ball_subset_closedBall hy, rfl⟩
  have hM₀_nonneg : 0 ≤ M₀ := le_trans (norm_nonneg _) hnorm_fd
  have hc : ∀ i : Fin 2, |(gradVec u y) i| ≤ M₀ := fun i => by
    have hi : (gradVec u y) i = fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ)) := rfl
    rw [hi, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ))‖
        ≤ ‖fderiv ℝ u y‖ * ‖(EuclideanSpace.single i (1 : ℝ) : Euc 2)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ u y‖ := by rw [norm_single_fin2, mul_one]
      _ ≤ M₀ := hnorm_fd
  have hsq : ‖gradVec u y‖ ^ 2 ≤ (2 * M₀) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 : (gradVec u y 0) ^ 2 ≤ M₀ ^ 2 := by
      rw [← sq_abs (gradVec u y 0)]
      nlinarith [hc 0, abs_nonneg (gradVec u y 0)]
    have h1' : (gradVec u y 1) ^ 2 ≤ M₀ ^ 2 := by
      rw [← sq_abs (gradVec u y 1)]
      nlinarith [hc 1, abs_nonneg (gradVec u y 1)]
    nlinarith
  have h2M : ‖gradVec u y‖ ≤ 2 * M₀ := by
    nlinarith [norm_nonneg (gradVec u y)]
  exact le_trans h2M (le_max_right _ _)

private lemma gradVec_sub_at {u v : Euc 2 → ℝ} {y : Euc 2}
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    gradVec (fun z => u z - v z) y = gradVec u y - gradVec v y := by
  have hfd : fderiv ℝ (fun z => u z - v z) y = fderiv ℝ u y - fderiv ℝ v y :=
    (hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv
  ext i
  change fderiv ℝ (fun z => u z - v z) y (EuclideanSpace.single i (1 : ℝ)) =
    fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ)) -
      fderiv ℝ v y (EuclideanSpace.single i (1 : ℝ))
  rw [hfd, sub_apply]

private lemma gradVec_comp_smul_at {u : Euc 2 → ℝ} (c : ℝ) {y : Euc 2}
    (hu : DifferentiableAt ℝ u (c • y)) :
    gradVec (fun z => u (c • z)) y = c • gradVec u (c • y) := by
  have h1 : HasFDerivAt (fun z : Euc 2 => c • z)
      (c • ContinuousLinearMap.id ℝ (Euc 2)) y :=
    (hasFDerivAt_id y).const_smul c
  have h2 : HasFDerivAt (fun z : Euc 2 => u (c • z))
      ((fderiv ℝ u (c • y)).comp (c • ContinuousLinearMap.id ℝ (Euc 2))) y :=
    hu.hasFDerivAt.comp y h1
  ext i
  change fderiv ℝ (fun z => u (c • z)) y (EuclideanSpace.single i (1 : ℝ)) =
    c * fderiv ℝ u (c • y) (EuclideanSpace.single i (1 : ℝ))
  rw [h2.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

private lemma dirichlet_ball1_gradNorm_le
    {A : Euc 2 → Mat 2} (hA_s : IsSmoothMat A) (hA_ell : IsSymmElliptic A (1 / 2) 2)
    {u : Euc 2 → ℝ}
    (hu_c : ContDiffOn ℝ ∞ u (Metric.closedBall (0 : Euc 2) 1))
    (hu_sol : IsClassicalEllipticSol A (Metric.ball (0 : Euc 2) 1) u)
    (hu_bdry : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, u x = x 0) :
    ballL2GradNorm 1 u ≤ 2 * Real.sqrt Real.pi := by
  let B₁ := Metric.ball (0 : Euc 2) 1
  let v_lin : Euc 2 → ℝ := fun x => x 0
  have hv_clm : v_lin = ⇑(EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ) := rfl
  have hv_c : ContDiffOn ℝ ∞ v_lin (Metric.closedBall (0 : Euc 2) 1) := by
    rw [hv_clm]
    exact (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.contDiffOn
  have hv_grad_sq : ∀ y : Euc 2, ‖gradVec v_lin y‖ ^ 2 = 1 := fun y => by
    have hfd : fderiv ℝ v_lin y = (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ) := by
      rw [hv_clm]
      exact (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).fderiv
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (fderiv ℝ v_lin y (EuclideanSpace.single 0 (1 : ℝ))) ^ 2 +
      (fderiv ℝ v_lin y (EuclideanSpace.single 1 (1 : ℝ))) ^ 2 = 1
    rw [hfd]
    norm_num [PiLp.single_apply]
  have henergy := dirichlet_ball_energy_min zero_lt_one hA_s hA_ell hu_c hv_c hu_sol hu_bdry
  obtain ⟨hgrad_cont, M, hM0, hgrad_bdd⟩ := gradVec_cont_and_bdd_ball1 hu_c
  have hint_u_norm : IntegrableOn (fun y => (1 / 2 : ℝ) * ‖gradVec u y‖ ^ 2) B₁ volume := by
    refine IntegrableOn.of_bound measure_ball_lt_top
      ((continuousOn_const.mul (hgrad_cont.norm.pow 2)).aestronglyMeasurable measurableSet_ball)
      ((1 / 2 : ℝ) * M ^ 2)
      (ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h := hgrad_bdd y hy
    nlinarith [norm_nonneg (gradVec u y)]
  have hquad_u_cont : ContinuousOn (fun y => quadForm (A y) (gradVec u y)) B₁ := by
    have hq_eq : (fun y => quadForm (A y) (gradVec u y)) = fun y =>
        A y 0 0 * (gradVec u y) 0 * (gradVec u y) 0 +
        A y 0 1 * (gradVec u y) 0 * (gradVec u y) 1 +
        A y 1 0 * (gradVec u y) 1 * (gradVec u y) 0 +
        A y 1 1 * (gradVec u y) 1 * (gradVec u y) 1 := by
      funext y; unfold quadForm; simp [Fin.sum_univ_two]; ring
    rw [hq_eq]
    have hg0 : ContinuousOn (fun y => (gradVec u y) 0) B₁ :=
      (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).continuous.comp_continuousOn hgrad_cont
    have hg1 : ContinuousOn (fun y => (gradVec u y) 1) B₁ :=
      (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).continuous.comp_continuousOn hgrad_cont
    exact (((((hA_s 0 0).continuous.continuousOn.mul hg0).mul hg0).add
      (((hA_s 0 1).continuous.continuousOn.mul hg0).mul hg1)).add
      (((hA_s 1 0).continuous.continuousOn.mul hg1).mul hg0)).add
      (((hA_s 1 1).continuous.continuousOn.mul hg1).mul hg1)
  have hint_quad_u : IntegrableOn (fun y => quadForm (A y) (gradVec u y)) B₁ volume := by
    refine IntegrableOn.of_bound measure_ball_lt_top
      (hquad_u_cont.aestronglyMeasurable measurableSet_ball)
      (2 * M ^ 2)
      (ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_)
    have h1 := (hA_ell.2 y (gradVec u y)).1
    have h2 := (hA_ell.2 y (gradVec u y)).2
    have h3 := hgrad_bdd y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) h1)]
    nlinarith [norm_nonneg (gradVec u y)]
  obtain ⟨hvgrad_cont, _, _, _⟩ := gradVec_cont_and_bdd_ball1 hv_c
  have hquad_v_cont : ContinuousOn (fun y => quadForm (A y) (gradVec v_lin y)) B₁ := by
    have hq_eq : (fun y => quadForm (A y) (gradVec v_lin y)) = fun y =>
        A y 0 0 * (gradVec v_lin y) 0 * (gradVec v_lin y) 0 +
        A y 0 1 * (gradVec v_lin y) 0 * (gradVec v_lin y) 1 +
        A y 1 0 * (gradVec v_lin y) 1 * (gradVec v_lin y) 0 +
        A y 1 1 * (gradVec v_lin y) 1 * (gradVec v_lin y) 1 := by
      funext y; unfold quadForm; simp [Fin.sum_univ_two]; ring
    rw [hq_eq]
    have hg0 : ContinuousOn (fun y => (gradVec v_lin y) 0) B₁ :=
      (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).continuous.comp_continuousOn hvgrad_cont
    have hg1 : ContinuousOn (fun y => (gradVec v_lin y) 1) B₁ :=
      (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).continuous.comp_continuousOn hvgrad_cont
    exact (((((hA_s 0 0).continuous.continuousOn.mul hg0).mul hg0).add
      (((hA_s 0 1).continuous.continuousOn.mul hg0).mul hg1)).add
      (((hA_s 1 0).continuous.continuousOn.mul hg1).mul hg0)).add
      (((hA_s 1 1).continuous.continuousOn.mul hg1).mul hg1)
  have hint_quad_v : IntegrableOn (fun y => quadForm (A y) (gradVec v_lin y)) B₁ volume := by
    refine IntegrableOn.of_bound measure_ball_lt_top
      (hquad_v_cont.aestronglyMeasurable measurableSet_ball)
      (2 : ℝ)
      (ae_restrict_of_forall_mem measurableSet_ball fun y _ => ?_)
    have h1 := (hA_ell.2 y (gradVec v_lin y)).1
    have h2 := (hA_ell.2 y (gradVec v_lin y)).2
    rw [hv_grad_sq y] at h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hle1 : (1 / 2 : ℝ) * (∫ y in B₁, ‖gradVec u y‖ ^ 2) ≤
      ∫ y in B₁, quadForm (A y) (gradVec u y) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint_u_norm hint_quad_u measurableSet_ball
      fun y _ => (hA_ell.2 y (gradVec u y)).1
  have hle2 : (∫ y in B₁, quadForm (A y) (gradVec v_lin y)) ≤ 2 * Real.pi := by
    have hconst : IntegrableOn (fun _ : Euc 2 => (2 : ℝ)) B₁ volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    calc (∫ y in B₁, quadForm (A y) (gradVec v_lin y))
        ≤ ∫ _ in B₁, (2 : ℝ) := setIntegral_mono_on hint_quad_v hconst measurableSet_ball
            fun y _ => by
              have h2 := (hA_ell.2 y (gradVec v_lin y)).2
              rw [hv_grad_sq y] at h2
              linarith
      _ = 2 * Real.pi := by
          rw [setIntegral_const, MeasureTheory.measureReal_def,
            (volume_ball_two_toReal zero_lt_one).1, smul_eq_mul]
          ring
  have hint_le : (∫ y in B₁, ‖gradVec u y‖ ^ 2) ≤ (2 * Real.sqrt Real.pi) ^ 2 := by
    have hpi : (2 * Real.sqrt Real.pi) ^ 2 = 4 * Real.pi := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
      ring
    rw [hpi]
    linarith
  calc ballL2GradNorm 1 u
      ≤ Real.sqrt ((2 * Real.sqrt Real.pi) ^ 2) := Real.sqrt_le_sqrt hint_le
    _ = 2 * Real.sqrt Real.pi := Real.sqrt_sq (by positivity)

private lemma ibp_flux_diff_zero_ball1
    {A₁ A₂ : Euc 2 → Mat 2} (hA₁ : IsSmoothMat A₁) (hA₂ : IsSmoothMat A₂)
    {u₁ u₂ : Euc 2 → ℝ}
    (hu₁_c : ContDiffOn ℝ ∞ u₁ (Metric.closedBall (0 : Euc 2) 1))
    (hu₂_c : ContDiffOn ℝ ∞ u₂ (Metric.closedBall (0 : Euc 2) 1))
    (hu₁_sol : IsClassicalEllipticSol A₁ (Metric.ball (0 : Euc 2) 1) u₁)
    (hu₂_sol : IsClassicalEllipticSol A₂ (Metric.ball (0 : Euc 2) 1) u₂)
    (hbdry : ∀ y ∈ Metric.sphere (0 : Euc 2) 1, u₁ y = u₂ y) :
    (∫ y in Metric.ball (0 : Euc 2) 1,
      inner ℝ (fluxVec A₁ u₁ y - fluxVec A₂ u₂ y)
        (gradVec (fun z => u₁ z - u₂ z) y)) = 0 := by
  let B₁ := Metric.ball (0 : Euc 2) 1
  let K₁ := Metric.closedBall (0 : Euc 2) 1
  let w : Euc 2 → ℝ := fun z => u₁ z - u₂ z
  let F : Euc 2 → Euc 2 := fun z => fluxVec A₁ u₁ z - fluxVec A₂ u₂ z
  have hw_c : ContDiffOn ℝ ∞ w K₁ := hu₁_c.sub hu₂_c
  have hw_open : ContDiffOn ℝ ∞ w B₁ := hu₁_sol.1.sub hu₂_sol.1
  have hw_bdry : ∀ y ∈ Metric.sphere (0 : Euc 2) 1, w y = 0 :=
    fun y hy => sub_eq_zero.mpr (hbdry y hy)
  have hF₁_open : ContDiffOn ℝ ∞ (fluxVec A₁ u₁) B₁ :=
    fluxVec_contDiffOn_open Metric.isOpen_ball hA₁ hu₁_sol.1
  have hF₂_open : ContDiffOn ℝ ∞ (fluxVec A₂ u₂) B₁ :=
    fluxVec_contDiffOn_open Metric.isOpen_ball hA₂ hu₂_sol.1
  have hF_open : ContDiffOn ℝ ∞ F B₁ := hF₁_open.sub hF₂_open
  have hdiv_F : ∀ y ∈ B₁, divVec F y = 0 := by
    intro y hy
    have hmem : B₁ ∈ 𝓝 y := Metric.isOpen_ball.mem_nhds hy
    have h1 : ∀ i : Fin 2, DifferentiableAt ℝ (fun z => fluxVec A₁ u₁ z i) y := fun i =>
      (((contDiffOn_piLp 2).mp hF₁_open i).differentiableOn (by simp) y hy).differentiableAt hmem
    have h2 : ∀ i : Fin 2, DifferentiableAt ℝ (fun z => fluxVec A₂ u₂ z i) y := fun i =>
      (((contDiffOn_piLp 2).mp hF₂_open i).differentiableOn (by simp) y hy).differentiableAt hmem
    have hsub : divVec F y = divVec (fluxVec A₁ u₁) y - divVec (fluxVec A₂ u₂) y := by
      unfold divVec
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfd : fderiv ℝ (fun z => fluxVec A₁ u₁ z i - fluxVec A₂ u₂ z i) y =
          fderiv ℝ (fun z => fluxVec A₁ u₁ z i) y -
            fderiv ℝ (fun z => fluxVec A₂ u₂ z i) y :=
        ((h1 i).hasFDerivAt.sub (h2 i).hasFDerivAt).fderiv
      change fderiv ℝ (fun z => fluxVec A₁ u₁ z i - fluxVec A₂ u₂ z i) y
          (EuclideanSpace.single i (1 : ℝ)) = _
      rw [hfd, sub_apply]
    rw [hsub, hu₁_sol.2 y hy, hu₂_sol.2 y hy, sub_self]
  let ρ : ℕ → ℝ := fun k => 1 - ((k : ℝ) + 2)⁻¹
  have hρ_bounds : ∀ k : ℕ, 1 / 2 ≤ ρ k ∧ ρ k < 1 := fun k => by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv_pos : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by linarith)
    have hinv_le : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    exact ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩
  let φ : ℕ → Euc 2 → ℝ := fun k y => w ((ρ k)⁻¹ • y)
  have hibp_k : ∀ k : ℕ,
      (∫ y in Metric.ball (0 : Euc 2) (ρ k), inner ℝ (F y) (gradVec (φ k) y)) = 0 := by
    intro k
    have hρ_pos : 0 < ρ k := lt_of_lt_of_le (by norm_num) (hρ_bounds k).1
    have hρ_lt1 : ρ k < 1 := (hρ_bounds k).2
    have hK_sub : Metric.closedBall (0 : Euc 2) (ρ k) ⊆ B₁ := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hy hρ_lt1
    have hF_ck : ContDiffOn ℝ ∞ F (Metric.closedBall (0 : Euc 2) (ρ k)) :=
      hF_open.mono hK_sub
    have hmaps : Set.MapsTo (fun y : Euc 2 => (ρ k)⁻¹ • y)
        (Metric.closedBall (0 : Euc 2) (ρ k)) K₁ := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
      exact (inv_mul_le_iff₀ hρ_pos).mpr (by linarith)
    have hφ_ck : ContDiffOn ℝ ∞ (φ k) (Metric.closedBall (0 : Euc 2) (ρ k)) :=
      hw_c.comp (contDiff_const_smul (ρ k)⁻¹).contDiffOn hmaps
    have hφ_bdry : ∀ y ∈ Metric.sphere (0 : Euc 2) (ρ k), φ k y = 0 := by
      intro y hy
      apply hw_bdry ((ρ k)⁻¹ • y)
      rw [Metric.mem_sphere, dist_zero_right] at hy ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos), hy,
        inv_mul_cancel₀ hρ_pos.ne']
    have hibp := ibp_ball2 hρ_pos hF_ck hφ_ck hφ_bdry
    have hzero : (∫ y in Metric.ball (0 : Euc 2) (ρ k), divVec F y * φ k y) = 0 := by
      have hcongr : (∫ y in Metric.ball (0 : Euc 2) (ρ k), divVec F y * φ k y) =
          ∫ _ in Metric.ball (0 : Euc 2) (ρ k), (0 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
        rw [hdiv_F y (hK_sub (Metric.ball_subset_closedBall hy)), zero_mul]
      rw [hcongr, setIntegral_const, smul_zero]
    linarith
  obtain ⟨_, M₁, hM₁0, hgrad₁_bdd⟩ := gradVec_cont_and_bdd_ball1 hu₁_c
  obtain ⟨_, M₂, hM₂0, hgrad₂_bdd⟩ := gradVec_cont_and_bdd_ball1 hu₂_c
  obtain ⟨hgrad_w_cont, Mw, hMw0, hgrad_w_bdd⟩ := gradVec_cont_and_bdd_ball1 hw_c
  obtain ⟨NA₁, hNA₁⟩ := (isCompact_closedBall (0 : Euc 2) 1).bddAbove_image
    ((continuous_const.mul (((((hA₁ 0 0).continuous.abs.add (hA₁ 0 1).continuous.abs).add
      (hA₁ 1 0).continuous.abs).add (hA₁ 1 1).continuous.abs))).continuousOn)
  obtain ⟨NA₂, hNA₂⟩ := (isCompact_closedBall (0 : Euc 2) 1).bddAbove_image
    ((continuous_const.mul (((((hA₂ 0 0).continuous.abs.add (hA₂ 0 1).continuous.abs).add
      (hA₂ 1 0).continuous.abs).add (hA₂ 1 1).continuous.abs))).continuousOn)
  have hF_bdd : ∀ y ∈ B₁, ‖F y‖ ≤ max 0 NA₁ * M₁ + max 0 NA₂ * M₂ := by
    intro y hy
    have hyK : y ∈ K₁ := Metric.ball_subset_closedBall hy
    have hop₁ : matOpNorm (A₁ y) ≤ max 0 NA₁ := by
      have hb : matOpNorm (A₁ y) ≤ 2 * (|A₁ y 0 0| + |A₁ y 0 1| + |A₁ y 1 0| + |A₁ y 1 1|) := by
        refine matOpNorm_le_two_mul_of_abs_entry_le (A₁ y) (by positivity) fun k l => ?_
        rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases l with rfl | rfl <;>
          linarith [abs_nonneg (A₁ y 0 0), abs_nonneg (A₁ y 0 1),
            abs_nonneg (A₁ y 1 0), abs_nonneg (A₁ y 1 1)]
      exact le_trans hb (le_trans (hNA₁ ⟨y, hyK, rfl⟩) (le_max_right _ _))
    have hop₂ : matOpNorm (A₂ y) ≤ max 0 NA₂ := by
      have hb : matOpNorm (A₂ y) ≤ 2 * (|A₂ y 0 0| + |A₂ y 0 1| + |A₂ y 1 0| + |A₂ y 1 1|) := by
        refine matOpNorm_le_two_mul_of_abs_entry_le (A₂ y) (by positivity) fun k l => ?_
        rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases l with rfl | rfl <;>
          linarith [abs_nonneg (A₂ y 0 0), abs_nonneg (A₂ y 0 1),
            abs_nonneg (A₂ y 1 0), abs_nonneg (A₂ y 1 1)]
      exact le_trans hb (le_trans (hNA₂ ⟨y, hyK, rfl⟩) (le_max_right _ _))
    have hf₁ : ‖fluxVec A₁ u₁ y‖ ≤ max 0 NA₁ * M₁ := by
      calc ‖fluxVec A₁ u₁ y‖
          = ‖(Matrix.toEuclideanLin (A₁ y)).toContinuousLinearMap (gradVec u₁ y)‖ := rfl
        _ ≤ matOpNorm (A₁ y) * ‖gradVec u₁ y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ max 0 NA₁ * M₁ := mul_le_mul hop₁ (hgrad₁_bdd y hy) (norm_nonneg _) (le_max_left _ _)
    have hf₂ : ‖fluxVec A₂ u₂ y‖ ≤ max 0 NA₂ * M₂ := by
      calc ‖fluxVec A₂ u₂ y‖
          = ‖(Matrix.toEuclideanLin (A₂ y)).toContinuousLinearMap (gradVec u₂ y)‖ := rfl
        _ ≤ matOpNorm (A₂ y) * ‖gradVec u₂ y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ max 0 NA₂ * M₂ := mul_le_mul hop₂ (hgrad₂_bdd y hy) (norm_nonneg _) (le_max_left _ _)
    calc ‖F y‖
        ≤ ‖fluxVec A₁ u₁ y‖ + ‖fluxVec A₂ u₂ y‖ := norm_sub_le _ _
      _ ≤ max 0 NA₁ * M₁ + max 0 NA₂ * M₂ := add_le_add hf₁ hf₂
  let MF : ℝ := max 0 NA₁ * M₁ + max 0 NA₂ * M₂
  let G : ℕ → Euc 2 → ℝ := fun k y =>
    (Metric.ball (0 : Euc 2) (ρ k)).indicator
      (fun z => inner ℝ (F z) (gradVec (φ k) z)) y
  have hφ_grad : ∀ (k : ℕ) {y : Euc 2}, y ∈ Metric.ball (0 : Euc 2) (ρ k) →
      gradVec (φ k) y = (ρ k)⁻¹ • gradVec w ((ρ k)⁻¹ • y) := by
    intro k y hy
    have hρ_pos : 0 < ρ k := lt_of_lt_of_le (by norm_num) (hρ_bounds k).1
    have hy_scaled : (ρ k)⁻¹ • y ∈ B₁ := by
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
      exact (inv_mul_lt_iff₀ hρ_pos).mpr (by linarith)
    have hw_diff : DifferentiableAt ℝ w ((ρ k)⁻¹ • y) :=
      (hw_open.differentiableOn (by simp) _ hy_scaled).differentiableAt
        (Metric.isOpen_ball.mem_nhds hy_scaled)
    exact gradVec_comp_smul_at (ρ k)⁻¹ hw_diff
  have hG_int_zero : ∀ k : ℕ, (∫ y in B₁, G k y) = 0 := by
    intro k
    have hsub : Metric.ball (0 : Euc 2) (ρ k) ⊆ B₁ :=
      Metric.ball_subset_ball (hρ_bounds k).2.le
    dsimp only [G]
    rw [setIntegral_indicator measurableSet_ball, Set.inter_eq_self_of_subset_right hsub]
    exact hibp_k k
  have hG_meas : ∀ k : ℕ, AEStronglyMeasurable (G k) (volume.restrict B₁) := by
    intro k
    have hsub : Metric.ball (0 : Euc 2) (ρ k) ⊆ B₁ :=
      Metric.ball_subset_ball (hρ_bounds k).2.le
    dsimp only [G]
    rw [aestronglyMeasurable_indicator_iff measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball,
      Set.inter_eq_self_of_subset_left hsub]
    have hρ_pos : 0 < ρ k := lt_of_lt_of_le (by norm_num) (hρ_bounds k).1
    have hmaps_open : Set.MapsTo (fun y : Euc 2 => (ρ k)⁻¹ • y)
        (Metric.ball (0 : Euc 2) (ρ k)) B₁ := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
      exact (inv_mul_lt_iff₀ hρ_pos).mpr (by linarith)
    have hφ_open : ContDiffOn ℝ ∞ (φ k) (Metric.ball (0 : Euc 2) (ρ k)) :=
      hw_open.comp (contDiff_const_smul (ρ k)⁻¹).contDiffOn hmaps_open
    have hgrad_φ_cont : ContinuousOn (gradVec (φ k)) (Metric.ball (0 : Euc 2) (ρ k)) :=
      (gradVec_contDiffOn_open Metric.isOpen_ball hφ_open).continuousOn
    exact ((hF_open.continuousOn.mono hsub).inner hgrad_φ_cont).aestronglyMeasurable
      measurableSet_ball
  have hG_bound : ∀ k : ℕ, ∀ᵐ y ∂(volume.restrict B₁), ‖G k y‖ ≤ MF * (2 * Mw) := by
    intro k
    refine ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_
    dsimp only [G]
    by_cases hyk : y ∈ Metric.ball (0 : Euc 2) (ρ k)
    · rw [Set.indicator_of_mem hyk, hφ_grad k hyk]
      have hρ_pos : 0 < ρ k := lt_of_lt_of_le (by norm_num) (hρ_bounds k).1
      have hρ_inv_le : (ρ k)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hρ_pos (by norm_num)]
        linarith [(hρ_bounds k).1]
      have hy_scaled : (ρ k)⁻¹ • y ∈ B₁ := by
        rw [Metric.mem_ball, dist_zero_right] at hyk ⊢
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
        exact (inv_mul_lt_iff₀ hρ_pos).mpr (by linarith)
      have hgw_le : ‖(ρ k)⁻¹ • gradVec w ((ρ k)⁻¹ • y)‖ ≤ 2 * Mw := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
        exact mul_le_mul hρ_inv_le (hgrad_w_bdd _ hy_scaled) (norm_nonneg _) (by norm_num)
      calc ‖inner ℝ (F y) ((ρ k)⁻¹ • gradVec w ((ρ k)⁻¹ • y))‖
          ≤ ‖F y‖ * ‖(ρ k)⁻¹ • gradVec w ((ρ k)⁻¹ • y)‖ := norm_inner_le_norm _ _
        _ ≤ MF * (2 * Mw) :=
            mul_le_mul (hF_bdd y hy) hgw_le (norm_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hyk, norm_zero]
      positivity
  have hρ_tendsto : Tendsto ρ atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
      tendsto_atTop_mono (fun k : ℕ => show (k : ℝ) ≤ (k : ℝ) + 2 by linarith)
        tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h1
    simpa [ρ] using tendsto_const_nhds.sub h2
  have hG_lim : ∀ᵐ y ∂(volume.restrict B₁),
      Tendsto (fun k => G k y) atTop (𝓝 (inner ℝ (F y) (gradVec w y))) := by
    refine ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_
    have hy_norm : ‖y‖ < 1 := by simpa [B₁] using hy
    have hρ_inv_tendsto : Tendsto (fun k => (ρ k)⁻¹) atTop (𝓝 1) := by
      simpa using hρ_tendsto.inv₀ one_ne_zero
    have hsmul_tendsto : Tendsto (fun k => (ρ k)⁻¹ • y) atTop (𝓝 y) := by
      simpa using hρ_inv_tendsto.smul (tendsto_const_nhds (x := y))
    have hgw_at : ContinuousAt (gradVec w) y :=
      hgrad_w_cont.continuousAt (Metric.isOpen_ball.mem_nhds hy)
    have hgrad_tendsto :
        Tendsto (fun k => (ρ k)⁻¹ • gradVec w ((ρ k)⁻¹ • y)) atTop (𝓝 (gradVec w y)) := by
      simpa using hρ_inv_tendsto.smul (hgw_at.tendsto.comp hsmul_tendsto)
    have hinner_tendsto :
        Tendsto (fun k => inner ℝ (F y) ((ρ k)⁻¹ • gradVec w ((ρ k)⁻¹ • y)))
          atTop (𝓝 (inner ℝ (F y) (gradVec w y))) :=
      tendsto_const_nhds.inner hgrad_tendsto
    have hev_mem : ∀ᶠ k in atTop, y ∈ Metric.ball (0 : Euc 2) (ρ k) := by
      have hlt : ∀ᶠ k in atTop, ‖y‖ < ρ k :=
        hρ_tendsto.eventually (lt_mem_nhds hy_norm)
      filter_upwards [hlt] with k hk
      simpa using hk
    refine hinner_tendsto.congr' ?_
    filter_upwards [hev_mem] with k hk
    dsimp only [G]
    rw [Set.indicator_of_mem hk, hφ_grad k hk]
  have hconst_int : Integrable (fun _ : Euc 2 => MF * (2 * Mw)) (volume.restrict B₁) :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have htend := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ : Euc 2 => MF * (2 * Mw)) hG_meas hconst_int hG_bound hG_lim
  have hzero_tend : Tendsto (fun k => ∫ y in B₁, G k y) atTop (𝓝 0) := by
    simp_rw [hG_int_zero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique htend hzero_tend

private lemma dirichlet_ball1_perturbation_l2
    {A₁ A₂ : Euc 2 → Mat 2} (hA₁_s : IsSmoothMat A₁) (hA₂_s : IsSmoothMat A₂)
    (hA₁_ell : IsSymmElliptic A₁ (3 / 4) (5 / 4))
    (hA₂_ell : IsSymmElliptic A₂ (1 / 2) 2)
    {E : ℝ} (hE : 0 ≤ E)
    (hdiff : ∀ x ∈ Metric.ball (0 : Euc 2) 1, matOpNorm (A₁ x - A₂ x) ≤ E)
    {u₁ u₂ : Euc 2 → ℝ}
    (hu₁_c : ContDiffOn ℝ ∞ u₁ (Metric.closedBall (0 : Euc 2) 1))
    (hu₂_c : ContDiffOn ℝ ∞ u₂ (Metric.closedBall (0 : Euc 2) 1))
    (hu₁_sol : IsClassicalEllipticSol A₁ (Metric.ball (0 : Euc 2) 1) u₁)
    (hu₂_sol : IsClassicalEllipticSol A₂ (Metric.ball (0 : Euc 2) 1) u₂)
    (hu₁_bdry : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, u₁ x = x 0)
    (hu₂_bdry : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, u₂ x = x 0) :
    ballL2Norm 1 (fun x => u₁ x - u₂ x) ≤ 10 * E := by
  let B₁ := Metric.ball (0 : Euc 2) 1
  let w : Euc 2 → ℝ := fun x => u₁ x - u₂ x
  have hw_c : ContDiffOn ℝ ∞ w (Metric.closedBall (0 : Euc 2) 1) := hu₁_c.sub hu₂_c
  have hibp := ibp_flux_diff_zero_ball1 hA₁_s hA₂_s hu₁_c hu₂_c hu₁_sol hu₂_sol
    (fun y hy => by rw [hu₁_bdry y hy, hu₂_bdry y hy])
  have hpoint : ∀ y ∈ B₁,
      (3 / 8 : ℝ) * ‖gradVec w y‖ ^ 2 ≤
        inner ℝ (fluxVec A₁ u₁ y - fluxVec A₂ u₂ y) (gradVec w y) +
          (2 / 3 : ℝ) * E ^ 2 * ‖gradVec u₂ y‖ ^ 2 := by
    intro y hy
    have hmem : B₁ ∈ 𝓝 y := Metric.isOpen_ball.mem_nhds hy
    have hd₁ : DifferentiableAt ℝ u₁ y :=
      (hu₁_sol.1.differentiableOn (by simp) y hy).differentiableAt hmem
    have hd₂ : DifferentiableAt ℝ u₂ y :=
      (hu₂_sol.1.differentiableOn (by simp) y hy).differentiableAt hmem
    have hgw : gradVec w y = gradVec u₁ y - gradVec u₂ y := gradVec_sub_at hd₁ hd₂
    have hflux : fluxVec A₁ u₁ y - fluxVec A₂ u₂ y =
        Matrix.toEuclideanLin (A₁ y) (gradVec w y) +
          Matrix.toEuclideanLin (A₁ y - A₂ y) (gradVec u₂ y) := by
      unfold fluxVec
      rw [hgw, map_sub, map_sub, LinearMap.sub_apply]
      abel
    rw [hflux, inner_add_left, inner_toEuclideanLin_eq_quadForm]
    have hq_lo : (3 / 4 : ℝ) * ‖gradVec w y‖ ^ 2 ≤ quadForm (A₁ y) (gradVec w y) :=
      (hA₁_ell.2 y (gradVec w y)).1
    have herr : |inner ℝ (Matrix.toEuclideanLin (A₁ y - A₂ y) (gradVec u₂ y)) (gradVec w y)| ≤
        E * (‖gradVec u₂ y‖ * ‖gradVec w y‖) := by
      rw [← Real.norm_eq_abs]
      calc ‖inner ℝ (Matrix.toEuclideanLin (A₁ y - A₂ y) (gradVec u₂ y)) (gradVec w y)‖
          ≤ ‖Matrix.toEuclideanLin (A₁ y - A₂ y) (gradVec u₂ y)‖ * ‖gradVec w y‖ :=
            norm_inner_le_norm _ _
        _ ≤ (matOpNorm (A₁ y - A₂ y) * ‖gradVec u₂ y‖) * ‖gradVec w y‖ :=
            mul_le_mul_of_nonneg_right
              (ContinuousLinearMap.le_opNorm
                (Matrix.toEuclideanLin (A₁ y - A₂ y)).toContinuousLinearMap (gradVec u₂ y))
              (norm_nonneg _)
        _ ≤ (E * ‖gradVec u₂ y‖) * ‖gradVec w y‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hdiff y hy) (norm_nonneg _))
              (norm_nonneg _)
        _ = E * (‖gradVec u₂ y‖ * ‖gradVec w y‖) := by ring
    have hyoung : E * (‖gradVec u₂ y‖ * ‖gradVec w y‖) ≤
        (3 / 8 : ℝ) * ‖gradVec w y‖ ^ 2 + (2 / 3 : ℝ) * E ^ 2 * ‖gradVec u₂ y‖ ^ 2 := by
      nlinarith [sq_nonneg (‖gradVec w y‖ - (4 / 3 : ℝ) * E * ‖gradVec u₂ y‖)]
    have herr_lo := (abs_le.mp herr).1
    linarith
  obtain ⟨hgw_cont, Mw, _, hgw_bdd⟩ := gradVec_cont_and_bdd_ball1 hw_c
  obtain ⟨hg₂_cont, M₂, _, hg₂_bdd⟩ := gradVec_cont_and_bdd_ball1 hu₂_c
  obtain ⟨_, M₁, _, hg₁_bdd⟩ := gradVec_cont_and_bdd_ball1 hu₁_c
  have hint_lhs : IntegrableOn (fun y => (3 / 8 : ℝ) * ‖gradVec w y‖ ^ 2) B₁ volume := by
    refine IntegrableOn.of_bound measure_ball_lt_top
      ((continuousOn_const.mul (hgw_cont.norm.pow 2)).aestronglyMeasurable measurableSet_ball)
      ((3 / 8 : ℝ) * Mw ^ 2)
      (ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h := hgw_bdd y hy
    nlinarith [norm_nonneg (gradVec w y)]
  have hint_u2 : IntegrableOn (fun y => (2 / 3 : ℝ) * E ^ 2 * ‖gradVec u₂ y‖ ^ 2) B₁ volume := by
    refine IntegrableOn.of_bound measure_ball_lt_top
      ((continuousOn_const.mul (hg₂_cont.norm.pow 2)).aestronglyMeasurable measurableSet_ball)
      ((2 / 3 : ℝ) * E ^ 2 * M₂ ^ 2)
      (ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h := hg₂_bdd y hy
    have hsq : ‖gradVec u₂ y‖ ^ 2 ≤ M₂ ^ 2 := by nlinarith [norm_nonneg (gradVec u₂ y)]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hint_inner : IntegrableOn
      (fun y => inner ℝ (fluxVec A₁ u₁ y - fluxVec A₂ u₂ y) (gradVec w y)) B₁ volume := by
    have hF_cont : ContinuousOn (fun y => fluxVec A₁ u₁ y - fluxVec A₂ u₂ y) B₁ :=
      ((fluxVec_contDiffOn_open Metric.isOpen_ball hA₁_s hu₁_sol.1).sub
        (fluxVec_contDiffOn_open Metric.isOpen_ball hA₂_s hu₂_sol.1)).continuousOn
    obtain ⟨NA₁, hNA₁⟩ := (isCompact_closedBall (0 : Euc 2) 1).bddAbove_image
      ((continuous_const.mul (((((hA₁_s 0 0).continuous.abs.add (hA₁_s 0 1).continuous.abs).add
        (hA₁_s 1 0).continuous.abs).add (hA₁_s 1 1).continuous.abs))).continuousOn)
    obtain ⟨NA₂, hNA₂⟩ := (isCompact_closedBall (0 : Euc 2) 1).bddAbove_image
      ((continuous_const.mul (((((hA₂_s 0 0).continuous.abs.add (hA₂_s 0 1).continuous.abs).add
        (hA₂_s 1 0).continuous.abs).add (hA₂_s 1 1).continuous.abs))).continuousOn)
    refine IntegrableOn.of_bound measure_ball_lt_top
      ((hF_cont.inner hgw_cont).aestronglyMeasurable measurableSet_ball)
      ((max 0 NA₁ * M₁ + max 0 NA₂ * M₂) * Mw)
      (ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_)
    have hyK : y ∈ Metric.closedBall (0 : Euc 2) 1 := Metric.ball_subset_closedBall hy
    have hop₁ : matOpNorm (A₁ y) ≤ max 0 NA₁ := by
      have hb : matOpNorm (A₁ y) ≤ 2 * (|A₁ y 0 0| + |A₁ y 0 1| + |A₁ y 1 0| + |A₁ y 1 1|) := by
        refine matOpNorm_le_two_mul_of_abs_entry_le (A₁ y) (by positivity) fun k l => ?_
        rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases l with rfl | rfl <;>
          linarith [abs_nonneg (A₁ y 0 0), abs_nonneg (A₁ y 0 1),
            abs_nonneg (A₁ y 1 0), abs_nonneg (A₁ y 1 1)]
      exact le_trans hb (le_trans (hNA₁ ⟨y, hyK, rfl⟩) (le_max_right _ _))
    have hop₂ : matOpNorm (A₂ y) ≤ max 0 NA₂ := by
      have hb : matOpNorm (A₂ y) ≤ 2 * (|A₂ y 0 0| + |A₂ y 0 1| + |A₂ y 1 0| + |A₂ y 1 1|) := by
        refine matOpNorm_le_two_mul_of_abs_entry_le (A₂ y) (by positivity) fun k l => ?_
        rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases l with rfl | rfl <;>
          linarith [abs_nonneg (A₂ y 0 0), abs_nonneg (A₂ y 0 1),
            abs_nonneg (A₂ y 1 0), abs_nonneg (A₂ y 1 1)]
      exact le_trans hb (le_trans (hNA₂ ⟨y, hyK, rfl⟩) (le_max_right _ _))
    have hf₁ : ‖fluxVec A₁ u₁ y‖ ≤ max 0 NA₁ * M₁ := by
      calc ‖fluxVec A₁ u₁ y‖
          ≤ matOpNorm (A₁ y) * ‖gradVec u₁ y‖ := ContinuousLinearMap.le_opNorm
              (Matrix.toEuclideanLin (A₁ y)).toContinuousLinearMap _
        _ ≤ max 0 NA₁ * M₁ := mul_le_mul hop₁ (hg₁_bdd y hy) (norm_nonneg _) (le_max_left _ _)
    have hf₂ : ‖fluxVec A₂ u₂ y‖ ≤ max 0 NA₂ * M₂ := by
      calc ‖fluxVec A₂ u₂ y‖
          ≤ matOpNorm (A₂ y) * ‖gradVec u₂ y‖ := ContinuousLinearMap.le_opNorm
              (Matrix.toEuclideanLin (A₂ y)).toContinuousLinearMap _
        _ ≤ max 0 NA₂ * M₂ := mul_le_mul hop₂ (hg₂_bdd y hy) (norm_nonneg _) (le_max_left _ _)
    calc ‖inner ℝ (fluxVec A₁ u₁ y - fluxVec A₂ u₂ y) (gradVec w y)‖
        ≤ ‖fluxVec A₁ u₁ y - fluxVec A₂ u₂ y‖ * ‖gradVec w y‖ := norm_inner_le_norm _ _
      _ ≤ (max 0 NA₁ * M₁ + max 0 NA₂ * M₂) * Mw :=
          mul_le_mul (le_trans (norm_sub_le _ _) (add_le_add hf₁ hf₂)) (hgw_bdd y hy)
            (norm_nonneg _) (by positivity)
  have hint_mono := setIntegral_mono_on hint_lhs (hint_inner.add hint_u2)
    measurableSet_ball hpoint
  rw [integral_const_mul, integral_add' hint_inner hint_u2, hibp, zero_add,
    integral_const_mul] at hint_mono
  have hu2_energy := dirichlet_ball1_gradNorm_le hA₂_s hA₂_ell hu₂_c hu₂_sol hu₂_bdry
  have hu2_nonneg : 0 ≤ ∫ y in B₁, ‖gradVec u₂ y‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  have hu2_sq : (∫ y in B₁, ‖gradVec u₂ y‖ ^ 2) ≤ 4 * Real.pi := by
    unfold ballL2GradNorm at hu2_energy
    have hsq : (Real.sqrt (∫ y in B₁, ‖gradVec u₂ y‖ ^ 2)) ^ 2 ≤
        (2 * Real.sqrt Real.pi) ^ 2 := by
      nlinarith [hu2_energy, Real.sqrt_nonneg (∫ y in B₁, ‖gradVec u₂ y‖ ^ 2)]
    rw [Real.sq_sqrt hu2_nonneg, mul_pow, Real.sq_sqrt Real.pi_pos.le] at hsq
    linarith
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hw_sq : (∫ y in B₁, ‖gradVec w y‖ ^ 2) ≤ (5 * E) ^ 2 := by
    have h1 : (2 / 3 : ℝ) * E ^ 2 * (∫ y in B₁, ‖gradVec u₂ y‖ ^ 2) ≤
        (2 / 3 : ℝ) * E ^ 2 * (4 * 3.15) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hE2 : 0 ≤ E ^ 2 := sq_nonneg E
    linarith
  have hw_grad : ballL2GradNorm 1 w ≤ 5 * E := by
    calc ballL2GradNorm 1 w
        ≤ Real.sqrt ((5 * E) ^ 2) := Real.sqrt_le_sqrt hw_sq
      _ = 5 * E := Real.sqrt_sq (by linarith)
  have hpoinc := poincare_ball2_zero_bdry hw_c
    (fun y hy => by simp [w, hu₁_bdry y hy, hu₂_bdry y hy])
  linarith

private lemma dirichlet_ball1_max_and_weak
    {A : Euc 2 → Mat 2} (hA_s : IsSmoothMat A) (hA_ell : IsSymmElliptic A (1 / 2) 2)
    {u : Euc 2 → ℝ}
    (hu_c : ContDiffOn ℝ ∞ u (Metric.closedBall (0 : Euc 2) 1))
    (hu_sol : IsClassicalEllipticSol A (Metric.ball (0 : Euc 2) 1) u)
    (hu_bdry : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, u x = x 0) :
    (∀ x ∈ Metric.ball (0 : Euc 2) 1, |u x| ≤ 1) ∧
    IsWeakEllipticSol A (Metric.ball (0 : Euc 2) 1) u := by
  let B₁ := Metric.ball (0 : Euc 2) 1
  have hfront : frontier B₁ ⊆ Metric.sphere (0 : Euc 2) 1 := by
    intro x hx
    have hle : ‖x‖ ≤ 1 := by
      simpa using Metric.closure_ball_subset_closedBall hx.1
    have hnlt : ¬ (‖x‖ < 1) := by
      have hnot : x ∉ B₁ := by simpa [B₁, Metric.isOpen_ball.interior_eq] using hx.2
      simpa [B₁] using hnot
    simp [le_antisymm hle (not_lt.mp hnlt)]
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hu_c2 : ContDiffOn ℝ 2 u B₁ := hu_sol.1.of_le h2
  have hu_cont : ContinuousOn u (closure B₁) :=
    hu_c.continuousOn.mono Metric.closure_ball_subset_closedBall
  have hmax_pos : ∀ x ∈ closure B₁, u x ≤ 1 := by
    refine elliptic_weak_max_principle Metric.isOpen_ball Metric.isBounded_ball hA_s hA_ell
      hu_c2 hu_cont (fun x hx => by rw [hu_sol.2 x hx]) fun x hx => ?_
    have hxs := hfront hx
    rw [hu_bdry x hxs]
    have hxs_norm : ‖x‖ = 1 := by simpa using hxs
    calc x 0 ≤ |x 0| := le_abs_self _
      _ = ‖x 0‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := PiLp.norm_apply_le x 0
      _ = 1 := hxs_norm
  have hdiv_neg : ∀ x ∈ B₁, 0 ≤ divVec (fluxVec A (fun z => -(u z))) x := by
    intro x hx
    have hgrad_neg : gradVec (fun z => -(u z)) = fun z => -(gradVec u z) := by
      funext z
      ext i
      change fderiv ℝ (-u) z (EuclideanSpace.single i (1 : ℝ)) =
        -(fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ)))
      rw [fderiv_neg, neg_apply]
    have hflux_neg : fluxVec A (fun z => -(u z)) = fun z => -(fluxVec A u z) := by
      funext z
      unfold fluxVec
      rw [hgrad_neg, map_neg]
    have hdeq : divVec (fluxVec A (fun z => -(u z))) x = -(divVec (fluxVec A u) x) := by
      rw [hflux_neg]
      unfold divVec
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change fderiv ℝ (-(fun z => fluxVec A u z i)) x (EuclideanSpace.single i (1 : ℝ)) = _
      rw [fderiv_neg, neg_apply]
    rw [hdeq, hu_sol.2 x hx, neg_zero]
  have hmax_neg : ∀ x ∈ closure B₁, -(u x) ≤ 1 := by
    refine elliptic_weak_max_principle Metric.isOpen_ball Metric.isBounded_ball hA_s hA_ell
      hu_c2.neg hu_cont.neg hdiv_neg fun x hx => ?_
    have hxs := hfront hx
    rw [hu_bdry x hxs]
    have hxs_norm : ‖x‖ = 1 := by simpa using hxs
    calc -(x 0) ≤ |x 0| := neg_le_abs _
      _ = ‖x 0‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := PiLp.norm_apply_le x 0
      _ = 1 := hxs_norm
  have habs : ∀ x ∈ B₁, |u x| ≤ 1 := fun x hx =>
    abs_le.mpr ⟨by linarith [hmax_neg x (subset_closure hx)],
      hmax_pos x (subset_closure hx)⟩
  obtain ⟨hg_cont, M, _, hg_bdd⟩ := gradVec_cont_and_bdd_ball1 hu_c
  have hl2 : IntegrableOn (fun y : Euc 2 => (u y) ^ 2 + ‖gradVec u y‖ ^ 2) B₁ volume := by
    have hcont : ContinuousOn (fun y : Euc 2 => (u y) ^ 2 + ‖gradVec u y‖ ^ 2) B₁ :=
      ((hu_sol.1.continuousOn.pow 2).add (hg_cont.norm.pow 2))
    refine IntegrableOn.of_bound measure_ball_lt_top
      (hcont.aestronglyMeasurable measurableSet_ball)
      (1 + M ^ 2)
      (ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hu1 : (u y) ^ 2 ≤ 1 := by
      rw [← sq_abs (u y)]
      nlinarith [habs y hy, abs_nonneg (u y)]
    have hg1 : ‖gradVec u y‖ ^ 2 ≤ M ^ 2 := by
      nlinarith [hg_bdd y hy, norm_nonneg (gradVec u y)]
    linarith
  exact ⟨habs, classical_to_weak_elliptic_sol zero_lt_one hA_s hu_sol hl2⟩

private lemma ballL2GradAvg_le_ballLinfGrad {ρ : ℝ} (hρ0 : 0 < ρ) (hρ_le : ρ ≤ 1 / 2)
    {u : Euc 2 → ℝ} (hu_c : ContDiffOn ℝ ∞ u (Metric.closedBall (0 : Euc 2) 1)) :
    BddAbove (Set.range fun x : Metric.ball (0 : Euc 2) (1 / 2) => ‖gradVec u x.1‖) ∧
    ballL2GradAvg ρ u ≤ ballLinfGrad (1 / 2) u := by
  obtain ⟨hg_cont, M, _, hg_bdd⟩ := gradVec_cont_and_bdd_ball1 hu_c
  have hbdd : BddAbove (Set.range fun x : Metric.ball (0 : Euc 2) (1 / 2) => ‖gradVec u x.1‖) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hg_bdd x.1 (Metric.ball_subset_ball (by norm_num) x.2)
  refine ⟨hbdd, ?_⟩
  let S := ballLinfGrad (1 / 2) u
  have h0_mem : (0 : Euc 2) ∈ Metric.ball (0 : Euc 2) (1 / 2) :=
    Metric.mem_ball_self (by norm_num)
  have hS_nonneg : 0 ≤ S :=
    le_trans (norm_nonneg (gradVec u 0)) (le_csSup hbdd ⟨⟨0, h0_mem⟩, rfl⟩)
  let Bρ := Metric.ball (0 : Euc 2) ρ
  have hBρ_sub1 : Bρ ⊆ Metric.ball (0 : Euc 2) 1 :=
    Metric.ball_subset_ball (by linarith)
  have hint : IntegrableOn (fun y => ‖gradVec u y‖ ^ 2) Bρ volume := by
    refine IntegrableOn.of_bound measure_ball_lt_top
      (((hg_cont.mono hBρ_sub1).norm.pow 2).aestronglyMeasurable measurableSet_ball)
      (M ^ 2)
      (ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hg_bdd y (hBρ_sub1 hy), norm_nonneg (gradVec u y)]
  have hconst : IntegrableOn (fun _ : Euc 2 => S ^ 2) Bρ volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hmono : (∫ y in Bρ, ‖gradVec u y‖ ^ 2) ≤ (volume Bρ).toReal * S ^ 2 := by
    calc (∫ y in Bρ, ‖gradVec u y‖ ^ 2)
        ≤ ∫ _ in Bρ, S ^ 2 := setIntegral_mono_on hint hconst measurableSet_ball fun y hy => by
            have hy_half : y ∈ Metric.ball (0 : Euc 2) (1 / 2) :=
              Metric.ball_subset_ball hρ_le hy
            have hle : ‖gradVec u y‖ ≤ S := le_csSup hbdd ⟨⟨y, hy_half⟩, rfl⟩
            nlinarith [norm_nonneg (gradVec u y)]
      _ = (volume Bρ).toReal * S ^ 2 := by
          rw [setIntegral_const, MeasureTheory.measureReal_def, smul_eq_mul]
  have hvol_pos : 0 < (volume Bρ).toReal := (volume_ball_two_toReal hρ0).2
  have havg_le : (volume Bρ).toReal⁻¹ * (∫ y in Bρ, ‖gradVec u y‖ ^ 2) ≤ S ^ 2 := by
    calc (volume Bρ).toReal⁻¹ * (∫ y in Bρ, ‖gradVec u y‖ ^ 2)
        ≤ (volume Bρ).toReal⁻¹ * ((volume Bρ).toReal * S ^ 2) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hvol_pos.le)
      _ = S ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul]
  calc ballL2GradAvg ρ u
      ≤ Real.sqrt (S ^ 2) := Real.sqrt_le_sqrt havg_le
    _ = S := Real.sqrt_sq hS_nonneg

private lemma rescaled_sol_and_gradAvg
    {R : ℝ} (hR : 0 < R) {A₂ : Euc 2 → Mat 2} (hA₂_s : IsSmoothMat A₂)
    {v : Euc 2 → ℝ}
    (hv_sol : IsClassicalEllipticSol (fun x => A₂ (R • x)) (Metric.ball (0 : Euc 2) 1) v) :
    let u : Euc 2 → ℝ := fun y => R * v (R⁻¹ • y)
    IsClassicalEllipticSol A₂ (Metric.ball (0 : Euc 2) R) u ∧
    ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 → ballL2GradAvg (ρ * R) u = ballL2GradAvg ρ v := by
  intro u
  let A_sc : Euc 2 → Mat 2 := fun x => A₂ (R • x)
  have hA_sc_s : IsSmoothMat A_sc := fun i j =>
    (hA₂_s i j).comp (contDiff_const_smul R)
  have hmaps : Set.MapsTo (fun y : Euc 2 => R⁻¹ • y)
      (Metric.ball (0 : Euc 2) R) (Metric.ball (0 : Euc 2) 1) := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (inv_mul_lt_iff₀ hR).mpr (by linarith)
  have hu_smooth : ContDiffOn ℝ ∞ u (Metric.ball (0 : Euc 2) R) :=
    contDiffOn_const.mul (hv_sol.1.comp (contDiff_const_smul R⁻¹).contDiffOn hmaps)
  have hu_grad : ∀ y ∈ Metric.ball (0 : Euc 2) R, gradVec u y = gradVec v (R⁻¹ • y) := by
    intro y hy
    have hx : R⁻¹ • y ∈ Metric.ball (0 : Euc 2) 1 := hmaps hy
    have hv_diff : DifferentiableAt ℝ v (R⁻¹ • y) :=
      (hv_sol.1.differentiableOn (by simp) _ hx).differentiableAt
        (Metric.isOpen_ball.mem_nhds hx)
    have h1 : HasFDerivAt (fun z : Euc 2 => R⁻¹ • z)
        (R⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)) y :=
      (hasFDerivAt_id y).const_smul R⁻¹
    have h2 : HasFDerivAt u
        (R • ((fderiv ℝ v (R⁻¹ • y)).comp (R⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)))) y :=
      ((hv_diff.hasFDerivAt.comp y h1).const_mul R).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    ext i
    change fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ)) =
      fderiv ℝ v (R⁻¹ • y) (EuclideanSpace.single i (1 : ℝ))
    rw [h2.fderiv, smul_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  have hu_div : ∀ y ∈ Metric.ball (0 : Euc 2) R, divVec (fluxVec A₂ u) y = 0 := by
    intro y hy
    have hF_sc_open : ContDiffOn ℝ ∞ (fluxVec A_sc v) (Metric.ball (0 : Euc 2) 1) :=
      fluxVec_contDiffOn_open Metric.isOpen_ball hA_sc_s hv_sol.1
    have hx : R⁻¹ • y ∈ Metric.ball (0 : Euc 2) 1 := hmaps hy
    have hmem_R : Metric.ball (0 : Euc 2) R ∈ 𝓝 y := Metric.isOpen_ball.mem_nhds hy
    have hdeq : divVec (fluxVec A₂ u) y = R⁻¹ * divVec (fluxVec A_sc v) (R⁻¹ • y) := by
      unfold divVec
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hFi_diff : DifferentiableAt ℝ (fun w => fluxVec A_sc v w i) (R⁻¹ • y) :=
        (((contDiffOn_piLp 2).mp hF_sc_open i).differentiableOn (by simp) _ hx).differentiableAt
          (Metric.isOpen_ball.mem_nhds hx)
      have h1 : HasFDerivAt (fun z : Euc 2 => R⁻¹ • z)
          (R⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)) y :=
        (hasFDerivAt_id y).const_smul R⁻¹
      have hcomp : HasFDerivAt (fun z : Euc 2 => fluxVec A_sc v (R⁻¹ • z) i)
          ((fderiv ℝ (fun w => fluxVec A_sc v w i) (R⁻¹ • y)).comp
            (R⁻¹ • ContinuousLinearMap.id ℝ (Euc 2))) y :=
        hFi_diff.hasFDerivAt.comp y h1
      have hev : (fun z : Euc 2 => fluxVec A₂ u z i) =ᶠ[𝓝 y]
          (fun z : Euc 2 => fluxVec A_sc v (R⁻¹ • z) i) := by
        filter_upwards [hmem_R] with z hz
        unfold fluxVec
        rw [hu_grad z hz]
        dsimp only [A_sc]
        rw [smul_inv_smul₀ hR.ne' z]
      have hhas := hcomp.congr_of_eventuallyEq hev
      rw [hhas.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    rw [hdeq, hv_sol.2 (R⁻¹ • y) hx, mul_zero]
  refine ⟨⟨hu_smooth, hu_div⟩, fun {ρ} hρ0 hρ1 => ?_⟩
  have hsub : Metric.ball (0 : Euc 2) (ρ * R) ⊆ Metric.ball (0 : Euc 2) R :=
    Metric.ball_subset_ball (by nlinarith)
  have hcongr : (∫ y in Metric.ball (0 : Euc 2) (ρ * R), ‖gradVec u y‖ ^ 2) =
      ∫ y in Metric.ball (0 : Euc 2) (ρ * R), ‖gradVec v (R⁻¹ • y)‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    rw [hu_grad y (hsub hy)]
  have hsmul_int := MeasureTheory.Measure.setIntegral_comp_smul_of_pos volume
    (fun x : Euc 2 => ‖gradVec v x‖ ^ 2)
    (Metric.ball (0 : Euc 2) (ρ * R)) (inv_pos.mpr hR)
  have hball_eq : (R⁻¹ : ℝ) • Metric.ball (0 : Euc 2) (ρ * R) =
      Metric.ball (0 : Euc 2) ρ := by
    rw [smul_ball (inv_ne_zero hR.ne'), smul_zero, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR), ← mul_assoc, mul_comm R⁻¹ ρ, mul_assoc,
      inv_mul_cancel₀ hR.ne', mul_one]
  have hfin : Module.finrank ℝ (Euc 2) = 2 := by simp
  rw [hball_eq, hfin, inv_pow, inv_inv, smul_eq_mul] at hsmul_int
  unfold ballL2GradAvg
  rw [hcongr, hsmul_int, (volume_ball_two_toReal (mul_pos hρ0 hR)).1,
    (volume_ball_two_toReal hρ0).1]
  congr 1
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hρ_ne : ρ ≠ 0 := hρ0.ne'
  have hR_ne : R ≠ 0 := hR.ne'
  field_simp

private lemma directSumId_two (h2 : 2 ≤ 2) (A₂ : Euc 2 → Mat 2) (y : Euc 2) :
    directSumId h2 A₂ y = A₂ y := by
  have hproj : projTwo h2 y = y := by
    ext k
    rcases fin2_cases k with rfl | rfl <;> simp [projTwo]
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [directSumId, hproj]

set_option maxHeartbeats 800000 in
/-- **Complete proof of Corollary 1.3** in all dimensions `d ≥ 2`. -/
theorem corollary_1_3_proof
    (hPDE : ClassicalEllipticPDE)
    {d : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    ∃ (α : ℝ) (A_tilde : Euc 2 × Euc 2 → Mat 2),
      0 < α ∧ α < 1 ∧ Irrational α ∧ Liouville α ∧
      Continuous A_tilde ∧
      IsBiHexPeriodic A_tilde ∧
      (∀ p : Euc 2 × Euc 2, (A_tilde p).IsSymm) ∧
      (∀ (p : Euc 2 × Euc 2) (ξ : Euc 2),
        (1 - δ) * ‖ξ‖ ^ 2 ≤ quadForm (A_tilde p) ξ ∧
        quadForm (A_tilde p) ξ ≤ (1 + δ) * ‖ξ‖ ^ 2) ∧
      let A : Euc d → Mat d := directSumId hd (fun y => A_tilde (y, α • y))
      IsSmoothMat A ∧
      (∃ (r R : ℕ → ℝ) (u : ℕ → Euc d → ℝ),
        (∀ n : ℕ, 1 ≤ r n ∧ r n < R n) ∧
        Tendsto R atTop atTop ∧
        Tendsto (fun n => r n / R n) atTop (𝓝 0) ∧
        (∀ n : ℕ, IsClassicalEllipticSol A (Metric.ball (0 : Euc d) (R n)) (u n)) ∧
        (∀ n : ℕ, IsWeakEllipticSol A (Metric.ball (0 : Euc d) (R n)) (u n)) ∧
        (∀ n : ℕ, 0 < ballL2GradAvg (R n) (u n)) ∧
        Tendsto (fun n => ballL2GradAvg (r n) (u n) / ballL2GradAvg (R n) (u n)) atTop atTop ∧
        (∀ n : ℕ,
          let v := meanSubtractedRescaled (R n) (u n)
          IsClassicalEllipticSol (fun x => A (R n • x)) (Metric.ball (0 : Euc d) 1) v ∧
          0 < ballL2Norm 1 v ∧
          BddAbove (Set.range fun x : Metric.ball (0 : Euc d) (1 / 2) => ‖gradVec v x.1‖)) ∧
        Tendsto (fun n =>
          let v := meanSubtractedRescaled (R n) (u n)
          ballLinfGrad (1 / 2) v / ballL2Norm 1 v) atTop atTop) ∧
      (d = 2 →
        ∃ (ε : ℕ → ℝ) (v : ℕ → Euc d → ℝ),
          (∀ n : ℕ, 0 < ε n) ∧
          Tendsto ε atTop (𝓝 0) ∧
          (∀ n : ℕ, ContDiffOn ℝ ∞ (v n) (Metric.closedBall (0 : Euc d) 1)) ∧
          (∀ n : ℕ, IsClassicalEllipticSol (fun x => A ((ε n)⁻¹ • x))
            (Metric.ball (0 : Euc d) 1) (v n)) ∧
          (∀ n : ℕ, IsWeakEllipticSol (fun x => A ((ε n)⁻¹ • x))
            (Metric.ball (0 : Euc d) 1) (v n)) ∧
          (∀ n : ℕ, ∀ x ∈ Metric.sphere (0 : Euc d) 1,
            v n x = x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) ∧
          (∀ n : ℕ, ∀ x ∈ Metric.ball (0 : Euc d) 1, |v n x| ≤ 1) ∧
          (∀ n : ℕ, ballL2GradNorm 1 (v n) ≤ 2 * Real.sqrt Real.pi) ∧
          (∀ n : ℕ, BddAbove (Set.range fun x : Metric.ball (0 : Euc d) (1 / 2) =>
            ‖gradVec (v n) x.1‖)) ∧
          Tendsto (fun n => ballLinfGrad (1 / 2) (v n)) atTop atTop) := by
  -- Step 1: Pre-fixed parameters & Lipschitz constant of hexBump
  obtain ⟨η_ss, hη_ss0, hη_ss1, h_ss⟩ := single_scale_v_per_l2_lower hPDE
  obtain ⟨C₀', hC₀'_pos, h_lip⟩ := hexBump_lipschitz
  let c₀ : ℝ := min (1 / 4 : ℝ) (δ / 4)
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by linarith)
  have hc₀_le_δ4 : c₀ ≤ δ / 4 := min_le_right _ _
  have hc₀_le_quarter : c₀ ≤ 1 / 4 := min_le_left _ _
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (c₀ / η_ss)
  let k₀ : ℕ := max 20 N₀
  have hk₀_ge : 20 ≤ k₀ := le_max_left _ _
  have hk₀_ss : c₀ * (1 / 2 : ℝ) ^ k₀ ≤ η_ss := by
    have hpow_gt : c₀ / η_ss < (2 : ℝ) ^ k₀ := by
      have h1 : (N₀ : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast le_max_right 20 N₀
      exact lt_of_lt_of_le hN₀ (le_trans h1 (nat_le_two_pow k₀))
    have hdiv : c₀ / (2 : ℝ) ^ k₀ ≤ η_ss := by
      rw [div_le_iff₀ (by positivity)]
      have hlt := (div_lt_iff₀ hη_ss0).mp hpow_gt
      linarith
    simpa [one_div, inv_pow, div_eq_mul_inv] using hdiv
  let η : ℕ → ℝ := fun j => c₀ * (1 / 2 : ℝ) ^ (k₀ + (j - 1))
  let r : ℕ → ℝ := fun j => Real.exp (-(j : ℝ) * (2 : ℝ) ^ (k₀ + j))
  have hη_pos : ∀ j : ℕ, 0 < η j := fun j => by dsimp [η]; positivity
  have hη_le_ss : ∀ j : ℕ, 0 < η j ∧ η j ≤ η_ss := fun j => by
    refine ⟨hη_pos j, ?_⟩
    have hpow_le : (1 / 2 : ℝ) ^ (k₀ + (j - 1)) ≤ (1 / 2 : ℝ) ^ k₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right k₀ (j - 1))
    exact le_trans (mul_le_mul_of_nonneg_left hpow_le hc₀_pos.le) hk₀_ss
  have hη_le_one : ∀ j : ℕ, η j ≤ 1 := fun j =>
    le_trans (hη_le_ss j).2 (by linarith)
  have hη_succ_eq : ∀ n : ℕ, η (n + 1) = (c₀ * (1 / 2 : ℝ) ^ k₀) * (1 / 2 : ℝ) ^ n := by
    intro n
    dsimp [η]
    rw [pow_add]
    ring
  have hη_summable : Summable (fun n : ℕ => η (n + 1)) := by
    simp_rw [hη_succ_eq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hη_tsum_le : (∑' n : ℕ, η (n + 1)) ≤ δ / 8 := by
    simp_rw [hη_succ_eq]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have hk₀_pow : (1 / 2 : ℝ) ^ k₀ ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith [hc₀_le_δ4]
  have hr_bounds : ∀ j : ℕ, 1 ≤ j →
      0 < r j ∧ r j < (2 : ℝ) ^ (-(100 : ℤ)) ∧ r j < 1 / 16 ∧
      32 * r j ≤ 1 / 2 ∧ r j ≤ ((j : ℝ))⁻¹ := by
    intro j hj
    have hr0 : 0 < r j := Real.exp_pos _
    have h2_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow100 : (2 : ℝ) ^ 100 ≤ Real.exp 100 := by
      calc (2 : ℝ) ^ 100
          ≤ (Real.exp 1) ^ 100 := pow_le_pow_left₀ (by norm_num) h2_exp1 100
        _ = Real.exp ((100 : ℕ) * (1 : ℝ)) := (Real.exp_natCast_mul 100 (1 : ℝ)).symm
        _ = Real.exp 100 := by norm_num
    have h21 : 21 ≤ k₀ + j := by omega
    have hpow_gt : (100 : ℝ) < (2 : ℝ) ^ (k₀ + j) := by
      have hle : (2 : ℝ) ^ 21 ≤ (2 : ℝ) ^ (k₀ + j) := pow_le_pow_right₀ (by norm_num) h21
      linarith [show (100 : ℝ) < (2 : ℝ) ^ 21 by norm_num]
    have hj_cast : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hexp_gt : (2 : ℝ) ^ 100 < Real.exp ((j : ℝ) * (2 : ℝ) ^ (k₀ + j)) :=
      lt_of_le_of_lt hpow100 (Real.exp_lt_exp.mpr (by nlinarith))
    have hr_inv : r j = (Real.exp ((j : ℝ) * (2 : ℝ) ^ (k₀ + j)))⁻¹ := by
      dsimp [r]
      rw [← Real.exp_neg]
      congr 1
      ring
    have hr100 : r j < (2 : ℝ) ^ (-(100 : ℤ)) := by
      rw [hr_inv]
      have hinv := (inv_lt_inv₀ (Real.exp_pos _) (by positivity : (0 : ℝ) < (2 : ℝ) ^ 100)).mpr
        hexp_gt
      have hz : ((2 : ℝ) ^ 100)⁻¹ = (2 : ℝ) ^ (-(100 : ℤ)) := by norm_num
      rwa [hz] at hinv
    have hr16 : r j < 1 / 16 := lt_trans hr100 (by norm_num)
    have hr32 : 32 * r j ≤ 1 / 2 := by
      have h100_small : (32 : ℝ) * (2 : ℝ) ^ (-(100 : ℤ)) < 1 / 2 := by norm_num
      exact le_of_lt (lt_trans (mul_lt_mul_of_pos_left hr100 (by norm_num)) h100_small)
    have hr_jinv : r j ≤ ((j : ℝ))⁻¹ := by
      rw [hr_inv]
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ (k₀ + j) := one_le_pow₀ (by norm_num)
      have hj_le_exp : (j : ℝ) ≤ Real.exp ((j : ℝ) * (2 : ℝ) ^ (k₀ + j)) := by
        calc (j : ℝ)
            ≤ (j : ℝ) * (2 : ℝ) ^ (k₀ + j) + 1 := by nlinarith
          _ ≤ Real.exp ((j : ℝ) * (2 : ℝ) ^ (k₀ + j)) := Real.add_one_le_exp _
      exact inv_anti₀ (by positivity) hj_le_exp
    exact ⟨hr0, hr100, hr16, hr32, hr_jinv⟩

  -- Step 2: Inductive construction of integers 1 = q 1 < q 2 < q 3 < ...
  let p_of : (ℕ → ℕ) → ℕ → ℕ := fun f i => ∑ m ∈ Finset.Ico 1 i, f i / f (m + 1)
  let α_rat_of : (ℕ → ℕ) → ℕ → ℝ := fun f j => (p_of f j : ℝ) / (f j : ℝ)
  let A_per_of : (ℕ → ℕ) → ℕ → Euc 2 → Mat 2 := fun f j y =>
    1 + ∑ i ∈ Finset.Ico 1 j,
      η i • hexBump (r i) (((f i : ℝ) * α_rat_of f j - (p_of f i : ℝ)) • y)
  let δ_ball : ℕ → ℝ := fun j =>
    (2 : ℝ) ^ (-(11 : ℤ)) *
      Real.sqrt (volume (Metric.ball (0 : Euc 2) (32 * r j))).toReal * (r j) ^ 2
  have hδ_ball_pos : ∀ j : ℕ, 1 ≤ j → 0 < δ_ball j := fun j hj => by
    have hrb := hr_bounds j hj
    have hv := (volume_ball_two_toReal (by linarith [hrb.1] : 0 < 32 * r j)).2
    dsimp [δ_ball]
    positivity
  let StepRel : ℕ → (ℕ → ℕ) → ℕ → Prop := fun j f q_next =>
    5 * f j ≤ q_next ∧
    f j ∣ q_next ∧
    (f j : ℝ) ^ 2 / (q_next : ℝ) ≤ (1 / 2 : ℝ) ^ j * r j ∧
    (∑ i ∈ Finset.Icc 1 j, (C₀' / r i) * ((f i : ℝ) / (q_next : ℝ))) ≤
      (1 / 10 : ℝ) * δ_ball (j + 1) ∧
    (2 ≤ j →
      2 * ((f j : ℝ) / (f (j - 1) : ℝ)) < r j * ((q_next : ℝ) / (f j : ℝ)) ∧
      2 * (f j) ^ (j + 1) < q_next) ∧
    ∃ (α_pos C' : ℝ),
      (1 / 2 : ℝ) * η j ≤ 1 - α_pos ∧ 1 - α_pos ≤ 2 * η j ∧ 0 < C' ∧
      C' * Real.sqrt ((8 / 3 : ℝ) * (f j : ℝ) ^ 2 / (q_next : ℝ)) ≤ δ_ball j ∧
      ∀ (R : ℝ), 4 * (f j : ℝ) < R →
        let A_per : Euc 2 → Mat 2 :=
          fun x => A_per_of f j (R • x) + η j • (zetaBump (r j) (‖x‖ / 2) • radialMatVec x)
        ∀ (v_per : Euc 2 → ℝ),
          ContDiffOn ℝ ∞ v_per (Metric.closedBall (0 : Euc 2) 1) →
          IsClassicalEllipticSol A_per (Metric.ball (0 : Euc 2) 1) v_per →
          (∀ x ∈ Metric.sphere (0 : Euc 2) 1, v_per x = x 0) →
          C' * Real.sqrt ((f j : ℝ) / R) ≤ δ_ball j →
          (2 : ℝ) ^ (-(10 : ℤ)) *
            Real.sqrt (volume (Metric.ball (0 : Euc 2) (32 * r j))).toReal * (r j) ^ α_pos ≤
            Real.sqrt (∫ x in Metric.ball (0 : Euc 2) (32 * r j), (v_per x) ^ 2)

  have hp_of_congr : ∀ {i : ℕ} {f₁ f₂ : ℕ → ℕ}, (∀ m ≤ i, f₁ m = f₂ m) →
      p_of f₁ i = p_of f₂ i := by
    intro i f₁ f₂ h
    dsimp [p_of]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_lt : m < i := (Finset.mem_Ico.mp hm).2
    rw [h i le_rfl, h (m + 1) (by omega)]

  have hA_per_congr : ∀ {j : ℕ} {f₁ f₂ : ℕ → ℕ}, (∀ m ≤ j, f₁ m = f₂ m) →
      A_per_of f₁ j = A_per_of f₂ j := by
    intro j f₁ f₂ h
    funext y
    have hα : α_rat_of f₁ j = α_rat_of f₂ j := by
      dsimp [α_rat_of]
      rw [hp_of_congr h, h j le_rfl]
    dsimp [A_per_of]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ j := le_of_lt (Finset.mem_Ico.mp hi).2
    rw [h i hi_le, hα, hp_of_congr (fun m hm => h m (le_trans hm hi_le))]

  have hStepRel_congr : ∀ {j q_next : ℕ} {f₁ f₂ : ℕ → ℕ},
      (∀ m ≤ j, f₁ m = f₂ m) → (StepRel j f₁ q_next ↔ StepRel j f₂ q_next) := by
    intro j q_next f₁ f₂ h
    have hfj : f₁ j = f₂ j := h j le_rfl
    have hfj1 : f₁ (j - 1) = f₂ (j - 1) := h (j - 1) (Nat.sub_le j 1)
    have hsum : (∑ i ∈ Finset.Icc 1 j, (C₀' / r i) * ((f₁ i : ℝ) / (q_next : ℝ))) =
        (∑ i ∈ Finset.Icc 1 j, (C₀' / r i) * ((f₂ i : ℝ) / (q_next : ℝ))) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [h i (Finset.mem_Icc.mp hi).2]
    have hAp : A_per_of f₁ j = A_per_of f₂ j := hA_per_congr h
    dsimp only [StepRel]
    rw [hfj, hfj1, hsum, hAp]

  have hA_per_props : ∀ {j : ℕ} (hj : 1 ≤ j) (f : ℕ → ℕ) (hfj : 1 ≤ f j),
      IsSmoothMat (A_per_of f j) ∧
      IsHexPeriodic (f j : ℝ) (A_per_of f j) ∧
      IsD6Invariant (A_per_of f j) ∧
      (∀ z, (A_per_of f j z).IsSymm) ∧
      (∀ z, matOpNorm (A_per_of f j z - 1) ≤ δ / 8) := by
    intro j hj f hfj
    have hfj_pos : (0 : ℝ) < (f j : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hfj)
    have h_smooth : IsSmoothMat (A_per_of f j) := by
      intro k l
      have heq : (fun y : Euc 2 => A_per_of f j y k l) = fun y : Euc 2 =>
          (1 : Mat 2) k l + ∑ i ∈ Finset.Ico 1 j,
            η i * hexBump (r i) (((f i : ℝ) * α_rat_of f j - (p_of f i : ℝ)) • y) k l := by
        funext y
        simp [A_per_of, Matrix.sum_apply]
      rw [heq]
      refine contDiff_const.add (ContDiff.sum fun i hi => ?_)
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hrb := hr_bounds i hi1
      exact contDiff_const.mul
        (((hexBump_props hrb.1 hrb.2.2.1).1 k l).comp
          (contDiff_const_smul ((f i : ℝ) * α_rat_of f j - (p_of f i : ℝ))))
    have h_per : IsHexPeriodic (f j : ℝ) (A_per_of f j) := by
      intro y n₁ n₂
      dsimp only [A_per_of]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hrb := hr_bounds i hi1
      congr 1
      let K : ℤ := (f i : ℤ) * (p_of f j : ℤ) - (p_of f i : ℤ) * (f j : ℤ)
      have hK_cast : ((f i : ℝ) * α_rat_of f j - (p_of f i : ℝ)) * (f j : ℝ) = (K : ℝ) := by
        dsimp [α_rat_of, K]
        push_cast
        field_simp [hfj_pos.ne']
      have hvec : ((f i : ℝ) * α_rat_of f j - (p_of f i : ℝ)) •
          (y + (f j : ℝ) • hexLatticeVec n₁ n₂) =
          ((f i : ℝ) * α_rat_of f j - (p_of f i : ℝ)) • y +
            (1 : ℝ) • hexLatticeVec (K * n₁) (K * n₂) := by
        rw [smul_add, smul_smul, hK_cast]
        congr 1
        unfold hexLatticeVec
        ext a
        simp
        ring
      rw [hvec]
      exact (hexBump_props hrb.1 hrb.2.2.1).2.2.1 _ (K * n₁) (K * n₂)
    have h_d6 : IsD6Invariant (A_per_of f j) := by
      intro Q hQ y
      have hQ1 : Q * Q.transpose = 1 := (isD6Matrix_orthogonal hQ).2.1
      have hsmul_Q : ∀ (c : ℝ) (B : Mat 2),
          Q * (c • B) * Q.transpose = c • (Q * B * Q.transpose) := by
        intro c B
        ext a b
        simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      dsimp only [A_per_of]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hQ1,
        Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hrb := hr_bounds i hi1
      rw [hsmul_Q]
      congr 1
      have hlin : ((f i : ℝ) * α_rat_of f j - (p_of f i : ℝ)) •
          (Matrix.toEuclideanLin Q.transpose y) =
          Matrix.toEuclideanLin Q.transpose
            (((f i : ℝ) * α_rat_of f j - (p_of f i : ℝ)) • y) := by
        rw [map_smul]
      rw [hlin]
      exact (hexBump_props hrb.1 hrb.2.2.1).2.2.2.1 Q hQ _
    have h_symm : ∀ z, (A_per_of f j z).IsSymm := by
      intro z
      ext a b
      simp only [A_per_of, Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      congr 1
      · by_cases hab : b = a
        · simp [hab]
        · have hba : a ≠ b := fun h => hab h.symm
          simp [hab, hba]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        have hrb := hr_bounds i hi1
        have hs := (hexBump_props hrb.1 hrb.2.2.1).2.1
          (((f i : ℝ) * α_rat_of f j - (p_of f i : ℝ)) • z)
        have hba : hexBump (r i) (((f i : ℝ) * α_rat_of f j - (p_of f i : ℝ)) • z) b a =
            hexBump (r i) (((f i : ℝ) * α_rat_of f j - (p_of f i : ℝ)) • z) a b :=
          congr_fun (congr_fun hs a) b
        rw [hba]
    have h_norm : ∀ z, matOpNorm (A_per_of f j z - 1) ≤ δ / 8 := by
      intro z
      have hsub : A_per_of f j z - 1 = ∑ i ∈ Finset.Ico 1 j,
          η i • hexBump (r i) (((f i : ℝ) * α_rat_of f j - (p_of f i : ℝ)) • z) := by
        dsimp [A_per_of]; abel
      rw [hsub]
      calc matOpNorm (∑ i ∈ Finset.Ico 1 j,
            η i • hexBump (r i) (((f i : ℝ) * α_rat_of f j - (p_of f i : ℝ)) • z))
          ≤ ∑ i ∈ Finset.Ico 1 j,
              matOpNorm (η i • hexBump (r i) (((f i : ℝ) * α_rat_of f j - (p_of f i : ℝ)) • z)) :=
            matOpNorm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.Ico 1 j, η i := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
            have hrb := hr_bounds i hi1
            rw [matOpNorm_smul, abs_of_pos (hη_pos i)]
            exact mul_le_of_le_one_right (hη_pos i).le
              ((hexBump_props hrb.1 hrb.2.2.1).2.2.2.2.1 _)
        _ = ∑ n ∈ Finset.range (j - 1), η (n + 1) := by
            rw [Finset.sum_Ico_eq_sum_range]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [add_comm 1 n]
        _ ≤ ∑' n : ℕ, η (n + 1) :=
            hη_summable.sum_le_tsum (Finset.range (j - 1)) (fun n _ => (hη_pos (n + 1)).le)
        _ ≤ δ / 8 := hη_tsum_le
    exact ⟨h_smooth, h_per, h_d6, h_symm, h_norm⟩

  let ValidPrefix : ℕ → (ℕ → ℕ) → Prop := fun J f =>
    f 0 = 1 ∧ f 1 = 1 ∧ ∀ j : ℕ, 1 ≤ j → j < J → StepRel j f (f (j + 1))

  have hValid_ge_one : ∀ {J : ℕ} {f : ℕ → ℕ}, ValidPrefix J f →
      ∀ k : ℕ, k ≤ J → 1 ≤ f k := by
    intro J f hf k hk
    induction k with
    | zero => rw [hf.1]
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; rw [hf.2.1]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hstep := hf.2.2 k hk1 (by omega)
        have hprev : 1 ≤ f k := ih (by omega)
        have h5 : 5 * f k ≤ f (k + 1) := hstep.1
        omega

  have hexists_step : ∀ {J : ℕ}, 1 ≤ J → ∀ {f : ℕ → ℕ}, ValidPrefix J f →
      ∃ q_next : ℕ, StepRel J f q_next := by
    intro J hJ f hf
    have hfJ : 1 ≤ f J := hValid_ge_one hf J le_rfl
    have hfJ_pos : (0 : ℝ) < (f J : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hfJ)
    have hfJ1_pos : (0 : ℝ) < (f (J - 1) : ℝ) := by
      have h1 : 1 ≤ f (J - 1) := hValid_ge_one hf (J - 1) (Nat.sub_le J 1)
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one h1)
    have hAp := hA_per_props hJ f hfJ
    have hrJ := hr_bounds J hJ
    obtain ⟨α_pos, C', hα_lo, hα_hi, hC'_pos, h_ss_est⟩ :=
      h_ss (f J : ℝ) (by exact_mod_cast hfJ) (A_per_of f J)
        hAp.1 hAp.2.1 hAp.2.2.1 hAp.2.2.2.1
        (fun z => le_trans (hAp.2.2.2.2 z) (by linarith))
        (η J) (r J) (hη_pos J) (hη_le_ss J).2 hrJ.1 hrJ.2.1
    let B₁ : ℝ := (1 / 2 : ℝ) ^ J * r J
    have hB₁_pos : 0 < B₁ := mul_pos (by positivity) hrJ.1
    let B₂ : ℝ := δ_ball J
    have hB₂_pos : 0 < B₂ := hδ_ball_pos J hJ
    let B₃ : ℝ := (1 / 10 : ℝ) * δ_ball (J + 1)
    have hB₃_pos : 0 < B₃ := mul_pos (by norm_num) (hδ_ball_pos (J + 1) (by omega))
    let S_sum : ℝ := ∑ i ∈ Finset.Icc 1 J, (C₀' / r i) * (f i : ℝ)
    have hS_nonneg : 0 ≤ S_sum := by
      refine Finset.sum_nonneg fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hri := (hr_bounds i hi1).1
      positivity
    let M_thr : ℝ :=
      max ((f J : ℝ) / B₁)
        (max (((8 / 3 : ℝ) * (f J : ℝ)) / ((B₂ / C') ^ 2))
          (max (S_sum / (B₃ * (f J : ℝ)))
            ((2 * ((f J : ℝ) / (f (J - 1) : ℝ))) / r J)))
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt M_thr
    let m : ℕ := max 5 (max (2 * (f J) ^ (J + 1) + 1) m₀)
    have hm5 : 5 ≤ m := le_max_left _ _
    have hm_pow : 2 * (f J) ^ (J + 1) + 1 ≤ m :=
      le_trans (le_max_left _ _) (le_max_right 5 _)
    have hm_gt : M_thr < (m : ℝ) := by
      have hm₀_le : (m₀ : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) (le_max_right 5 _)
      exact lt_of_lt_of_le hm₀ hm₀_le
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have h5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
      linarith
    let q_next : ℕ := m * f J
    have hq_cast : (q_next : ℝ) = (m : ℝ) * (f J : ℝ) := by dsimp [q_next]; push_cast; rfl
    have hq_pos : (0 : ℝ) < (q_next : ℝ) := by rw [hq_cast]; positivity
    refine ⟨q_next, ?_, dvd_mul_left (f J) m, ?_, ?_, ?_, α_pos, C', hα_lo, hα_hi, hC'_pos, ?_, h_ss_est⟩
    · exact Nat.mul_le_mul_right (f J) hm5
    · have ht1 : (f J : ℝ) / B₁ ≤ (m : ℝ) :=
        le_of_lt (lt_of_le_of_lt (le_max_left _ _) hm_gt)
      rw [div_le_iff₀ hq_pos, hq_cast]
      have h1 := (div_le_iff₀ hB₁_pos).mp ht1
      nlinarith [hfJ_pos]
    · have ht3 : S_sum / (B₃ * (f J : ℝ)) ≤ (m : ℝ) :=
        le_of_lt (lt_of_le_of_lt
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm_gt)
      have hsum_eq : (∑ i ∈ Finset.Icc 1 J, (C₀' / r i) * ((f i : ℝ) / (q_next : ℝ))) =
          S_sum / (q_next : ℝ) := by
        dsimp [S_sum]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq, div_le_iff₀ hq_pos, hq_cast]
      have h3 := (div_le_iff₀ (mul_pos hB₃_pos hfJ_pos)).mp ht3
      dsimp [B₃] at h3
      linarith
    · intro _
      constructor
      · have ht4 : (2 * ((f J : ℝ) / (f (J - 1) : ℝ))) / r J < (m : ℝ) :=
          lt_of_le_of_lt
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm_gt
        have hq_div : (q_next : ℝ) / (f J : ℝ) = (m : ℝ) := by
          rw [hq_cast, mul_div_cancel_right₀ _ hfJ_pos.ne']
        rw [hq_div]
        have h4 := (div_lt_iff₀ hrJ.1).mp ht4
        linarith
      · calc 2 * (f J) ^ (J + 1)
            < 2 * (f J) ^ (J + 1) + 1 := Nat.lt_succ_self _
          _ ≤ m := hm_pow
          _ = m * 1 := (Nat.mul_one m).symm
          _ ≤ m * f J := Nat.mul_le_mul_left m hfJ
    · have ht2 : ((8 / 3 : ℝ) * (f J : ℝ)) / ((B₂ / C') ^ 2) ≤ (m : ℝ) :=
        le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hm_gt)
      have hBC_pos : 0 < B₂ / C' := div_pos hB₂_pos hC'_pos
      have hrad_le : (8 / 3 : ℝ) * (f J : ℝ) ^ 2 / (q_next : ℝ) ≤ (B₂ / C') ^ 2 := by
        rw [div_le_iff₀ hq_pos, hq_cast]
        have h2 := (div_le_iff₀ (sq_pos_of_pos hBC_pos)).mp ht2
        nlinarith [hfJ_pos]
      calc C' * Real.sqrt ((8 / 3 : ℝ) * (f J : ℝ) ^ 2 / (q_next : ℝ))
          ≤ C' * Real.sqrt ((B₂ / C') ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad_le) hC'_pos.le
        _ = C' * (B₂ / C') := by rw [Real.sqrt_sq hBC_pos.le]
        _ = B₂ := mul_div_cancel₀ B₂ hC'_pos.ne'

  obtain ⟨q, hq0, hq1, hq_step⟩ :
      ∃ q : ℕ → ℕ, q 0 = 1 ∧ q 1 = 1 ∧ ∀ j : ℕ, 1 ≤ j → StepRel j q (q (j + 1)) := by
    classical
    let T : ℕ → (ℕ → ℕ) := fun n =>
      Nat.rec (fun _ => 1)
        (fun k fk =>
          if h : ValidPrefix (k + 1) fk then
            Function.update fk (k + 2)
              (Classical.choose (hexists_step (Nat.succ_le_succ (Nat.zero_le k)) h))
          else fk) n

    have hT_step_eq : ∀ k m : ℕ, m ≤ k + 1 → T (k + 1) m = T k m := by
      intro k m hm
      rcases Classical.em (ValidPrefix (k + 1) (T k)) with h | h
      · have hdef : T (k + 1) = Function.update (T k) (k + 2)
            (Classical.choose (hexists_step (Nat.succ_le_succ (Nat.zero_le k)) h)) :=
          dif_pos h
        rw [hdef]
        exact Function.update_of_ne (by omega : m ≠ k + 2) _ (T k)
      · have hdef : T (k + 1) = T k := dif_neg h
        rw [hdef]

    have hT_valid : ∀ n : ℕ, ValidPrefix (n + 1) (T n) := by
      intro n
      induction n with
      | zero =>
        refine ⟨rfl, rfl, fun j hj1 hj_lt => ?_⟩
        omega
      | succ k ih =>
        have hT_def : T (k + 1) = Function.update (T k) (k + 2)
            (Classical.choose (hexists_step (Nat.succ_le_succ (Nat.zero_le k)) ih)) :=
          dif_pos ih
        have hchoose : StepRel (k + 1) (T k)
            (Classical.choose (hexists_step (Nat.succ_le_succ (Nat.zero_le k)) ih)) :=
          Classical.choose_spec (hexists_step (Nat.succ_le_succ (Nat.zero_le k)) ih)
        refine ⟨?_, ?_, ?_⟩
        · rw [hT_step_eq k 0 (by omega), ih.1]
        · rw [hT_step_eq k 1 (by omega), ih.2.1]
        · intro j hj1 hj_lt
          by_cases hjk : j < k + 1
          · have hprev := ih.2.2 j hj1 hjk
            have hcongr := hStepRel_congr (j := j) (q_next := T (k + 1) (j + 1))
              (f₁ := T k) (f₂ := T (k + 1))
              (fun m hm => (hT_step_eq k m (by omega)).symm)
            rw [← hcongr, hT_step_eq k (j + 1) (by omega)]
            exact hprev
          · have hjeq : j = k + 1 := by omega
            subst hjeq
            have hcongr := hStepRel_congr (j := k + 1) (q_next := T (k + 1) (k + 2))
              (f₁ := T k) (f₂ := T (k + 1))
              (fun m hm => (hT_step_eq k m hm).symm)
            rw [← hcongr, hT_def, Function.update_self]
            exact hchoose

    let q : ℕ → ℕ := fun m => T m m
    have hT_eq_q : ∀ j m : ℕ, m ≤ j + 1 → T j m = q m := by
      intro j m hm
      by_cases hmj : m ≤ j
      · have hchain : ∀ d : ℕ, T (m + d) m = T m m := by
          intro d
          induction d with
          | zero => rfl
          | succ d ih =>
            rw [Nat.add_succ, hT_step_eq (m + d) m (by omega), ih]
        have hdiff : m + (j - m) = j := Nat.add_sub_of_le hmj
        rw [← hdiff, hchain (j - m)]
      · have hmeq : m = j + 1 := by omega
        subst hmeq
        dsimp [q]
        exact (hT_step_eq j (j + 1) le_rfl).symm

    have hq0 : q 0 = 1 := (hT_valid 0).1
    have hq1 : q 1 = 1 := by
      rw [← hT_eq_q 0 1 (by omega)]
      exact (hT_valid 0).2.1
    have hq_step : ∀ j : ℕ, 1 ≤ j → StepRel j q (q (j + 1)) := by
      intro j hj
      have hv := (hT_valid j).2.2 j hj (Nat.lt_succ_self j)
      rw [hT_eq_q j (j + 1) le_rfl] at hv
      exact (hStepRel_congr (fun m hm => hT_eq_q j m (by omega))).mp hv
    exact ⟨q, hq0, hq1, hq_step⟩

  have hq_ge_pow : ∀ j n : ℕ, 1 ≤ j → 5 ^ n * q j ≤ q (j + n) := by
    intro j n hj
    induction n with
    | zero => simp
    | succ n ih =>
      calc 5 ^ (n + 1) * q j
          = 5 * (5 ^ n * q j) := by rw [pow_succ']; ring
        _ ≤ 5 * q (j + n) := Nat.mul_le_mul_left 5 ih
        _ ≤ q (j + n + 1) := (hq_step (j + n) (by omega)).1
  have hq_ge_one : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j := by
    intro j hj
    have h := hq_ge_pow 1 (j - 1) le_rfl
    rw [hq1, Nat.mul_one, Nat.add_sub_of_le hj] at h
    exact le_trans (Nat.one_le_pow _ 5 (by omega)) h
  have hq_ge_five : ∀ j : ℕ, 2 ≤ j → 5 ≤ q j := by
    intro j hj
    have h := hq_ge_pow 1 (j - 1) le_rfl
    rw [hq1, Nat.mul_one, Nat.add_sub_of_le (by omega : 1 ≤ j)] at h
    have h5 : 5 ^ 1 ≤ 5 ^ (j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hq_pos_real : ∀ j : ℕ, 1 ≤ j → (0 : ℝ) < (Nat.cast (R := ℝ) (q j)) := by
    intro j hj
    exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hq_ge_one j hj))
  have hq_dvd_le : ∀ a b : ℕ, 1 ≤ a → a ≤ b → q a ∣ q b := by
    intro a b ha hab
    have hd : ∀ d : ℕ, q a ∣ q (a + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        exact dvd_trans ih (hq_step (a + d) (by omega)).2.1
    have hdiff : a + (b - a) = b := Nat.add_sub_of_le hab
    rw [← hdiff]
    exact hd (b - a)

  let p : ℕ → ℕ := p_of q
  have hp_div_q : ∀ j : ℕ, 1 ≤ j →
      (Nat.cast (R := ℝ) (p j)) / (Nat.cast (R := ℝ) (q j)) =
        ∑ n ∈ Finset.range (j - 1), ((q (n + 2) : ℝ))⁻¹ := by
    intro j hj
    dsimp [p, p_of]
    rw [Finset.sum_Ico_eq_sum_range, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_lt : n < j - 1 := Finset.mem_range.mp hn
    have hidx : 1 + n + 1 = n + 2 := by omega
    rw [hidx]
    have hdvd : q (n + 2) ∣ q j := hq_dvd_le (n + 2) j (by omega) (by omega)
    obtain ⟨k, hk⟩ := hdvd
    have hq_n2_pos : 0 < q (n + 2) := lt_of_lt_of_le Nat.zero_lt_one (hq_ge_one (n + 2) (by omega))
    have hq_n2_r : (q (n + 2) : ℝ) ≠ 0 := (hq_pos_real (n + 2) (by omega)).ne'
    have hqj_r : (q j : ℝ) ≠ 0 := (hq_pos_real j hj).ne'
    have hk_ne : (k : ℝ) ≠ 0 := by
      intro h0
      apply hqj_r
      rw [hk]
      push_cast
      simp [h0]
    rw [hk, Nat.mul_div_cancel_left k hq_n2_pos]
    push_cast
    field_simp [hq_n2_r, hk_ne]

  -- Step 3: Define α and prove 0 < α < 1, Liouville α, Irrational α
  have hα_term_le : ∀ j n : ℕ, 1 ≤ j →
      ((q (j + 1 + n) : ℝ))⁻¹ ≤ ((q (j + 1) : ℝ))⁻¹ * (1 / 5 : ℝ) ^ n := by
    intro j n hj
    have hpow : (5 : ℝ) ^ n * (q (j + 1) : ℝ) ≤ (q (j + 1 + n) : ℝ) := by
      exact_mod_cast hq_ge_pow (j + 1) n (by omega)
    have hpos1 : 0 < (5 : ℝ) ^ n * (q (j + 1) : ℝ) :=
      mul_pos (by positivity) (hq_pos_real (j + 1) (by omega))
    have hinv := inv_anti₀ hpos1 hpow
    simpa [mul_inv, one_div, inv_pow, mul_comm] using hinv

  have hα_tail_summable : ∀ j : ℕ, 1 ≤ j →
      Summable (fun n : ℕ => ((q (j + 1 + n) : ℝ))⁻¹) := by
    intro j hj
    refine Summable.of_nonneg_of_le
      (fun n => inv_nonneg.mpr (hq_pos_real (j + 1 + n) (by omega)).le)
      (fun n => hα_term_le j n hj) ?_
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

  have hα_summable : Summable (fun n : ℕ => ((q (n + 2) : ℝ))⁻¹) := by
    have h1 := hα_tail_summable 1 le_rfl
    simpa [Nat.add_comm 2] using h1

  let α : ℝ := ∑' n : ℕ, ((q (n + 2) : ℝ))⁻¹

  have hα_tail_bounds : ∀ j : ℕ, 1 ≤ j →
      ((q (j + 1) : ℝ))⁻¹ < α - (p j : ℝ) / (q j : ℝ) ∧
      α - (p j : ℝ) / (q j : ℝ) < (4 / 3 : ℝ) / (q (j + 1) : ℝ) := by
    intro j hj
    have hsplit := hα_summable.sum_add_tsum_nat_add (j - 1)
    have htail_eq : α - (p j : ℝ) / (q j : ℝ) = ∑' n : ℕ, ((q (j + 1 + n) : ℝ))⁻¹ := by
      rw [hp_div_q j hj]
      have htsum_eq : (∑' n : ℕ, ((q (n + (j - 1) + 2) : ℝ))⁻¹) =
          ∑' n : ℕ, ((q (j + 1 + n) : ℝ))⁻¹ := by
        refine tsum_congr fun n => ?_
        have hidx : n + (j - 1) + 2 = j + 1 + n := by omega
        rw [hidx]
      dsimp [α]
      linarith [hsplit, htsum_eq]
    rw [htail_eq]
    have hsum1 := hα_tail_summable j hj
    constructor
    · rw [hsum1.tsum_eq_zero_add]
      simp only [Nat.add_zero]
      have hsum2 : Summable (fun n : ℕ => ((q (j + 1 + (n + 1)) : ℝ))⁻¹) := by
        have h2 := hα_tail_summable (j + 1) (by omega)
        convert h2 using 1
        funext n
        have hidx : j + 1 + (n + 1) = j + 1 + 1 + n := by omega
        rw [hidx]
      have hpos_rest : 0 < ∑' n : ℕ, ((q (j + 1 + (n + 1)) : ℝ))⁻¹ :=
        hsum2.tsum_pos (fun n => inv_nonneg.mpr (hq_pos_real _ (by omega)).le) 0
          (inv_pos.mpr (hq_pos_real _ (by omega)))
      linarith
    · have hgeom : Summable (fun n : ℕ => ((q (j + 1) : ℝ))⁻¹ * (1 / 5 : ℝ) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hle := Summable.tsum_le_tsum (fun n => hα_term_le j n hj) hsum1 hgeom
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
      have hqj1_pos : (0 : ℝ) < (q (j + 1) : ℝ) := hq_pos_real (j + 1) (by omega)
      have h54_lt : ((q (j + 1) : ℝ))⁻¹ * (1 - 1 / 5 : ℝ)⁻¹ < (4 / 3 : ℝ) / (q (j + 1) : ℝ) := by
        rw [div_eq_mul_inv (4 / 3 : ℝ), mul_comm (4 / 3 : ℝ)]
        exact mul_lt_mul_of_pos_left (by norm_num) (inv_pos.mpr hqj1_pos)
      exact lt_of_le_of_lt hle h54_lt

  have hα_pos : 0 < α := by
    have h1 := (hα_tail_bounds 1 le_rfl).1
    have hp1 : (p 1 : ℝ) / (q 1 : ℝ) = 0 := by simp [hp_div_q 1 le_rfl]
    rw [hp1, sub_zero] at h1
    exact lt_trans (inv_pos.mpr (hq_pos_real 2 (by omega))) h1

  have hα_lt_one : α < 1 := by
    have h1 := (hα_tail_bounds 1 le_rfl).2
    have hp1 : (p 1 : ℝ) / (q 1 : ℝ) = 0 := by simp [hp_div_q 1 le_rfl]
    rw [hp1, sub_zero] at h1
    have hq2_ge5 : (5 : ℝ) ≤ (q 2 : ℝ) := by exact_mod_cast hq_ge_five 2 (by omega)
    have hdiv : (4 / 3 : ℝ) / (q 2 : ℝ) ≤ (4 / 3 : ℝ) / 5 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq2_ge5
    linarith

  have hα_liouville : Liouville α := by
    intro n
    let j : ℕ := max 2 n
    have hj2 : 2 ≤ j := le_max_left 2 n
    have hnj : n ≤ j := le_max_right 2 n
    let a : ℤ := (p j : ℤ)
    let b : ℤ := (q j : ℤ)
    have hb_gt1 : (1 : ℤ) < b := by
      have h5 : 5 ≤ q j := hq_ge_five j hj2
      dsimp [b]; omega
    have hab_eq : (a : ℝ) / (b : ℝ) = (p j : ℝ) / (q j : ℝ) := by simp [a, b]
    have htb := hα_tail_bounds j (by omega)
    have hdiff_pos : 0 < α - (a : ℝ) / (b : ℝ) := by
      rw [hab_eq]
      exact lt_trans (inv_pos.mpr (hq_pos_real (j + 1) (by omega))) htb.1
    have hne : α ≠ (a : ℝ) / (b : ℝ) := by linarith
    have hqj_gt : (2 : ℝ) * (q j : ℝ) ^ (j + 1) < (q (j + 1) : ℝ) := by
      exact_mod_cast ((hq_step j (by omega)).2.2.2.2.1 hj2).2
    have hqj_ge1 : (1 : ℝ) ≤ (q j : ℝ) := by exact_mod_cast hq_ge_one j (by omega)
    have hpow_le : (b : ℝ) ^ n ≤ (q j : ℝ) ^ (j + 1) := by
      have hb_eq : (b : ℝ) = (q j : ℝ) := by simp [b]
      rw [hb_eq]
      exact pow_le_pow_right₀ hqj_ge1 (by omega)
    have habs_lt : |α - (a : ℝ) / (b : ℝ)| < 1 / (b : ℝ) ^ n := by
      rw [abs_of_pos hdiff_pos, hab_eq]
      calc α - (p j : ℝ) / (q j : ℝ)
          < (4 / 3 : ℝ) / (q (j + 1) : ℝ) := htb.2
        _ < (4 / 3 : ℝ) / ((2 : ℝ) * (q j : ℝ) ^ (j + 1)) :=
            div_lt_div_of_pos_left (by norm_num) (by positivity) hqj_gt
        _ = (2 / 3 : ℝ) / (q j : ℝ) ^ (j + 1) := by ring
        _ < 1 / (q j : ℝ) ^ (j + 1) :=
            div_lt_div_of_pos_right (by norm_num) (by positivity)
        _ ≤ 1 / (b : ℝ) ^ n :=
            div_le_div_of_nonneg_left (by norm_num)
              (pow_pos (by simpa [b] using hq_pos_real j (by omega)) n) hpow_le
    exact ⟨a, b, hb_gt1, hne, habs_lt⟩

  have hα_irrational : Irrational α := hα_liouville.irrational

  -- Step 4: Define A_tilde and verify continuity, bi-periodicity, symmetry/ellipticity, and C^∞ along (y, α y)
  let A_tilde : Euc 2 × Euc 2 → Mat 2 := fun z =>
    Matrix.of fun k l =>
      (1 : Mat 2) k l +
        ∑' n : ℕ, η (n + 1) *
          hexBump (r (n + 1)) ((q (n + 1) : ℝ) • z.2 - (p (n + 1) : ℝ) • z.1) k l

  have hterm_abs_le : ∀ (n : ℕ) (w : Euc 2) (k l : Fin 2),
      |η (n + 1) * hexBump (r (n + 1)) w k l| ≤ η (n + 1) := by
    intro n w k l
    have hrb := hr_bounds (n + 1) (by omega)
    rw [abs_mul, abs_of_pos (hη_pos (n + 1))]
    have hentry : |hexBump (r (n + 1)) w k l| ≤ 1 :=
      le_trans (abs_entry_le_matOpNorm _ k l)
        ((hexBump_props hrb.1 hrb.2.2.1).2.2.2.2.1 w)
    exact mul_le_of_le_one_right (hη_pos (n + 1)).le hentry

  have hterm_summable : ∀ (z : Euc 2 × Euc 2) (k l : Fin 2),
      Summable (fun n : ℕ => η (n + 1) *
        hexBump (r (n + 1)) ((q (n + 1) : ℝ) • z.2 - (p (n + 1) : ℝ) • z.1) k l) := by
    intro z k l
    refine Summable.of_norm_bounded hη_summable fun n => ?_
    rw [Real.norm_eq_abs]
    exact hterm_abs_le n _ k l

  have hAt_cont : Continuous A_tilde := by
    refine continuous_matrix fun k l => ?_
    simp only [A_tilde, Matrix.of_apply]
    refine continuous_const.add (continuous_tsum (fun n => ?_) hη_summable (fun n z => ?_))
    · have hrb := hr_bounds (n + 1) (by omega)
      exact continuous_const.mul
        (((hexBump_props hrb.1 hrb.2.2.1).1 k l).continuous.comp
          ((continuous_snd.const_smul (q (n + 1) : ℝ)).sub
            (continuous_fst.const_smul (p (n + 1) : ℝ))))
    · rw [Real.norm_eq_abs]
      exact hterm_abs_le n _ k l

  have hAt_per : IsBiHexPeriodic A_tilde := by
    intro z₁ z₂ n₁ n₂ m₁ m₂
    ext k l
    simp only [A_tilde, Matrix.of_apply]
    congr 1
    refine tsum_congr fun n => ?_
    congr 1
    have hrb := hr_bounds (n + 1) (by omega)
    let K₁ : ℤ := (q (n + 1) : ℤ) * m₁ - (p (n + 1) : ℤ) * n₁
    let K₂ : ℤ := (q (n + 1) : ℤ) * m₂ - (p (n + 1) : ℤ) * n₂
    have hvec : (q (n + 1) : ℝ) • (z₂ + hexLatticeVec m₁ m₂) -
        (p (n + 1) : ℝ) • (z₁ + hexLatticeVec n₁ n₂) =
        ((q (n + 1) : ℝ) • z₂ - (p (n + 1) : ℝ) • z₁) +
          (1 : ℝ) • hexLatticeVec K₁ K₂ := by
      dsimp [K₁, K₂]
      unfold hexLatticeVec
      ext a
      simp
      ring
    rw [hvec]
    exact congr_fun (congr_fun ((hexBump_props hrb.1 hrb.2.2.1).2.2.1 _ K₁ K₂) k) l

  have hAt_symm : ∀ z : Euc 2 × Euc 2, (A_tilde z).IsSymm := by
    intro z
    ext k l
    simp only [A_tilde, Matrix.transpose_apply, Matrix.of_apply]
    congr 1
    · rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases l with rfl | rfl <;>
        simp [Matrix.one_apply]
    · refine tsum_congr fun n => ?_
      have hrb := hr_bounds (n + 1) (by omega)
      have hs := (hexBump_props hrb.1 hrb.2.2.1).2.1
        ((q (n + 1) : ℝ) • z.2 - (p (n + 1) : ℝ) • z.1)
      have hs_kl : hexBump (r (n + 1)) ((q (n + 1) : ℝ) • z.2 - (p (n + 1) : ℝ) • z.1) l k =
          hexBump (r (n + 1)) ((q (n + 1) : ℝ) • z.2 - (p (n + 1) : ℝ) • z.1) k l :=
        congr_fun (congr_fun hs k) l
      rw [hs_kl]

  have hAt_entry_sub_one : ∀ (z : Euc 2 × Euc 2) (k l : Fin 2),
      |A_tilde z k l - (1 : Mat 2) k l| ≤ δ / 8 := by
    intro z k l
    have hsub : A_tilde z k l - (1 : Mat 2) k l =
        ∑' n : ℕ, η (n + 1) *
          hexBump (r (n + 1)) ((q (n + 1) : ℝ) • z.2 - (p (n + 1) : ℝ) • z.1) k l := by
      simp [A_tilde]
    rw [hsub, ← Real.norm_eq_abs]
    have hnorm_sum : Summable (fun n : ℕ =>
        ‖η (n + 1) *
          hexBump (r (n + 1)) ((q (n + 1) : ℝ) • z.2 - (p (n + 1) : ℝ) • z.1) k l‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => by rw [Real.norm_eq_abs]; exact hterm_abs_le n _ k l) hη_summable
    calc ‖∑' n : ℕ, η (n + 1) *
          hexBump (r (n + 1)) ((q (n + 1) : ℝ) • z.2 - (p (n + 1) : ℝ) • z.1) k l‖
        ≤ ∑' n : ℕ, ‖η (n + 1) *
            hexBump (r (n + 1)) ((q (n + 1) : ℝ) • z.2 - (p (n + 1) : ℝ) • z.1) k l‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, η (n + 1) :=
          Summable.tsum_le_tsum
            (fun n => by rw [Real.norm_eq_abs]; exact hterm_abs_le n _ k l)
            hnorm_sum hη_summable
      _ ≤ δ / 8 := hη_tsum_le

  have hAt_ell : ∀ (z : Euc 2 × Euc 2) (ξ : Euc 2),
      (1 - δ) * ‖ξ‖ ^ 2 ≤ quadForm (A_tilde z) ξ ∧
      quadForm (A_tilde z) ξ ≤ (1 + δ) * ‖ξ‖ ^ 2 := by
    intro z ξ
    have hqb := quadForm_bounds_of_entry_sub_one_le (hAt_entry_sub_one z) ξ
    constructor <;> nlinarith [hqb.1, hqb.2, sq_nonneg ‖ξ‖]

  let A₂ : Euc 2 → Mat 2 := fun y => A_tilde (y, α • y)
  let s_freq : ℕ → ℝ := fun j => (q j : ℝ) * α - (p j : ℝ)
  let L_tilde : ℕ → ℝ := fun j => (s_freq j)⁻¹

  have hs_freq_bounds : ∀ j : ℕ, 1 ≤ j →
      (q j : ℝ) / (q (j + 1) : ℝ) < s_freq j ∧
      s_freq j < (4 / 3 : ℝ) * ((q j : ℝ) / (q (j + 1) : ℝ)) ∧
      0 < s_freq j := by
    intro j hj
    have hqj_pos : (0 : ℝ) < (q j : ℝ) := hq_pos_real j hj
    have hqj1_pos : (0 : ℝ) < (q (j + 1) : ℝ) := hq_pos_real (j + 1) (by omega)
    have htb := hα_tail_bounds j hj
    have heq : s_freq j = (q j : ℝ) * (α - (p j : ℝ) / (q j : ℝ)) := by
      dsimp [s_freq]
      field_simp [hqj_pos.ne']
    have hlo : (q j : ℝ) / (q (j + 1) : ℝ) < s_freq j := by
      rw [heq, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_left htb.1 hqj_pos
    have hhi : s_freq j < (4 / 3 : ℝ) * ((q j : ℝ) / (q (j + 1) : ℝ)) := by
      rw [heq]
      have h1 := mul_lt_mul_of_pos_left htb.2 hqj_pos
      linarith [show (q j : ℝ) * ((4 / 3 : ℝ) / (q (j + 1) : ℝ)) =
        (4 / 3 : ℝ) * ((q j : ℝ) / (q (j + 1) : ℝ)) by ring]
    exact ⟨hlo, hhi, lt_trans (div_pos hqj_pos hqj1_pos) hlo⟩

  have hL_tilde_bounds : ∀ j : ℕ, 1 ≤ j →
      (3 / 4 : ℝ) * ((q (j + 1) : ℝ) / (q j : ℝ)) < L_tilde j ∧
      L_tilde j < (q (j + 1) : ℝ) / (q j : ℝ) ∧
      0 < L_tilde j := by
    intro j hj
    have hsb := hs_freq_bounds j hj
    have hqj_pos : (0 : ℝ) < (q j : ℝ) := hq_pos_real j hj
    have hqj1_pos : (0 : ℝ) < (q (j + 1) : ℝ) := hq_pos_real (j + 1) (by omega)
    have hL_pos : 0 < L_tilde j := inv_pos.mpr hsb.2.2
    have hlo : (3 / 4 : ℝ) * ((q (j + 1) : ℝ) / (q j : ℝ)) < L_tilde j := by
      have hinv := (inv_lt_inv₀
        (by positivity : 0 < (4 / 3 : ℝ) * ((q j : ℝ) / (q (j + 1) : ℝ))) hsb.2.2).mpr hsb.2.1
      have hsimp : ((4 / 3 : ℝ) * ((q j : ℝ) / (q (j + 1) : ℝ)))⁻¹ =
          (3 / 4 : ℝ) * ((q (j + 1) : ℝ) / (q j : ℝ)) := by field_simp
      rwa [hsimp] at hinv
    have hhi : L_tilde j < (q (j + 1) : ℝ) / (q j : ℝ) := by
      have hinv := (inv_lt_inv₀ hsb.2.2 (div_pos hqj_pos hqj1_pos)).mpr hsb.1
      rwa [inv_div] at hinv
    exact ⟨hlo, hhi, hL_pos⟩

  have hs_div_r_le_one : ∀ j : ℕ, 1 ≤ j → s_freq j / r j ≤ 1 := by
    intro j hj
    have hsb := hs_freq_bounds j hj
    have h64 := (hq_step j hj).2.2.1
    have hqj_ge1 : (1 : ℝ) ≤ (q j : ℝ) := by exact_mod_cast hq_ge_one j hj
    have hqj1_pos : (0 : ℝ) < (q (j + 1) : ℝ) := hq_pos_real (j + 1) (by omega)
    have hrat_le : (q j : ℝ) / (q (j + 1) : ℝ) ≤ (1 / 2 : ℝ) ^ j * r j := by
      have h1 : (q j : ℝ) / (q (j + 1) : ℝ) ≤ (q j : ℝ) ^ 2 / (q (j + 1) : ℝ) := by
        apply div_le_div_of_nonneg_right _ hqj1_pos.le
        nlinarith
      exact le_trans h1 h64
    have hrj_pos : 0 < r j := (hr_bounds j hj).1
    have hpow_half : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := by
      have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hj
      simpa using h
    have hs_le : s_freq j ≤ (2 / 3 : ℝ) * r j := by
      calc s_freq j
          ≤ (4 / 3 : ℝ) * ((q j : ℝ) / (q (j + 1) : ℝ)) := hsb.2.1.le
        _ ≤ (4 / 3 : ℝ) * ((1 / 2 : ℝ) ^ j * r j) :=
            mul_le_mul_of_nonneg_left hrat_le (by norm_num)
        _ ≤ (4 / 3 : ℝ) * ((1 / 2 : ℝ) * r j) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow_half hrj_pos.le) (by norm_num)
        _ = (2 / 3 : ℝ) * r j := by ring
    rw [div_le_iff₀ hrj_pos]
    linarith

  have hA₂_entry_eq : ∀ (y : Euc 2) (k l : Fin 2),
      A₂ y k l = (1 : Mat 2) k l +
        ∑' n : ℕ, η (n + 1) * hexBump (r (n + 1)) (s_freq (n + 1) • y) k l := by
    intro y k l
    simp only [A₂, A_tilde, Matrix.of_apply]
    congr 1
    refine tsum_congr fun n => ?_
    congr 2
    rw [smul_smul, ← sub_smul]

  have hA₂_smooth : IsSmoothMat A₂ := by
    intro k l
    have hfn : (fun y : Euc 2 => A₂ y k l) = fun y : Euc 2 =>
        (1 : Mat 2) k l +
          ∑' n : ℕ, η (n + 1) • hexBump (r (n + 1)) (s_freq (n + 1) • y) k l := by
      funext y
      simpa [smul_eq_mul] using hA₂_entry_eq y k l
    rw [hfn]
    refine contDiff_const.add ?_
    let C_deriv : ℕ → ℝ := fun m => Classical.choose (hexBump_iteratedFDeriv_bound m)
    refine contDiff_tsum (N := (⊤ : ℕ∞))
      (fun n => ?_)
      (fun m _ => hη_summable.mul_left (C_deriv m))
      (fun m n y _ => ?_)
    · have hrb := hr_bounds (n + 1) (by omega)
      exact (((hexBump_props hrb.1 hrb.2.2.1).1 k l).comp
        (contDiff_const_smul (s_freq (n + 1)))).const_smul (η (n + 1))
    · have hrb := hr_bounds (n + 1) (by omega)
      have hs_pos : 0 < s_freq (n + 1) := (hs_freq_bounds (n + 1) (by omega)).2.2
      have hCm_spec := Classical.choose_spec (hexBump_iteratedFDeriv_bound m)
      let H_n : Euc 2 → ℝ := fun u => hexBump (r (n + 1)) u k l
      have hH_smooth : ContDiff ℝ ∞ H_n :=
        (hexBump_props hrb.1 hrb.2.2.1).1 k l
      have hm_le : ((m : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      have hH_m : ContDiff ℝ m H_n :=
        hH_smooth.of_le hm_le
      have hcomp_m : ContDiff ℝ m (fun z : Euc 2 => H_n (s_freq (n + 1) • z)) :=
        (hH_smooth.comp (contDiff_const_smul (s_freq (n + 1)))).of_le hm_le
      change ‖iteratedFDeriv ℝ m (fun z : Euc 2 => η (n + 1) • H_n (s_freq (n + 1) • z)) y‖ ≤
        C_deriv m * η (n + 1)
      rw [iteratedFDeriv_const_smul_apply' hcomp_m.contDiffAt,
        congr_fun (iteratedFDeriv_comp_const_smul (s_freq (n + 1)) hH_m) y,
        norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (hη_pos (n + 1)),
        Real.norm_eq_abs, abs_of_pos (pow_pos hs_pos m)]
      have hderiv_le : ‖iteratedFDeriv ℝ m (fun u : Euc 2 => hexBump (r (n + 1)) u k l)
          (s_freq (n + 1) • y)‖ ≤ C_deriv m * (r (n + 1)) ^ (-(m : ℤ)) :=
        hCm_spec.2 (r (n + 1)) hrb.1 hrb.2.2.1 (s_freq (n + 1) • y) k l
      have hsr_le : (s_freq (n + 1) / r (n + 1)) ^ m ≤ 1 := by
        simpa using pow_le_pow_left₀ (div_nonneg hs_pos.le hrb.1.le)
          (hs_div_r_le_one (n + 1) (by omega)) m
      calc η (n + 1) * (s_freq (n + 1) ^ m *
            ‖iteratedFDeriv ℝ m (fun u : Euc 2 => hexBump (r (n + 1)) u k l)
              (s_freq (n + 1) • y)‖)
          ≤ η (n + 1) * (s_freq (n + 1) ^ m * (C_deriv m * (r (n + 1)) ^ (-(m : ℤ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hderiv_le (pow_nonneg hs_pos.le m))
              (hη_pos (n + 1)).le
        _ = (C_deriv m * η (n + 1)) * (s_freq (n + 1) / r (n + 1)) ^ m := by
            rw [zpow_neg, zpow_natCast, div_pow]
            ring
        _ ≤ C_deriv m * η (n + 1) :=
            mul_le_of_le_one_right (mul_nonneg hCm_spec.1.le (hη_pos (n + 1)).le) hsr_le

  have hA₂_ell : IsSymmElliptic A₂ (1 - δ) (1 + δ) :=
    ⟨fun y => hAt_symm (y, α • y), fun y ξ => hAt_ell (y, α • y) ξ⟩

  have hA₂_negS : ∀ y : Euc 2,
      (-reflS) * A₂ ((Matrix.toEuclideanLin (-reflS).transpose) y) * (-reflS).transpose = A₂ y := by
    intro y
    let y' : Euc 2 := (Matrix.toEuclideanLin (-reflS).transpose) y
    ext k l
    rw [neg_reflS_conj_apply, hA₂_entry_eq y' k l, hA₂_entry_eq y k l, mul_add, ← tsum_mul_left]
    congr 1
    · rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases l with rfl | rfl <;>
        simp [Matrix.one_apply]
    · refine tsum_congr fun n => ?_
      have hrb := hr_bounds (n + 1) (by omega)
      have hd6 := (hexBump_props hrb.1 hrb.2.2.1).2.2.2.1 (-reflS) isD6Matrix_neg_reflS
        (s_freq (n + 1) • y)
      have hlin : (Matrix.toEuclideanLin (-reflS).transpose) (s_freq (n + 1) • y) =
          s_freq (n + 1) • y' := map_smul _ _ _
      rw [hlin] at hd6
      have hentry := congr_fun (congr_fun hd6 k) l
      rw [neg_reflS_conj_apply] at hentry
      calc (if k = l then (1 : ℝ) else -1) *
            (η (n + 1) * hexBump (r (n + 1)) (s_freq (n + 1) • y') k l)
          = η (n + 1) *
              ((if k = l then (1 : ℝ) else -1) *
                hexBump (r (n + 1)) (s_freq (n + 1) • y') k l) := by ring
        _ = η (n + 1) * hexBump (r (n + 1)) (s_freq (n + 1) • y) k l := by rw [hentry]

  -- Step 5: Fixed-datum Dirichlet blow-up for j = n + 2 ≥ 2
  have hL_lt_next_rL : ∀ k : ℕ, 1 ≤ k → L_tilde k < r (k + 1) * L_tilde (k + 1) := by
    intro k hk
    have hLb_k := hL_tilde_bounds k hk
    have hLb_k1 := hL_tilde_bounds (k + 1) (by omega)
    have h67 : 2 * ((q (k + 1) : ℝ) / (q k : ℝ)) <
        r (k + 1) * ((q (k + 2) : ℝ) / (q (k + 1) : ℝ)) := by
      simpa [Nat.add_sub_cancel] using ((hq_step (k + 1) (by omega)).2.2.2.2.1 (by omega)).1
    have hrk1_pos : 0 < r (k + 1) := (hr_bounds (k + 1) (by omega)).1
    calc L_tilde k
        < (q (k + 1) : ℝ) / (q k : ℝ) := hLb_k.2.1
      _ < (1 / 2 : ℝ) * (r (k + 1) * ((q (k + 2) : ℝ) / (q (k + 1) : ℝ))) := by linarith
      _ < (3 / 4 : ℝ) * (r (k + 1) * ((q (k + 2) : ℝ) / (q (k + 1) : ℝ))) := by
          have hpos : 0 < r (k + 1) * ((q (k + 2) : ℝ) / (q (k + 1) : ℝ)) :=
            mul_pos hrk1_pos (div_pos (hq_pos_real (k + 2) (by omega))
              (hq_pos_real (k + 1) (by omega)))
          linarith
      _ = r (k + 1) * ((3 / 4 : ℝ) * ((q (k + 2) : ℝ) / (q (k + 1) : ℝ))) := by ring
      _ < r (k + 1) * L_tilde (k + 1) :=
          mul_lt_mul_of_pos_left hLb_k1.1 hrk1_pos

  have hrL_mono : ∀ k m : ℕ, 1 ≤ k → k ≤ m → r k * L_tilde k ≤ r m * L_tilde m := by
    intro k m hk hkm
    have hd : ∀ t : ℕ, r k * L_tilde k ≤ r (k + t) * L_tilde (k + t) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hr_lt1 : r (k + t) < 1 := lt_trans (hr_bounds (k + t) (by omega)).2.2.1 (by norm_num)
        have hL_pos : 0 < L_tilde (k + t) := (hL_tilde_bounds (k + t) (by omega)).2.2
        have h1 : r (k + t) * L_tilde (k + t) < L_tilde (k + t) := by nlinarith
        exact le_trans ih (le_of_lt (lt_trans h1 (hL_lt_next_rL (k + t) (by omega))))
    have hdiff : k + (m - k) = m := Nat.add_sub_of_le hkm
    rw [← hdiff]
    exact hd (m - k)

  let R_j : ℕ → ℝ := fun j => L_tilde j / 2
  have hR_j_pos : ∀ j : ℕ, 1 ≤ j → 0 < R_j j := fun j hj =>
    half_pos (hL_tilde_bounds j hj).2.2

  have hA₂_local_unit_ball : ∀ (j : ℕ), 2 ≤ j →
      ∀ x ∈ Metric.closedBall (0 : Euc 2) 1,
        matOpNorm (A₂ (R_j j • x) -
          (A_per_of q j (R_j j • x) + η j • (zetaBump (r j) (‖x‖ / 2) • radialMatVec x))) ≤
          (1 / 10 : ℝ) * δ_ball j := by
    intro j hj2 x hx
    have hj1 : 1 ≤ j := by omega
    have hx_norm : ‖x‖ ≤ 1 := by simpa using hx
    let y : Euc 2 := R_j j • x
    have hy_norm : ‖y‖ ≤ R_j j := by
      dsimp [y]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hR_j_pos j hj1)]
      exact mul_le_of_le_one_right (hR_j_pos j hj1).le hx_norm
    have hvanish : ∀ n : ℕ, j ≤ n →
        hexBump (r (n + 1)) (s_freq (n + 1) • y) = 0 := by
      intro n hjn
      have hrb := hr_bounds (n + 1) (by omega)
      apply (hexBump_props hrb.1 hrb.2.2.1).2.2.2.2.2.2
      have hL_lt : R_j j < r (n + 1) * L_tilde (n + 1) := by
        have h1 : R_j j < L_tilde j := half_lt_self (hL_tilde_bounds j hj1).2.2
        have h2 : L_tilde j < r (j + 1) * L_tilde (j + 1) := hL_lt_next_rL j hj1
        have h3 : r (j + 1) * L_tilde (j + 1) ≤ r (n + 1) * L_tilde (n + 1) :=
          hrL_mono (j + 1) (n + 1) (by omega) (by omega)
        exact lt_of_lt_of_le (lt_trans h1 h2) h3
      have hLn_pos : 0 < L_tilde (n + 1) := (hL_tilde_bounds (n + 1) (by omega)).2.2
      have hsn_pos : 0 < s_freq (n + 1) := (hs_freq_bounds (n + 1) (by omega)).2.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsn_pos]
      have hle : s_freq (n + 1) * ‖y‖ ≤ s_freq (n + 1) * R_j j :=
        mul_le_mul_of_nonneg_left hy_norm hsn_pos.le
      have hlt : s_freq (n + 1) * R_j j < r (n + 1) := by
        have hmul := (div_lt_iff₀ hLn_pos).mpr hL_lt
        have heq : R_j j / L_tilde (n + 1) = s_freq (n + 1) * R_j j := by
          dsimp [L_tilde]
          rw [div_inv_eq_mul, mul_comm]
        rwa [heq] at hmul
      exact lt_of_le_of_lt hle hlt
    have hbump_j : hexBump (r j) (s_freq j • y) =
        zetaBump (r j) (‖x‖ / 2) • radialMatVec x := by
      have hsR : s_freq j • y = (1 / 2 : ℝ) • x := by
        dsimp [y, R_j, L_tilde]
        rw [smul_smul]
        have hne : s_freq j ≠ 0 := (hs_freq_bounds j hj1).2.2.ne'
        congr 1
        field_simp [hne]
      rw [hsR]
      have hrb := hr_bounds j hj1
      have hhalf : ‖(1 / 2 : ℝ) • x‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        linarith
      rw [(hexBump_props hrb.1 hrb.2.2.1).2.2.2.2.2.1 _ hhalf, radialMatVec_half_smul]
      congr 2
      rw [norm_smul, Real.norm_eq_abs]
      norm_num
      ring
    have hA₂_trunc : A₂ y =
        (1 + ∑ i ∈ Finset.Ico 1 j, η i • hexBump (r i) (s_freq i • y)) +
          η j • (zetaBump (r j) (‖x‖ / 2) • radialMatVec x) := by
      ext k l
      rw [hA₂_entry_eq y k l]
      have htsum : (∑' n : ℕ, η (n + 1) * hexBump (r (n + 1)) (s_freq (n + 1) • y) k l) =
          ∑ n ∈ Finset.range j, η (n + 1) * hexBump (r (n + 1)) (s_freq (n + 1) • y) k l := by
        refine tsum_eq_sum fun n hn => ?_
        have hjn : j ≤ n := not_lt.mp (by simpa using hn)
        simp [hvanish n hjn]
      rw [htsum]
      have hj_succ : j = (j - 1) + 1 := (Nat.sub_add_cancel hj1).symm
      conv_lhs => rw [hj_succ, Finset.sum_range_succ, ← hj_succ]
      rw [hbump_j]
      have hrange_eq : (∑ n ∈ Finset.range (j - 1),
          η (n + 1) * hexBump (r (n + 1)) (s_freq (n + 1) • y) k l) =
          ∑ i ∈ Finset.Ico 1 j, η i * hexBump (r i) (s_freq i • y) k l := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [add_comm 1 n]
      rw [hrange_eq]
      simp [Matrix.sum_apply, add_assoc]
    have hdiff_eq : A₂ y -
        (A_per_of q j y + η j • (zetaBump (r j) (‖x‖ / 2) • radialMatVec x)) =
        ∑ i ∈ Finset.Ico 1 j,
          η i • (hexBump (r i) (s_freq i • y) -
            hexBump (r i) (((q i : ℝ) * α_rat_of q j - (p i : ℝ)) • y)) := by
      rw [hA₂_trunc]
      dsimp only [A_per_of, p]
      have hsub :
          (1 + ∑ i ∈ Finset.Ico 1 j, η i • hexBump (r i) (s_freq i • y)) +
            η j • (zetaBump (r j) (‖x‖ / 2) • radialMatVec x) -
          ((1 + ∑ i ∈ Finset.Ico 1 j, η i • hexBump (r i) (((q i : ℝ) * α_rat_of q j - (p_of q i : ℝ)) • y)) +
            η j • (zetaBump (r j) (‖x‖ / 2) • radialMatVec x)) =
          (∑ i ∈ Finset.Ico 1 j, η i • hexBump (r i) (s_freq i • y)) -
          (∑ i ∈ Finset.Ico 1 j, η i • hexBump (r i) (((q i : ℝ) * α_rat_of q j - (p_of q i : ℝ)) • y)) := by
        abel
      rw [hsub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_sub]
    rw [hdiff_eq]
    have h66_prev := (hq_step (j - 1) (by omega)).2.2.2.1
    have hj_sub_add : (j - 1) + 1 = j := Nat.sub_add_cancel hj1
    rw [hj_sub_add] at h66_prev
    have hΔR : (α - α_rat_of q j) * R_j j = 1 / (2 * (q j : ℝ)) := by
      dsimp [α_rat_of, R_j, L_tilde, s_freq, p]
      have hqj_ne : (q j : ℝ) ≠ 0 := (hq_pos_real j hj1).ne'
      have hsub_ne : (q j : ℝ) * α - (p_of q j : ℝ) ≠ 0 := (hs_freq_bounds j hj1).2.2.ne'
      have h1 : α - (p_of q j : ℝ) / (q j : ℝ) = ((q j : ℝ) * α - (p_of q j : ℝ)) / (q j : ℝ) := by
        field_simp [hqj_ne]
      rw [h1]
      field_simp [hqj_ne, hsub_ne]
    calc matOpNorm (∑ i ∈ Finset.Ico 1 j,
          η i • (hexBump (r i) (s_freq i • y) -
            hexBump (r i) (((q i : ℝ) * α_rat_of q j - (p i : ℝ)) • y)))
        ≤ ∑ i ∈ Finset.Ico 1 j,
            matOpNorm (η i • (hexBump (r i) (s_freq i • y) -
              hexBump (r i) (((q i : ℝ) * α_rat_of q j - (p i : ℝ)) • y))) :=
          matOpNorm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.Ico 1 j, (C₀' / r i) * ((q i : ℝ) / (q j : ℝ)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
          have hrb_i := hr_bounds i hi1
          rw [matOpNorm_smul, abs_of_pos (hη_pos i)]
          have hlip_i := h_lip hrb_i.1 hrb_i.2.2.1 (s_freq i • y)
            (((q i : ℝ) * α_rat_of q j - (p i : ℝ)) • y)
          have hdiff_vec : s_freq i • y - ((q i : ℝ) * α_rat_of q j - (p i : ℝ)) • y =
              ((q i : ℝ) * (α - α_rat_of q j)) • y := by
            rw [← sub_smul]
            congr 1
            dsimp [s_freq, p]
            ring
          have hα_pos_diff : 0 < α - α_rat_of q j := by
            dsimp [α_rat_of, p]
            exact lt_trans (inv_pos.mpr (hq_pos_real (j + 1) (by omega)))
              (hα_tail_bounds j hj1).1
          have hqi_pos : (0 : ℝ) < (q i : ℝ) := hq_pos_real i hi1
          have hnorm_vec : ‖s_freq i • y - ((q i : ℝ) * α_rat_of q j - (p i : ℝ)) • y‖ ≤
              (q i : ℝ) / (2 * (q j : ℝ)) := by
            rw [hdiff_vec, norm_smul, Real.norm_eq_abs,
              abs_of_pos (mul_pos hqi_pos hα_pos_diff)]
            calc ((q i : ℝ) * (α - α_rat_of q j)) * ‖y‖
                ≤ ((q i : ℝ) * (α - α_rat_of q j)) * R_j j :=
                  mul_le_mul_of_nonneg_left hy_norm (by positivity)
              _ = (q i : ℝ) * ((α - α_rat_of q j) * R_j j) := by ring
              _ = (q i : ℝ) / (2 * (q j : ℝ)) := by rw [hΔR]; ring
          have hqi_div_le : (q i : ℝ) / (2 * (q j : ℝ)) ≤ (q i : ℝ) / (q j : ℝ) := by
            have hqj_pos : (0 : ℝ) < (q j : ℝ) := hq_pos_real j hj1
            exact div_le_div_of_nonneg_left hqi_pos.le hqj_pos (by linarith)
          calc η i * matOpNorm (hexBump (r i) (s_freq i • y) -
                hexBump (r i) (((q i : ℝ) * α_rat_of q j - (p i : ℝ)) • y))
              ≤ 1 * ((C₀' / r i) * ‖s_freq i • y - ((q i : ℝ) * α_rat_of q j - (p i : ℝ)) • y‖) :=
                mul_le_mul (hη_le_one i) hlip_i (by unfold matOpNorm; positivity) zero_le_one
            _ ≤ (C₀' / r i) * ((q i : ℝ) / (q j : ℝ)) := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_left (le_trans hnorm_vec hqi_div_le) (by positivity)
      _ = ∑ i ∈ Finset.Icc 1 (j - 1), (C₀' / r i) * ((q i : ℝ) / (q j : ℝ)) := by
          have hset : Finset.Ico 1 j = Finset.Icc 1 (j - 1) := by
            ext m
            simp only [Finset.mem_Ico, Finset.mem_Icc]
            omega
          rw [hset]
      _ ≤ (1 / 10 : ℝ) * δ_ball j := h66_prev

  -- Obtain Poincaré constant on balls in ℝ²
  obtain ⟨C_P, hC_P_pos, h_poinc_ball⟩ := poincare_ball_mean_zero 2 (le_refl 2)

  -- Construct sequence of 2D unit-ball solutions v_seq n at scale j = n + 2
  have hv_exists : ∀ n : ℕ,
      let j : ℕ := n + 2
      let A_sc : Euc 2 → Mat 2 := fun x => A₂ (R_j j • x)
      ∃ v : Euc 2 → ℝ,
        ContDiffOn ℝ ∞ v (Metric.closedBall (0 : Euc 2) 1) ∧
        IsClassicalEllipticSol A_sc (Metric.ball (0 : Euc 2) 1) v ∧
        IsWeakEllipticSol A_sc (Metric.ball (0 : Euc 2) 1) v ∧
        (∀ x ∈ Metric.sphere (0 : Euc 2) 1, v x = x 0) ∧
        (∀ x ∈ Metric.ball (0 : Euc 2) 1, |v x| ≤ 1) ∧
        ballL2GradNorm 1 v ≤ 2 * Real.sqrt Real.pi ∧
        BddAbove (Set.range fun x : Metric.ball (0 : Euc 2) (1 / 2) => ‖gradVec v x.1‖) ∧
        ((2 : ℝ) ^ (-(16 : ℤ)) / C_P) * c₀ * (j : ℝ) ≤ ballL2GradAvg (32 * r j) v ∧
        ballL2GradAvg (32 * r j) v ≤ ballLinfGrad (1 / 2) v := by
    intro n
    let j : ℕ := n + 2
    have hj2 : 2 ≤ j := by omega
    have hj1 : 1 ≤ j := by omega
    have hrj := hr_bounds j hj1
    let A_sc : Euc 2 → Mat 2 := fun x => A₂ (R_j j • x)
    have hA_sc_s : IsSmoothMat A_sc := fun k l =>
      (hA₂_smooth k l).comp (contDiff_const_smul (R_j j))
    have hA_sc_ell34 : IsSymmElliptic A_sc (3 / 4) (5 / 4) := by
      refine ⟨fun x => hA₂_ell.1 (R_j j • x), fun x ξ => ?_⟩
      have h := hA₂_ell.2 (R_j j • x) ξ
      constructor <;> nlinarith [h.1, h.2, sq_nonneg ‖ξ‖]
    have hA_sc_ell12 : IsSymmElliptic A_sc (1 / 2) 2 := by
      refine ⟨hA_sc_ell34.1, fun x ξ => ?_⟩
      have h := hA_sc_ell34.2 x ξ
      constructor <;> nlinarith [h.1, h.2, sq_nonneg ‖ξ‖]
    obtain ⟨v_j, hv_j_c, hv_j_sol, hv_j_bdry1⟩ :=
      hPDE.dirichlet_ball_exists 1 zero_lt_one A_sc hA_sc_s hA_sc_ell12 1
    have hv_j_bdry : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, v_j x = x 0 := by
      intro x hx; simpa using hv_j_bdry1 x hx

    -- Periodic comparison operator and solution v_per
    let A_per_R : Euc 2 → Mat 2 :=
      fun x => A_per_of q j (R_j j • x) + η j • (zetaBump (r j) (‖x‖ / 2) • radialMatVec x)
    have hAp := hA_per_props hj1 q (hq_ge_one j hj1)
    have hA_per_R_s : IsSmoothMat A_per_R := by
      intro k l
      have h1 : ContDiff ℝ ∞ (fun x : Euc 2 => A_per_of q j (R_j j • x) k l) :=
        (hAp.1 k l).comp (contDiff_const_smul (R_j j))
      have h2 : ContDiff ℝ ∞ (fun x : Euc 2 =>
          (η j • (zetaBump (r j) (‖x‖ / 2) • radialMatVec x)) k l) :=
        contDiff_const.mul (scaledBump_smooth hrj.1 hrj.2.2.1 k l)
      exact h1.add h2
    have hA_per_R_ell12 : IsSymmElliptic A_per_R (1 / 2) 2 := by
      refine ⟨fun x => ?_, fun x ξ => ?_⟩
      · ext a b
        have hs1 := congr_fun (congr_fun (hAp.2.2.2.1 (R_j j • x)) a) b
        have hs2 := congr_fun (congr_fun (radialMatVec_props x).1 a) b
        simp only [A_per_R, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]
        simp only [Matrix.transpose_apply] at hs1 hs2
        rw [hs1, hs2]
      · have hentry : ∀ k l : Fin 2, |A_per_R x k l - (1 : Mat 2) k l| ≤ 1 / 4 := by
          intro k l
          have hnorm_le : matOpNorm (A_per_R x - 1) ≤ 1 / 4 := by
            have hdecomp : A_per_R x - 1 = (A_per_of q j (R_j j • x) - 1) +
                (η j * zetaBump (r j) (‖x‖ / 2)) • radialMatVec x := by
              dsimp [A_per_R]; rw [smul_smul]; abel
            rw [hdecomp]
            have hzb := (zetaBump_props hrj.1 hrj.2.2.1).2.1 (‖x‖ / 2)
            have h2_le : matOpNorm ((η j * zetaBump (r j) (‖x‖ / 2)) • radialMatVec x) ≤ η j := by
              rw [matOpNorm_smul, abs_of_nonneg (mul_nonneg (hη_pos j).le hzb.1)]
              calc (η j * zetaBump (r j) (‖x‖ / 2)) * matOpNorm (radialMatVec x)
                  ≤ (η j * 1) * 1 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hzb.2 (hη_pos j).le)
                      (radialMatVec_props x).2.2.1
                      (by unfold matOpNorm; positivity) (by positivity)
                _ = η j := by ring
            calc matOpNorm ((A_per_of q j (R_j j • x) - 1) +
                  (η j * zetaBump (r j) (‖x‖ / 2)) • radialMatVec x)
                ≤ matOpNorm (A_per_of q j (R_j j • x) - 1) +
                    matOpNorm ((η j * zetaBump (r j) (‖x‖ / 2)) • radialMatVec x) :=
                  matOpNorm_add_le _ _
              _ ≤ δ / 8 + η_ss := add_le_add (hAp.2.2.2.2 _) (le_trans h2_le (hη_le_ss j).2)
              _ ≤ 1 / 4 := by linarith
          exact le_trans (abs_entry_le_matOpNorm (A_per_R x - 1) k l) hnorm_le
        have hqb := quadForm_bounds_of_entry_sub_one_le hentry ξ
        constructor <;> nlinarith [hqb.1, hqb.2, sq_nonneg ‖ξ‖]
    obtain ⟨v_per, hv_per_c, hv_per_sol, hv_per_bdry1⟩ :=
      hPDE.dirichlet_ball_exists 1 zero_lt_one A_per_R hA_per_R_s hA_per_R_ell12 1
    have hv_per_bdry : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, v_per x = x 0 := by
      intro x hx; simpa using hv_per_bdry1 x hx

    -- Apply StepRel at j to v_per and perturbation bound to v_j - v_per
    obtain ⟨α_j, C'_j, hα_lo, hα_hi, hC'_pos, h65, h_ss_j⟩ :=
      (hq_step j hj1).2.2.2.2.2
    have h4qj_lt_Rj : 4 * (q j : ℝ) < R_j j := by
      have hLb := (hL_tilde_bounds j hj1).1
      have h64 := (hq_step j hj1).2.2.1
      have hqj_pos : (0 : ℝ) < (q j : ℝ) := hq_pos_real j hj1
      have hqj1_pos : (0 : ℝ) < (q (j + 1) : ℝ) := hq_pos_real (j + 1) (by omega)
      have hrj_small : (1 / 2 : ℝ) ^ j * r j < 1 / 32 := by
        have hph : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc (1 / 2 : ℝ) ^ j * r j
            ≤ 1 * r j := mul_le_mul_of_nonneg_right hph hrj.1.le
          _ < 1 * (1 / 16 : ℝ) / 2 := by linarith [hrj.2.1, show (2 : ℝ) ^ (-(100 : ℤ)) < 1 / 32 by norm_num]
          _ = 1 / 32 := by norm_num
      have hrat_gt : 32 * (q j : ℝ) < (q (j + 1) : ℝ) / (q j : ℝ) := by
        have h1 : (q j : ℝ) ^ 2 < (1 / 32 : ℝ) * (q (j + 1) : ℝ) := by
          have h2 := (div_le_iff₀ hqj1_pos).mp h64
          nlinarith
        rw [lt_div_iff₀ hqj_pos]
        nlinarith
      dsimp [R_j]
      linarith
    have hCR_le : C'_j * Real.sqrt ((q j : ℝ) / R_j j) ≤ δ_ball j := by
      have hLb := (hL_tilde_bounds j hj1).1
      have hqj_pos : (0 : ℝ) < (q j : ℝ) := hq_pos_real j hj1
      have hqj1_pos : (0 : ℝ) < (q (j + 1) : ℝ) := hq_pos_real (j + 1) (by omega)
      have hRj_gt : (3 / 8 : ℝ) * ((q (j + 1) : ℝ) / (q j : ℝ)) < R_j j := by
        dsimp [R_j]; linarith
      have hdiv_le : (q j : ℝ) / R_j j ≤ (8 / 3 : ℝ) * (q j : ℝ) ^ 2 / (q (j + 1) : ℝ) := by
        rw [div_le_iff₀ (hR_j_pos j hj1)]
        have h1 : (3 / 8 : ℝ) * ((q (j + 1) : ℝ) / (q j : ℝ)) * ((8 / 3 : ℝ) * (q j : ℝ) ^ 2 / (q (j + 1) : ℝ)) =
            (q j : ℝ) := by
          field_simp [hqj_pos.ne', hqj1_pos.ne']
        have hnonneg : 0 ≤ (8 / 3 : ℝ) * (q j : ℝ) ^ 2 / (q (j + 1) : ℝ) := by positivity
        nlinarith
      calc C'_j * Real.sqrt ((q j : ℝ) / R_j j)
          ≤ C'_j * Real.sqrt ((8 / 3 : ℝ) * (q j : ℝ) ^ 2 / (q (j + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) hC'_pos.le
        _ ≤ δ_ball j := h65
    have hv_per_lower := h_ss_j (R_j j) h4qj_lt_Rj v_per hv_per_c hv_per_sol hv_per_bdry hCR_le
    have hw_l2 : ballL2Norm 1 (fun x => v_j x - v_per x) ≤ δ_ball j := by
      have hpert := dirichlet_ball1_perturbation_l2 hA_sc_s hA_per_R_s hA_sc_ell34 hA_per_R_ell12
        (by positivity : 0 ≤ (1 / 10 : ℝ) * δ_ball j)
        (fun x hx => hA₂_local_unit_ball j hj2 x (Metric.ball_subset_closedBall hx))
        hv_j_c hv_per_c hv_j_sol hv_per_sol hv_j_bdry hv_per_bdry
      linarith

    -- Deduce L² lower bound for v_j on B_{32 r_j}(0)
    let Br := Metric.ball (0 : Euc 2) (32 * r j)
    have h32r_pos : 0 < 32 * r j := by linarith [hrj.1]
    have hV_pos : 0 < (volume Br).toReal := (volume_ball_two_toReal h32r_pos).2
    have hBr_sub_B1 : Br ⊆ Metric.ball (0 : Euc 2) 1 :=
      Metric.ball_subset_ball (by linarith [hrj.2.2.2.1])
    have hw_sq_int_B1 : IntegrableOn (fun x => (v_j x - v_per x) ^ 2)
        (Metric.ball (0 : Euc 2) 1) volume :=
      (((hv_j_c.sub hv_per_c).continuousOn.pow 2).integrableOn_compact
        (isCompact_closedBall (0 : Euc 2) 1)).mono_set Metric.ball_subset_closedBall
    have hvj_sq_int_Br : IntegrableOn (fun x => (v_j x) ^ 2) Br volume :=
      ((hv_j_c.continuousOn.pow 2).integrableOn_compact
        (isCompact_closedBall (0 : Euc 2) 1)).mono_set
        (Set.Subset.trans hBr_sub_B1 Metric.ball_subset_closedBall)
    have hvper_sq_int_Br : IntegrableOn (fun x => (v_per x) ^ 2) Br volume :=
      ((hv_per_c.continuousOn.pow 2).integrableOn_compact
        (isCompact_closedBall (0 : Euc 2) 1)).mono_set
        (Set.Subset.trans hBr_sub_B1 Metric.ball_subset_closedBall)
    have hw_Br_le : (∫ x in Br, (v_j x - v_per x) ^ 2) ≤ (δ_ball j) ^ 2 := by
      have hsub_int : (∫ x in Br, (v_j x - v_per x) ^ 2) ≤
          ∫ x in Metric.ball (0 : Euc 2) 1, (v_j x - v_per x) ^ 2 :=
        setIntegral_mono_set hw_sq_int_B1
          (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hBr_sub_B1)
      have hB1_nonneg : 0 ≤ ∫ x in Metric.ball (0 : Euc 2) 1, (v_j x - v_per x) ^ 2 :=
        setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
      have hsq : (∫ x in Metric.ball (0 : Euc 2) 1, (v_j x - v_per x) ^ 2) ≤ (δ_ball j) ^ 2 := by
        have h1 : (ballL2Norm 1 (fun x => v_j x - v_per x)) ^ 2 ≤ (δ_ball j) ^ 2 := by
          nlinarith [hw_l2, show 0 ≤ ballL2Norm 1 (fun x => v_j x - v_per x) from Real.sqrt_nonneg _]
        unfold ballL2Norm at h1
        rwa [Real.sq_sqrt hB1_nonneg] at h1
      exact le_trans hsub_int hsq
    have hr_pow_le : (r j) ^ 2 ≤ (r j) ^ α_j := by
      have hr_le1 : r j ≤ 1 := le_of_lt (lt_trans hrj.2.2.1 (by norm_num))
      have hα_le2 : α_j ≤ 2 := by linarith [hα_lo, hη_pos j]
      have hr2_eq : (r j) ^ 2 = (r j) ^ (2 : ℝ) := (Real.rpow_natCast (r j) 2).symm
      rw [hr2_eq]
      exact Real.rpow_le_rpow_of_exponent_ge hrj.1 hr_le1 hα_le2
    have hδ_le_α : δ_ball j ≤
        (2 : ℝ) ^ (-(11 : ℤ)) * Real.sqrt (volume Br).toReal * (r j) ^ α_j := by
      dsimp [δ_ball, Br]
      exact mul_le_mul_of_nonneg_left hr_pow_le (by positivity)
    have hvper_sq_lo : ((2 : ℝ) ^ (-(10 : ℤ)) * Real.sqrt (volume Br).toReal * (r j) ^ α_j) ^ 2 ≤
        ∫ x in Br, (v_per x) ^ 2 := by
      have hnonneg : 0 ≤ ∫ x in Br, (v_per x) ^ 2 :=
        setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
      have hsq : ((2 : ℝ) ^ (-(10 : ℤ)) * Real.sqrt (volume Br).toReal * (r j) ^ α_j) ^ 2 ≤
          (Real.sqrt (∫ x in Br, (v_per x) ^ 2)) ^ 2 := by
        have hpos_lhs : 0 ≤ (2 : ℝ) ^ (-(10 : ℤ)) * Real.sqrt (volume Br).toReal * (r j) ^ α_j := by
          positivity
        nlinarith [hv_per_lower]
      rwa [Real.sq_sqrt hnonneg] at hsq
    have htri_sq : (∫ x in Br, (v_per x) ^ 2) ≤
        2 * (∫ x in Br, (v_j x) ^ 2) + 2 * (∫ x in Br, (v_j x - v_per x) ^ 2) := by
      have hw_Br : IntegrableOn (fun x => (v_j x - v_per x) ^ 2) Br volume :=
        hw_sq_int_B1.mono_set hBr_sub_B1
      have hmono := setIntegral_mono_on hvper_sq_int_Br
        ((hvj_sq_int_Br.const_mul 2).add (hw_Br.const_mul 2)) measurableSet_ball
        fun x _ => by simp only [Pi.add_apply]; nlinarith [sq_nonneg (2 * v_j x - v_per x)]
      rwa [integral_add' (hvj_sq_int_Br.const_mul 2) (hw_Br.const_mul 2),
        integral_const_mul, integral_const_mul] at hmono
    have hvj_avg_lo : (2 : ℝ) ^ (-(11 : ℤ)) * (r j) ^ α_j ≤
        Real.sqrt ((volume Br).toReal⁻¹ * (∫ x in Br, (v_j x) ^ 2)) := by
      have hw_α_sq : (∫ x in Br, (v_j x - v_per x) ^ 2) ≤
          ((2 : ℝ) ^ (-(11 : ℤ)) * Real.sqrt (volume Br).toReal * (r j) ^ α_j) ^ 2 := by
        have hδ_pos : 0 ≤ δ_ball j := (hδ_ball_pos j hj1).le
        exact le_trans hw_Br_le (by nlinarith [hδ_le_α])
      have hvj_sq_lo : ((2 : ℝ) ^ (-(11 : ℤ)) * Real.sqrt (volume Br).toReal * (r j) ^ α_j) ^ 2 ≤
          ∫ x in Br, (v_j x) ^ 2 := by
        have hpow_rel : ((2 : ℝ) ^ (-(10 : ℤ)) * Real.sqrt (volume Br).toReal * (r j) ^ α_j) ^ 2 =
            4 * ((2 : ℝ) ^ (-(11 : ℤ)) * Real.sqrt (volume Br).toReal * (r j) ^ α_j) ^ 2 := by
          ring_nf
        linarith
      have havg_sq : ((2 : ℝ) ^ (-(11 : ℤ)) * (r j) ^ α_j) ^ 2 ≤
          (volume Br).toReal⁻¹ * (∫ x in Br, (v_j x) ^ 2) := by
        have hlhs : ((2 : ℝ) ^ (-(11 : ℤ)) * Real.sqrt (volume Br).toReal * (r j) ^ α_j) ^ 2 =
            (volume Br).toReal * ((2 : ℝ) ^ (-(11 : ℤ)) * (r j) ^ α_j) ^ 2 := by
          have hsqV : (Real.sqrt (volume Br).toReal) ^ 2 = (volume Br).toReal :=
            Real.sq_sqrt hV_pos.le
          calc ((2 : ℝ) ^ (-(11 : ℤ)) * Real.sqrt (volume Br).toReal * (r j) ^ α_j) ^ 2
              = (Real.sqrt (volume Br).toReal) ^ 2 * ((2 : ℝ) ^ (-(11 : ℤ)) * (r j) ^ α_j) ^ 2 := by
                ring
            _ = (volume Br).toReal * ((2 : ℝ) ^ (-(11 : ℤ)) * (r j) ^ α_j) ^ 2 := by rw [hsqV]
        rw [hlhs] at hvj_sq_lo
        calc ((2 : ℝ) ^ (-(11 : ℤ)) * (r j) ^ α_j) ^ 2
            = (volume Br).toReal⁻¹ * ((volume Br).toReal * ((2 : ℝ) ^ (-(11 : ℤ)) * (r j) ^ α_j) ^ 2) := by
              rw [← mul_assoc, inv_mul_cancel₀ hV_pos.ne', one_mul]
          _ ≤ (volume Br).toReal⁻¹ * (∫ x in Br, (v_j x) ^ 2) :=
              mul_le_mul_of_nonneg_left hvj_sq_lo (inv_nonneg.mpr hV_pos.le)
      have hlhs_nonneg : 0 ≤ (2 : ℝ) ^ (-(11 : ℤ)) * (r j) ^ α_j :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg hrj.1.le α_j)
      calc (2 : ℝ) ^ (-(11 : ℤ)) * (r j) ^ α_j
          = Real.sqrt (((2 : ℝ) ^ (-(11 : ℤ)) * (r j) ^ α_j) ^ 2) :=
            (Real.sqrt_sq hlhs_nonneg).symm
        _ ≤ Real.sqrt ((volume Br).toReal⁻¹ * (∫ x in Br, (v_j x) ^ 2)) :=
            Real.sqrt_le_sqrt havg_sq

    -- Oddness in x₁ and mean-zero Poincaré blow-up
    have hA_sc_negS : ∀ y : Euc 2,
        (-reflS) * A_sc ((Matrix.toEuclideanLin (-reflS).transpose) y) * (-reflS).transpose =
          A_sc y := by
      intro y
      dsimp only [A_sc]
      have hsmul : R_j j • (Matrix.toEuclideanLin (-reflS).transpose y) =
          Matrix.toEuclideanLin (-reflS).transpose (R_j j • y) := (map_smul _ _ _).symm
      rw [hsmul, hA₂_negS (R_j j • y)]
    have hmean_zero : (∫ y in Br, v_j y) = 0 :=
      (dirichlet_ball_odd_x1 zero_lt_one hA_sc_s hA_sc_ell12 hA_sc_negS
        hv_j_c hv_j_sol hv_j_bdry1).2 (32 * r j) h32r_pos (by linarith [hrj.2.2.2.1])
    have hvj_c_Br : ContDiffOn ℝ ∞ v_j (Metric.closedBall (0 : Euc 2) (32 * r j)) :=
      hv_j_c.mono (Metric.closedBall_subset_closedBall (by linarith [hrj.2.2.2.1]))
    have hpoinc_Br := h_poinc_ball (32 * r j) h32r_pos v_j hvj_c_Br hmean_zero
    have hr_ratio_ge : c₀ * (j : ℝ) ≤ (r j) ^ α_j / r j := by
      have hpow_exp : (r j) ^ α_j = Real.exp ((-(j : ℝ) * (2 : ℝ) ^ (k₀ + j)) * α_j) := by
        dsimp [r]
        rw [Real.rpow_def_of_pos (Real.exp_pos _) α_j, Real.log_exp]
      have hdiv_exp : (r j) ^ α_j / r j =
          Real.exp ((j : ℝ) * (2 : ℝ) ^ (k₀ + j) * (1 - α_j)) := by
        rw [hpow_exp]
        dsimp [r]
        rw [← Real.exp_sub]
        congr 1
        ring
      have hexp_arg_ge : c₀ * (j : ℝ) ≤ (j : ℝ) * (2 : ℝ) ^ (k₀ + j) * (1 - α_j) := by
        have h1 : (j : ℝ) * (2 : ℝ) ^ (k₀ + j) * ((1 / 2 : ℝ) * η j) = c₀ * (j : ℝ) := by
          dsimp [η]
          have hidx : k₀ + j = (k₀ + (j - 1)) + 1 := by omega
          rw [hidx, pow_succ]
          have hcancel : (2 : ℝ) ^ (k₀ + (j - 1)) * (1 / 2 : ℝ) ^ (k₀ + (j - 1)) = 1 := by
            rw [← mul_pow]
            norm_num
          calc (j : ℝ) * ((2 : ℝ) ^ (k₀ + (j - 1)) * 2) *
                ((1 / 2 : ℝ) * (c₀ * (1 / 2 : ℝ) ^ (k₀ + (j - 1))))
              = c₀ * (j : ℝ) * ((2 : ℝ) ^ (k₀ + (j - 1)) * (1 / 2 : ℝ) ^ (k₀ + (j - 1))) := by ring
            _ = c₀ * (j : ℝ) := by rw [hcancel, mul_one]
        have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) * (2 : ℝ) ^ (k₀ + j) := by positivity
        calc c₀ * (j : ℝ)
            = (j : ℝ) * (2 : ℝ) ^ (k₀ + j) * ((1 / 2 : ℝ) * η j) := h1.symm
          _ ≤ (j : ℝ) * (2 : ℝ) ^ (k₀ + j) * (1 - α_j) :=
              mul_le_mul_of_nonneg_left hα_lo hj_nonneg
      rw [hdiv_exp]
      calc c₀ * (j : ℝ)
          ≤ c₀ * (j : ℝ) + 1 := by linarith
        _ ≤ (j : ℝ) * (2 : ℝ) ^ (k₀ + j) * (1 - α_j) + 1 := by linarith
        _ ≤ Real.exp ((j : ℝ) * (2 : ℝ) ^ (k₀ + j) * (1 - α_j)) := Real.add_one_le_exp _
    have hgrad_avg_lo : ((2 : ℝ) ^ (-(16 : ℤ)) / C_P) * c₀ * (j : ℝ) ≤
        ballL2GradAvg (32 * r j) v_j := by
      have hcomb : (2 : ℝ) ^ (-(11 : ℤ)) * (r j) ^ α_j ≤
          ballL2GradAvg (32 * r j) v_j * ((32 * C_P) * r j) := by
        calc (2 : ℝ) ^ (-(11 : ℤ)) * (r j) ^ α_j
            ≤ Real.sqrt ((volume (Metric.ball (0 : Euc 2) (32 * r j))).toReal⁻¹ *
                (∫ x in Metric.ball (0 : Euc 2) (32 * r j), (v_j x) ^ 2)) := hvj_avg_lo
          _ ≤ C_P * (32 * r j) * ballL2GradAvg (32 * r j) v_j := hpoinc_Br
          _ = ballL2GradAvg (32 * r j) v_j * ((32 * C_P) * r j) := by ring
      have hdiv1 : ((2 : ℝ) ^ (-(16 : ℤ)) / C_P) * ((r j) ^ α_j / r j) ≤
          ballL2GradAvg (32 * r j) v_j := by
        have hden_pos : 0 < (32 * C_P) * r j := by positivity
        have h1 := (div_le_iff₀ hden_pos).mpr hcomb
        have hrew : ((2 : ℝ) ^ (-(11 : ℤ)) * (r j) ^ α_j) / ((32 * C_P) * r j) =
            ((2 : ℝ) ^ (-(16 : ℤ)) / C_P) * ((r j) ^ α_j / r j) := by
          have h2 : (2 : ℝ) ^ (-(11 : ℤ)) = 32 * (2 : ℝ) ^ (-(16 : ℤ)) := by norm_num
          rw [h2]
          field_simp [hC_P_pos.ne', hrj.1.ne']
        rwa [hrew] at h1
      calc ((2 : ℝ) ^ (-(16 : ℤ)) / C_P) * c₀ * (j : ℝ)
          = ((2 : ℝ) ^ (-(16 : ℤ)) / C_P) * (c₀ * (j : ℝ)) := by ring
        _ ≤ ((2 : ℝ) ^ (-(16 : ℤ)) / C_P) * ((r j) ^ α_j / r j) :=
            mul_le_mul_of_nonneg_left hr_ratio_ge (by positivity)
        _ ≤ ballL2GradAvg (32 * r j) v_j := hdiv1

    have hmax_weak := dirichlet_ball1_max_and_weak hA_sc_s hA_sc_ell12 hv_j_c hv_j_sol hv_j_bdry
    have henergy_j := dirichlet_ball1_gradNorm_le hA_sc_s hA_sc_ell12 hv_j_c hv_j_sol hv_j_bdry
    have hlinf := ballL2GradAvg_le_ballLinfGrad h32r_pos hrj.2.2.2.1 hv_j_c
    exact ⟨v_j, hv_j_c, hv_j_sol, hmax_weak.2, hv_j_bdry, hmax_weak.1,
      henergy_j, hlinf.1, hgrad_avg_lo, hlinf.2⟩

  let v_seq : ℕ → Euc 2 → ℝ := fun n => Classical.choose (hv_exists n)
  have hv_spec := fun n => Classical.choose_spec (hv_exists n)

  -- Rescale to B_{R_scale n}(0) and lift via directSum_blowup_lift
  let R_scale : ℕ → ℝ := fun n => R_j (n + 2)
  let r_scale : ℕ → ℝ := fun n => 32 * r (n + 2) * R_scale n
  let u₂ : ℕ → Euc 2 → ℝ := fun n y => R_scale n * v_seq n ((R_scale n)⁻¹ • y)

  have hr_scale_ge : ∀ n : ℕ, 12 * ((n + 2 : ℕ) : ℝ) ≤ r_scale n := by
    intro n
    let j : ℕ := n + 2
    have hj1 : 1 ≤ j := by omega
    have hLb := (hL_tilde_bounds j hj1).1
    have h64 := (hq_step j hj1).2.2.1
    have hrj_pos : 0 < r j := (hr_bounds j hj1).1
    have hqj_pos : (0 : ℝ) < (q j : ℝ) := hq_pos_real j hj1
    have hqj1_pos : (0 : ℝ) < (q (j + 1) : ℝ) := hq_pos_real (j + 1) (by omega)
    have hqj_ge1 : (1 : ℝ) ≤ (q j : ℝ) := by exact_mod_cast hq_ge_one j hj1
    have hr_rat : (2 : ℝ) ^ j * (q j : ℝ) ≤ r j * ((q (j + 1) : ℝ) / (q j : ℝ)) := by
      have h1 : (q j : ℝ) ^ 2 ≤ ((1 / 2 : ℝ) ^ j * r j) * (q (j + 1) : ℝ) :=
        (div_le_iff₀ hqj1_pos).mp h64
      have h2 : (2 : ℝ) ^ j * (q j : ℝ) ^ 2 ≤ r j * (q (j + 1) : ℝ) := by
        have hcancel : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by
          rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ j * (q j : ℝ) ^ 2
            ≤ (2 : ℝ) ^ j * (((1 / 2 : ℝ) ^ j * r j) * (q (j + 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j) * (r j * (q (j + 1) : ℝ)) := by ring
          _ = r j * (q (j + 1) : ℝ) := by rw [hcancel, one_mul]
      rw [mul_div_assoc', le_div_iff₀ hqj_pos]
      linarith
    have hrL_gt : (3 / 4 : ℝ) * (2 : ℝ) ^ j ≤ r j * L_tilde j := by
      calc (3 / 4 : ℝ) * (2 : ℝ) ^ j
          ≤ (3 / 4 : ℝ) * ((2 : ℝ) ^ j * (q j : ℝ)) := by
            have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
            nlinarith
        _ ≤ (3 / 4 : ℝ) * (r j * ((q (j + 1) : ℝ) / (q j : ℝ))) :=
            mul_le_mul_of_nonneg_left hr_rat (by norm_num)
        _ = r j * ((3 / 4 : ℝ) * ((q (j + 1) : ℝ) / (q j : ℝ))) := by ring
        _ ≤ r j * L_tilde j := mul_le_mul_of_nonneg_left hLb.le hrj_pos.le
    have h16 : r_scale n = 16 * (r j * L_tilde j) := by
      dsimp [r_scale, R_scale, R_j, j]; ring
    have hj_le_pow : ((j : ℕ) : ℝ) ≤ (2 : ℝ) ^ j := nat_le_two_pow j
    rw [h16]
    dsimp [j] at hj_le_pow hrL_gt ⊢
    linarith

  have hrR : ∀ n : ℕ, 1 ≤ r_scale n ∧ r_scale n < R_scale n := by
    intro n
    have hge := hr_scale_ge n
    have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
    have h1 : 1 ≤ r_scale n := by linarith
    have hr32 : 32 * r (n + 2) ≤ 1 / 2 := (hr_bounds (n + 2) (by omega)).2.2.2.1
    have hR_pos : 0 < R_scale n := hR_j_pos (n + 2) (by omega)
    have hlt : r_scale n < R_scale n := by
      dsimp [r_scale]
      nlinarith
    exact ⟨h1, hlt⟩

  have hR_top : Tendsto R_scale atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => 12 * ((n + 2 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono
        (fun n : ℕ => show (12 : ℝ) * (n : ℝ) ≤ 12 * ((n + 2 : ℕ) : ℝ) by push_cast; linarith)
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 12) tendsto_natCast_atTop_atTop)
    exact tendsto_atTop_mono (fun n => le_trans (hr_scale_ge n) (hrR n).2.le) h1

  have hrR_zero : Tendsto (fun n => r_scale n / R_scale n) atTop (𝓝 0) := by
    have hratio : ∀ n : ℕ, r_scale n / R_scale n = 32 * r (n + 2) := by
      intro n
      have hR_ne : R_scale n ≠ 0 := (hR_j_pos (n + 2) (by omega)).ne'
      dsimp [r_scale]
      exact mul_div_cancel_right₀ _ hR_ne
    simp_rw [hratio]
    have h1 : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) by push_cast; linarith)
        tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (32 : ℝ) * (((n + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (32 : ℝ))).mul (tendsto_inv_atTop_zero.comp h1)
    refine squeeze_zero (fun n => by linarith [(hr_bounds (n + 2) (by omega)).1])
      (fun n => mul_le_mul_of_nonneg_left (hr_bounds (n + 2) (by omega)).2.2.2.2 (by norm_num)) h2

  have hu₂_rescaled := fun n =>
    rescaled_sol_and_gradAvg (hR_j_pos (n + 2) (by omega)) hA₂_smooth (hv_spec n).2.1

  have hu₂_sol : ∀ n : ℕ, IsClassicalEllipticSol A₂ (Metric.ball (0 : Euc 2) (R_scale n)) (u₂ n) :=
    fun n => (hu₂_rescaled n).1

  have hv_avg1_bounds : ∀ n : ℕ,
      0 < ballL2GradAvg 1 (v_seq n) ∧ ballL2GradAvg 1 (v_seq n) ≤ 2 := by
    intro n
    have hsp := hv_spec n
    have hrn := hr_bounds (n + 2) (by omega)
    let Br := Metric.ball (0 : Euc 2) (32 * r (n + 2))
    let B₁ := Metric.ball (0 : Euc 2) 1
    have hlo : ((2 : ℝ) ^ (-(16 : ℤ)) / C_P) * c₀ * ((n + 2 : ℕ) : ℝ) ≤
        ballL2GradAvg (32 * r (n + 2)) (v_seq n) := hsp.2.2.2.2.2.2.2.1
    have havg_r_pos : 0 < ballL2GradAvg (32 * r (n + 2)) (v_seq n) := by
      have hn_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      exact lt_of_lt_of_le (by positivity) hlo
    have hint_Br_pos : 0 < ∫ y in Br, ‖gradVec (v_seq n) y‖ ^ 2 := by
      by_contra hnot
      have hnonneg : 0 ≤ ∫ y in Br, ‖gradVec (v_seq n) y‖ ^ 2 :=
        setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
      have heq0 : (∫ y in Br, ‖gradVec (v_seq n) y‖ ^ 2) = 0 :=
        le_antisymm (not_lt.mp hnot) hnonneg
      unfold ballL2GradAvg at havg_r_pos
      rw [heq0, mul_zero, Real.sqrt_zero] at havg_r_pos
      exact lt_irrefl 0 havg_r_pos
    obtain ⟨hg_cont, M, _, hg_bdd⟩ := gradVec_cont_and_bdd_ball1 hsp.1
    have hint_B1 : IntegrableOn (fun y => ‖gradVec (v_seq n) y‖ ^ 2) B₁ volume := by
      refine IntegrableOn.of_bound measure_ball_lt_top
        ((hg_cont.norm.pow 2).aestronglyMeasurable measurableSet_ball)
        (M ^ 2)
        (ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [v_seq]
      nlinarith [hg_bdd y hy, norm_nonneg (gradVec (Classical.choose (hv_exists n)) y)]
    have hBr_sub : Br ⊆ B₁ := Metric.ball_subset_ball (by linarith [hrn.2.2.2.1])
    have hint_B1_pos : 0 < ∫ y in B₁, ‖gradVec (v_seq n) y‖ ^ 2 :=
      lt_of_lt_of_le hint_Br_pos
        (setIntegral_mono_set hint_B1 (ae_of_all _ fun _ => sq_nonneg _)
          (Eventually.of_forall hBr_sub))
    have hvol1 := volume_ball_two_toReal zero_lt_one
    have hpos1 : 0 < ballL2GradAvg 1 (v_seq n) := by
      unfold ballL2GradAvg
      exact Real.sqrt_pos.mpr (mul_pos (inv_pos.mpr hvol1.2) hint_B1_pos)
    have henergy := hsp.2.2.2.2.2.1
    have hint_B1_le : (∫ y in B₁, ‖gradVec (v_seq n) y‖ ^ 2) ≤ 4 * Real.pi := by
      have hsq : (ballL2GradAvg 1 (v_seq n)) ≥ 0 := Real.sqrt_nonneg _
      have h1 : (ballL2GradNorm 1 (v_seq n)) ^ 2 ≤ (2 * Real.sqrt Real.pi) ^ 2 := by
        dsimp only [v_seq]
        nlinarith [henergy, show 0 ≤ ballL2GradNorm 1 (Classical.choose (hv_exists n)) from Real.sqrt_nonneg _]
      unfold ballL2GradNorm at h1
      rw [Real.sq_sqrt hint_B1_pos.le, mul_pow, Real.sq_sqrt Real.pi_pos.le] at h1
      linarith
    have hle2 : ballL2GradAvg 1 (v_seq n) ≤ 2 := by
      unfold ballL2GradAvg
      rw [hvol1.1, one_pow, one_mul]
      have hdiv4 : Real.pi⁻¹ * (∫ y in B₁, ‖gradVec (v_seq n) y‖ ^ 2) ≤ (2 : ℝ) ^ 2 := by
        calc Real.pi⁻¹ * (∫ y in B₁, ‖gradVec (v_seq n) y‖ ^ 2)
            ≤ Real.pi⁻¹ * (4 * Real.pi) :=
              mul_le_mul_of_nonneg_left hint_B1_le (inv_nonneg.mpr Real.pi_pos.le)
          _ = (2 : ℝ) ^ 2 := by field_simp [Real.pi_pos.ne']; ring
      calc Real.sqrt (Real.pi⁻¹ * (∫ y in B₁, ‖gradVec (v_seq n) y‖ ^ 2))
          ≤ Real.sqrt ((2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hdiv4
        _ = 2 := Real.sqrt_sq (by norm_num)
    exact ⟨hpos1, hle2⟩

  have hu₂_pos : ∀ n : ℕ, 0 < ballL2GradAvg (R_scale n) (u₂ n) := by
    intro n
    have heq := (hu₂_rescaled n).2 zero_lt_one le_rfl
    rw [one_mul] at heq
    rw [heq]
    exact (hv_avg1_bounds n).1

  have hv_grad_blowup :
      Tendsto (fun n : ℕ => ballL2GradAvg (32 * r (n + 2)) (v_seq n)) atTop atTop := by
    let c_rate : ℝ := ((2 : ℝ) ^ (-(16 : ℤ)) / C_P) * c₀
    have hc_pos : 0 < c_rate := by dsimp [c_rate]; positivity
    have hlin : Tendsto (fun n : ℕ => c_rate * ((n + 2 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono
        (fun n : ℕ => show c_rate * (n : ℝ) ≤ c_rate * ((n + 2 : ℕ) : ℝ) by
          exact mul_le_mul_of_nonneg_left (by push_cast; linarith) hc_pos.le)
        (Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop)
    exact tendsto_atTop_mono (fun n => (hv_spec n).2.2.2.2.2.2.2.1) hlin

  have hu₂_blowup :
      Tendsto (fun n : ℕ => ballL2GradAvg (r_scale n) (u₂ n) / ballL2GradAvg (R_scale n) (u₂ n))
        atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hv_grad_blowup)
    have hrn := hr_bounds (n + 2) (by omega)
    have heq_r := (hu₂_rescaled n).2 (by linarith [hrn.1] : 0 < 32 * r (n + 2))
      (by linarith [hrn.2.2.2.1])
    have heq_R := (hu₂_rescaled n).2 zero_lt_one le_rfl
    rw [one_mul] at heq_R
    dsimp [r_scale]
    rw [heq_r, heq_R]
    have hb1 := hv_avg1_bounds n
    have hnn : 0 ≤ ballL2GradAvg (32 * r (n + 2)) (v_seq n) := Real.sqrt_nonneg _
    have hdiv := div_le_div_of_nonneg_left hnn hb1.1 hb1.2
    dsimp only [v_seq] at hdiv ⊢
    linarith

  have hlift := directSum_blowup_lift hd hδ0 hδ1 hA₂_smooth hA₂_ell
    hrR hR_top hrR_zero hu₂_sol hu₂_pos hu₂_blowup

  refine ⟨α, A_tilde, hα_pos, hα_lt_one, hα_irrational, hα_liouville,
    hAt_cont, hAt_per, hAt_symm, hAt_ell, ?_⟩
  dsimp only
  refine ⟨hlift.1, hlift.2.2.2.2, ?_⟩
  intro hd2
  subst hd2
  have hA_eq : directSumId hd (fun y => A_tilde (y, α • y)) = A₂ := by
    funext y
    exact directSumId_two hd A₂ y
  rw [hA_eq]
  let ε_seq : ℕ → ℝ := fun n => (R_scale n)⁻¹
  refine ⟨ε_seq, v_seq,
    fun n => inv_pos.mpr (hR_j_pos (n + 2) (by omega)),
    tendsto_inv_atTop_zero.comp hR_top,
    fun n => (hv_spec n).1,
    fun n => ?_,
    fun n => ?_,
    fun n x hx => (hv_spec n).2.2.2.1 x hx,
    fun n x hx => (hv_spec n).2.2.2.2.1 x hx,
    fun n => (hv_spec n).2.2.2.2.2.1,
    fun n => (hv_spec n).2.2.2.2.2.2.1,
    tendsto_atTop_mono (fun n => (hv_spec n).2.2.2.2.2.2.2.2) hv_grad_blowup⟩
  · dsimp only [ε_seq, R_scale, v_seq]
    simp only [inv_inv]
    exact (hv_spec n).2.1
  · dsimp only [ε_seq, R_scale, v_seq]
    simp only [inv_inv]
    exact (hv_spec n).2.2.1

end AlmostPeriodicLipschitzFailure
