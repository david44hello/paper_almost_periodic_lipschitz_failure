module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import AlmostPeriodicLipschitzFailure.Defs.Basic
public import AlmostPeriodicLipschitzFailure.Proofs.IBPAndPoincare
public import AlmostPeriodicLipschitzFailure.Proofs.MaxPrinciple
public import AlmostPeriodicLipschitzFailure.Proofs.HexMedia
import Mathlib

@[expose] public section

open scoped ContDiff RealInnerProductSpace
open Filter MeasureTheory Set Topology

namespace AlmostPeriodicLipschitzFailure

noncomputable def homMatrix (hPDE : ClassicalEllipticPDE) (L : ℝ) (B : Euc 2 → Mat 2) : Mat 2 :=
  open Classical in
  if h : 0 < L ∧ IsSmoothMat B ∧ IsHexPeriodic L B ∧ IsSymmElliptic B (1 / 2) 2 then
    Matrix.of fun i j =>
      let φj := Classical.choose (hPDE.periodic_cell_exists L h.1 B h.2.1 h.2.2.1 h.2.2.2
        (EuclideanSpace.single j (1 : ℝ)))
      (volume (hexCell L)).toReal⁻¹ *
        (∫ z in hexCell L,
          inner ℝ (EuclideanSpace.single i (1 : ℝ))
            ((Matrix.toEuclideanLin (B z)) (EuclideanSpace.single j (1 : ℝ) + gradVec φj z)))
  else 0

private noncomputable def hpAct (M : Mat 2) (x : Euc 2) : Euc 2 :=
  Matrix.toEuclideanLin M x

private noncomputable def hpE (i : Fin 2) : Euc 2 :=
  EuclideanSpace.single i (1 : ℝ)

private lemma hpAct_apply (M : Mat 2) (x : Euc 2) (i : Fin 2) :
    hpAct M x i = M i 0 * x 0 + M i 1 * x 1 := by
  change (∑ j : Fin 2, M i j * x j) = _
  rw [Fin.sum_univ_two]

private lemma hpInner (x y : Euc 2) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  <;> ring

private lemma hpCoord (x : Euc 2) (i : Fin 2) :
    inner ℝ x (hpE i) = x i := by
  fin_cases i <;> simp [hpInner, hpE]

private lemma hpEnorm (i : Fin 2) : ‖hpE i‖ = 1 := by
  simp [hpE]

private lemma hpNorm (x : Euc 2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hpInner]
  ring

private lemma hpQuad (M : Mat 2) (x : Euc 2) :
    quadForm M x = inner ℝ (hpAct M x) x := by
  simp only [quadForm, Fin.sum_univ_two, hpInner, hpAct_apply]
  ring

private lemma hpQuad_one (x : Euc 2) :
    quadForm (1 : Mat 2) x = ‖x‖ ^ 2 := by
  simp [quadForm, Fin.sum_univ_two, hpNorm, Matrix.one_apply]
  <;> ring

private lemma hpQuad_add (M N : Mat 2) (x : Euc 2) :
    quadForm (M + N) x = quadForm M x + quadForm N x := by
  simp only [quadForm, Fin.sum_univ_two, Matrix.add_apply]
  ring

private lemma hpQuad_sub (M N : Mat 2) (x : Euc 2) :
    quadForm (M - N) x = quadForm M x - quadForm N x := by
  simp only [quadForm, Fin.sum_univ_two, Matrix.sub_apply]
  ring

private lemma hpQuad_smul (t : ℝ) (M : Mat 2) (x : Euc 2) :
    quadForm (t • M) x = t * quadForm M x := by
  simp only [quadForm, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma hpQuad_scalar (t : ℝ) (x : Euc 2) :
    quadForm (t • (1 : Mat 2)) x = t * ‖x‖ ^ 2 := by
  rw [hpQuad_smul, hpQuad_one]

private lemma hpSymm_entry {M : Mat 2} (hM : M.IsSymm) (i j : Fin 2) :
    M j i = M i j := by
  change M.transpose = M at hM
  exact congrFun (congrFun hM i) j

private lemma hpSelfAdj {M : Mat 2} (hM : M.IsSymm) (x y : Euc 2) :
    inner ℝ (hpAct M x) y = inner ℝ (hpAct M y) x := by
  simp only [hpInner, hpAct_apply, hpSymm_entry hM 0 1]
  ring

private lemma hpAct_add (M : Mat 2) (x y : Euc 2) :
    hpAct M (x + y) = hpAct M x + hpAct M y := by
  exact map_add (Matrix.toEuclideanLin M) x y

private lemma hpAct_sub (M : Mat 2) (x y : Euc 2) :
    hpAct M (x - y) = hpAct M x - hpAct M y := by
  exact map_sub (Matrix.toEuclideanLin M) x y

private lemma hpAct_smul (M : Mat 2) (a : ℝ) (x : Euc 2) :
    hpAct M (a • x) = a • hpAct M x := by
  exact map_smul (Matrix.toEuclideanLin M) a x

private lemma hpAct_mul (M N : Mat 2) (x : Euc 2) :
    hpAct (M * N) x = hpAct M (hpAct N x) := by
  ext i
  simp only [hpAct_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma hpAct_one (x : Euc 2) : hpAct 1 x = x := by
  ext i
  fin_cases i <;> simp [hpAct_apply, Matrix.one_apply]

private lemma hpAct_transpose (M : Mat 2) (x y : Euc 2) :
    inner ℝ (hpAct M x) y = inner ℝ x (hpAct M.transpose y) := by
  simp only [hpInner, hpAct_apply, Matrix.transpose_apply]
  ring

private lemma hpAct_conj (Q M : Mat 2) (x : Euc 2) :
    quadForm (Q * M * Q.transpose) x = quadForm M (hpAct Q.transpose x) := by
  rw [hpQuad, hpAct_mul, hpAct_mul, hpAct_transpose, hpQuad]

private lemma hpAct_norm (M : Mat 2) (x : Euc 2) :
    ‖hpAct M x‖ ≤ matOpNorm M * ‖x‖ := by
  exact (Matrix.toEuclideanLin M).toContinuousLinearMap.le_opNorm x

private lemma hpQuad_bound (M : Mat 2) (x : Euc 2) :
    |quadForm M x| ≤ matOpNorm M * ‖x‖ ^ 2 := by
  rw [hpQuad]
  calc
    _ ≤ ‖hpAct M x‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ matOpNorm M * ‖x‖ * ‖x‖ :=
      mul_le_mul_of_nonneg_right (hpAct_norm M x) (norm_nonneg _)
    _ = _ := by ring

private lemma hpOp_of_quad {M : Mat 2} (hM : M.IsSymm)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : Euc 2, |quadForm M x| ≤ c * ‖x‖ ^ 2) :
    matOpNorm M ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  change ‖hpAct M x‖ ≤ c * ‖x‖
  by_cases hx : x = 0
  · subst x
    simp [hpAct]
  by_cases hy : hpAct M x = 0
  · rw [hy, norm_zero]
    exact mul_nonneg hc (norm_nonneg _)
  let y := (‖x‖ / ‖hpAct M x‖) • hpAct M x
  have hx' := norm_pos_iff.mpr hx
  have hy' := norm_pos_iff.mpr hy
  have hyn : ‖y‖ = ‖x‖ := by
    rw [show y = _ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hx' hy')]
    exact div_mul_cancel₀ _ (ne_of_gt hy')
  have hi : inner ℝ (hpAct M x) y = ‖x‖ * ‖hpAct M x‖ := by
    dsimp [y]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hp := (abs_le.mp (h (x + y))).2
  have hm := (abs_le.mp (h (x - y))).1
  have he : quadForm M (x + y) - quadForm M (x - y) =
      4 * inner ℝ (hpAct M x) y := by
    rw [hpQuad, hpQuad, hpAct_add, hpAct_sub]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      hpSelfAdj hM y x]
    ring
  have hn : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_self_eq_norm_sq, hyn]
    ring
  rw [hi] at he
  apply le_of_mul_le_mul_left _ hx'
  nlinarith [congrArg (fun t : ℝ => c * t) hn]

private lemma hpEll {A : Euc 2 → Mat 2} {δ : ℝ}
    (hs : ∀ z, (A z).IsSymm) (hd : ∀ z, matOpNorm (A z - 1) ≤ δ) :
    IsSymmElliptic A (1 - δ) (1 + δ) := by
  refine ⟨hs, fun z x => ?_⟩
  have h := (hpQuad_bound (A z - 1) x).trans
    (mul_le_mul_of_nonneg_right (hd z) (sq_nonneg ‖x‖))
  rw [hpQuad_sub, hpQuad_one] at h
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  constructor <;> linarith

private lemma hpEll_weak {A : Euc 2 → Mat 2} {δ : ℝ}
    (hs : ∀ z, (A z).IsSymm) (hd : ∀ z, matOpNorm (A z - 1) ≤ δ)
    (hδ : δ ≤ 1 / 2) :
    IsSymmElliptic A (1 / 2) 2 := by
  refine ⟨hs, fun z x => ?_⟩
  obtain ⟨hl, hu⟩ := (hpEll hs hd).2 z x
  constructor <;> nlinarith [sq_nonneg ‖x‖]

private noncomputable def hpAv (L : ℝ) (f : Euc 2 → ℝ) : ℝ :=
  (volume (hexCell L)).toReal⁻¹ * ∫ z in hexCell L, f z

private lemma hpVolume {L : ℝ} (hL : 0 < L) :
    0 < (volume (hexCell L)).toReal := by
  rw [volume_hexCell hL]
  positivity

private lemma hpCell_bounded (L : ℝ) :
    hexCell L ⊆ Metric.closedBall (0 : Euc 2)
      (|L| * ‖vHex1‖ + |L| * ‖vHex2‖) := by
  rintro z ⟨s, hs, t, ht, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg ht.1]
  exact add_le_add
    (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) hs.2.le) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) ht.2.le) (norm_nonneg _))

private lemma hpInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Euc 2 → E} (L : ℝ) (hf : Continuous f) :
    IntegrableOn f (hexCell L) volume := by
  exact (hf.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Euc 2) (|L| * ‖vHex1‖ + |L| * ‖vHex2‖))).mono_set
      (hpCell_bounded L)

private lemma hpAv_const {L : ℝ} (hL : 0 < L) (a : ℝ) :
    hpAv L (fun _ => a) = a := by
  unfold hpAv
  rw [setIntegral_const, smul_eq_mul]
  change (volume (hexCell L)).toReal⁻¹ * ((volume (hexCell L)).toReal * a) = a
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (hpVolume hL)), one_mul]

private lemma hpAv_add {L : ℝ} {f g : Euc 2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    hpAv L (fun z => f z + g z) = hpAv L f + hpAv L g := by
  unfold hpAv
  rw [integral_add (hpInt L hf) (hpInt L hg), mul_add]

private lemma hpAv_sub {L : ℝ} {f g : Euc 2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    hpAv L (fun z => f z - g z) = hpAv L f - hpAv L g := by
  unfold hpAv
  rw [integral_sub (hpInt L hf) (hpInt L hg), mul_sub]

private lemma hpAv_mul (L a : ℝ) (f : Euc 2 → ℝ) :
    hpAv L (fun z => a * f z) = a * hpAv L f := by
  unfold hpAv
  rw [integral_const_mul]
  ring

private lemma hpAv_mono {L : ℝ} {f g : Euc 2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ z, f z ≤ g z) :
    hpAv L f ≤ hpAv L g := by
  unfold hpAv
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact integral_mono (hpInt L hf) (hpInt L hg) h

private lemma hpAv_congr {L : ℝ} {f g : Euc 2 → ℝ}
    (h : ∀ z, f z = g z) : hpAv L f = hpAv L g := by
  rw [funext h]

private lemma hpCont_mul {f g : Euc 2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => f z * g z) :=
  hf.mul hg

private lemma hpCont_add {f g : Euc 2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => f z + g z) :=
  hf.add hg

private lemma hpCont_sub {f g : Euc 2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => f z - g z) :=
  hf.sub hg

private lemma hpCont_inner {f g : Euc 2 → Euc 2}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => inner ℝ (f z) (g z)) :=
  hf.inner hg

private lemma hpCont_sq {f : Euc 2 → Euc 2} (hf : Continuous f) :
    Continuous (fun z => ‖f z‖ ^ 2) :=
  hf.norm.pow 2

private lemma hpAv_abs {L : ℝ} {f g : Euc 2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ z, |f z| ≤ g z) :
    |hpAv L f| ≤ hpAv L g := by
  refine abs_le.mpr ⟨?_, hpAv_mono hf hg (fun z => (abs_le.mp (h z)).2)⟩
  have hh := hpAv_mono (L := L) (hpCont_mul continuous_const hg) hf
    (fun z => show (-1 : ℝ) * g z ≤ f z by
      simpa using (abs_le.mp (h z)).1)
  rw [hpAv_mul] at hh
  simpa using hh

private lemma hpCD_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Euc 2} (h : ∀ i : Fin 2, ContDiff ℝ ∞ (fun z => f z i)) :
    ContDiff ℝ ∞ f := by
  have hh : ContDiff ℝ ∞ (fun z i => f z i) := contDiff_pi.mpr h
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hh

private lemma hpCD_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Euc 2} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (fun z => f z i) := by
  exact (contDiff_pi.mp ((EuclideanSpace.equiv (Fin 2) ℝ).contDiff.comp hf)) i

private lemma hpGrad_smooth {u : Euc 2 → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (gradVec u) := by
  apply hpCD_vec
  intro i
  change ContDiff ℝ ∞ (fun z => fderiv ℝ u z (hpE i))
  exact (hu.fderiv_right (by simp)).clm_apply contDiff_const

private lemma hpGrad_per {L : ℝ} {u : Euc 2 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hp : IsHexPeriodic L u) :
    IsHexPeriodic L (gradVec u) := by
  intro z n m
  let a := L • hexLatticeVec n m
  have he : (fun w => u (w + a)) = u := funext (fun w => hp w n m)
  have hd : HasFDerivAt (fun w => u (w + a)) (fderiv ℝ u (z + a)) z := by
    have hu' := (hu.differentiable (by simp) (z + a)).hasFDerivAt
    exact hu'.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const a)
  rw [he] at hd
  ext i
  change fderiv ℝ u (z + a) (hpE i) = fderiv ℝ u z (hpE i)
  rw [hd.fderiv]

private lemma hpGrad_zero (z : Euc 2) :
    gradVec (fun _ : Euc 2 => (0 : ℝ)) z = 0 := by
  ext i
  change fderiv ℝ (fun _ : Euc 2 => (0 : ℝ)) z (hpE i) = 0
  simp

private lemma hpAct_smooth {A : Euc 2 → Mat 2} (hA : IsSmoothMat A)
    {X : Euc 2 → Euc 2} (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (fun z => hpAct (A z) (X z)) := by
  apply hpCD_vec
  intro i
  simp only [hpAct_apply]
  exact ((hA i 0).mul (hpCD_coord hX 0)).add ((hA i 1).mul (hpCD_coord hX 1))

private lemma hpQuad_cont {A : Euc 2 → Mat 2} (hA : IsSmoothMat A)
    {X : Euc 2 → Euc 2} (hX : ContDiff ℝ ∞ X) :
    Continuous (fun z => quadForm (A z) (X z)) := by
  simp only [hpQuad]
  exact (hpAct_smooth hA hX).continuous.inner hX.continuous

private lemma hpQuad_const_cont (M : Mat 2)
    {X : Euc 2 → Euc 2} (hX : ContDiff ℝ ∞ X) :
    Continuous (fun z => quadForm M (X z)) := by
  exact hpQuad_cont (A := fun _ => M) (fun _ _ => contDiff_const) hX

private def hpTest (L : ℝ) (u : Euc 2 → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ IsHexPeriodic L u

private noncomputable def hpX (x : Euc 2) (u : Euc 2 → ℝ) (z : Euc 2) : Euc 2 :=
  x + gradVec u z

private lemma hpX_smooth {L : ℝ} {u : Euc 2 → ℝ} (hu : hpTest L u) (x : Euc 2) :
    ContDiff ℝ ∞ (hpX x u) := by
  exact contDiff_const.add (hpGrad_smooth hu.1)

private lemma hpX_per {L : ℝ} {u : Euc 2 → ℝ} (hu : hpTest L u) (x : Euc 2) :
    IsHexPeriodic L (hpX x u) := by
  intro z n m
  unfold hpX
  rw [hpGrad_per hu.1 hu.2 z n m]

private lemma hpTest_zero (L : ℝ) :
    hpTest L (fun _ => 0) :=
  ⟨contDiff_const, fun _ _ _ => rfl⟩

private lemma hpIBP {L : ℝ} (hL : 0 < L)
    {F : Euc 2 → Euc 2} (hF : ContDiff ℝ ∞ F) (hp : IsHexPeriodic L F)
    (hd : ∀ z, divVec F z = 0)
    {u : Euc 2 → ℝ} (hu : hpTest L u) :
    hpAv L (fun z => inner ℝ (F z) (gradVec u z)) = 0 := by
  have h := ibp_hexCell hL hF hp hu.1 hu.2
  simp only [hd, zero_mul, integral_zero, eq_neg_iff_add_eq_zero, zero_add] at h
  unfold hpAv
  rw [h, mul_zero]

private lemma hpConst_grad {L : ℝ} (hL : 0 < L) (x : Euc 2)
    {u : Euc 2 → ℝ} (hu : hpTest L u) :
    hpAv L (fun z => inner ℝ x (gradVec u z)) = 0 := by
  apply hpIBP hL (F := fun _ => x) contDiff_const (fun _ _ _ => rfl) _ hu
  intro z
  simp [divVec]

private structure hpData (L : ℝ) (A : Euc 2 → Mat 2) : Prop where
  pos : 0 < L
  smooth : IsSmoothMat A
  per : IsHexPeriodic L A
  ell : IsSymmElliptic A (1 / 2) 2

private def hpSol (L : ℝ) (A : Euc 2 → Mat 2) (x : Euc 2)
    (u : Euc 2 → ℝ) : Prop :=
  hpTest L u ∧ ∀ z, divVec (fun w => hpAct (A w) (hpX x u w)) z = 0

private noncomputable def hpU (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A) (x : Euc 2) : Euc 2 → ℝ :=
  Classical.choose (hPDE.periodic_cell_exists L hA.pos A hA.smooth hA.per hA.ell x)

private lemma hpU_sol (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A) (x : Euc 2) :
    hpSol L A x (hpU hPDE hA x) := by
  have h := Classical.choose_spec
    (hPDE.periodic_cell_exists L hA.pos A hA.smooth hA.per hA.ell x)
  exact ⟨⟨h.1, h.2.1⟩, h.2.2.2⟩

private noncomputable def hpFlux (A : Euc 2 → Mat 2) (x : Euc 2)
    (u : Euc 2 → ℝ) (z : Euc 2) : Euc 2 :=
  hpAct (A z) (hpX x u z)

private lemma hpFlux_smooth {L : ℝ} {A : Euc 2 → Mat 2}
    (hA : hpData L A) (x : Euc 2) {u : Euc 2 → ℝ} (hu : hpTest L u) :
    ContDiff ℝ ∞ (hpFlux A x u) :=
  hpAct_smooth hA.smooth (hpX_smooth hu x)

private lemma hpFlux_per {L : ℝ} {A : Euc 2 → Mat 2}
    (hA : hpData L A) (x : Euc 2) {u : Euc 2 → ℝ} (hu : hpTest L u) :
    IsHexPeriodic L (hpFlux A x u) := by
  intro z n m
  unfold hpFlux
  rw [hA.per z n m, hpX_per hu x z n m]

private lemma hpOrth {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    {x : Euc 2} {u : Euc 2 → ℝ} (hu : hpSol L A x u)
    {v : Euc 2 → ℝ} (hv : hpTest L v) :
    hpAv L (fun z => inner ℝ (hpFlux A x u z) (gradVec v z)) = 0 :=
  hpIBP hA.pos (hpFlux_smooth hA x hu.1) (hpFlux_per hA x hu.1) hu.2 hv

private lemma hpPair {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    {x : Euc 2} {u : Euc 2 → ℝ} (hu : hpSol L A x u)
    (y : Euc 2) {v : Euc 2 → ℝ} (hv : hpTest L v) :
    hpAv L (fun z => inner ℝ (hpFlux A x u z) (hpX y v z)) =
      hpAv L (fun z => inner ℝ (hpFlux A x u z) y) := by
  have hc := (hpFlux_smooth hA x hu.1).continuous
  simp only [hpX, inner_add_right]
  rw [hpAv_add (hc.inner continuous_const) (hc.inner (hpGrad_smooth hv.1).continuous),
    hpOrth hA hu hv, add_zero]

private lemma hpRecip {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    {x y : Euc 2} {u v : Euc 2 → ℝ}
    (hu : hpSol L A x u) (hv : hpSol L A y v) :
    hpAv L (fun z => inner ℝ (hpFlux A x u z) y) =
      hpAv L (fun z => inner ℝ (hpFlux A y v z) x) := by
  rw [← hpPair hA hu y hv.1, ← hpPair hA hv x hu.1]
  apply hpAv_congr
  intro z
  exact hpSelfAdj (hA.ell.1 z) _ _

private lemma hpEntry (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A) (i j : Fin 2) :
    homMatrix hPDE L A i j =
      hpAv L (fun z => inner ℝ (hpFlux A (hpE j) (hpU hPDE hA (hpE j)) z) (hpE i)) := by
  classical
  have h : 0 < L ∧ IsSmoothMat A ∧ IsHexPeriodic L A ∧ IsSymmElliptic A (1 / 2) 2 :=
    ⟨hA.pos, hA.smooth, hA.per, hA.ell⟩
  unfold homMatrix
  rw [dif_pos h]
  change hpAv L (fun z =>
    inner ℝ (hpE i) (hpFlux A (hpE j) (hpU hPDE hA (hpE j)) z)) = _
  apply hpAv_congr
  intro z
  exact real_inner_comm _ _

private lemma hpHom_symm (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A) :
    (homMatrix hPDE L A).IsSymm := by
  change (homMatrix hPDE L A).transpose = _
  ext i j
  rw [Matrix.transpose_apply, hpEntry hPDE hA, hpEntry hPDE hA]
  exact hpRecip hA (hpU_sol hPDE hA _) (hpU_sol hPDE hA _)

private lemma hpMean_coord (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    {x : Euc 2} {u : Euc 2 → ℝ} (hu : hpSol L A x u) (i : Fin 2) :
    hpAv L (fun z => inner ℝ (hpFlux A x u z) (hpE i)) =
      hpAct (homMatrix hPDE L A) x i := by
  rw [hpRecip hA hu (hpU_sol hPDE hA (hpE i)), hpAct_apply,
    ← hpSymm_entry (hpHom_symm hPDE hA) i 0,
    ← hpSymm_entry (hpHom_symm hPDE hA) i 1,
    hpEntry hPDE hA 0 i, hpEntry hPDE hA 1 i]
  let F := hpFlux A (hpE i) (hpU hPDE hA (hpE i))
  have hF : Continuous F :=
    (hpFlux_smooth hA _ (hpU_sol hPDE hA _).1).continuous
  have hh : (fun z => inner ℝ (F z) x) =
      (fun z => x 0 * inner ℝ (F z) (hpE 0) + x 1 * inner ℝ (F z) (hpE 1)) := by
    funext z
    rw [hpCoord, hpCoord, hpInner]
    ring
  change hpAv L (fun z => inner ℝ (F z) x) = _
  rw [hh, hpAv_add (hpCont_mul continuous_const (hpCont_inner hF continuous_const))
    (hpCont_mul continuous_const (hpCont_inner hF continuous_const)), hpAv_mul, hpAv_mul]
  dsimp [F]
  ring

private lemma hpMean_pair (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    {x : Euc 2} {u : Euc 2 → ℝ} (hu : hpSol L A x u) (y : Euc 2) :
    hpAv L (fun z => inner ℝ (hpFlux A x u z) y) =
      inner ℝ (hpAct (homMatrix hPDE L A) x) y := by
  let F := hpFlux A x u
  have hF : Continuous F := (hpFlux_smooth hA x hu.1).continuous
  have hh : (fun z => inner ℝ (F z) y) =
      (fun z => y 0 * inner ℝ (F z) (hpE 0) + y 1 * inner ℝ (F z) (hpE 1)) := by
    funext z
    rw [hpCoord, hpCoord, hpInner]
    ring
  change hpAv L (fun z => inner ℝ (F z) y) = _
  rw [hh, hpAv_add (hpCont_mul continuous_const (hpCont_inner hF continuous_const))
    (hpCont_mul continuous_const (hpCont_inner hF continuous_const)), hpAv_mul, hpAv_mul]
  unfold F
  rw [hpMean_coord hPDE hA hu, hpMean_coord hPDE hA hu, hpInner]
  ring

private lemma hpEnergy_eq (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    {x : Euc 2} {u : Euc 2 → ℝ} (hu : hpSol L A x u) :
    quadForm (homMatrix hPDE L A) x =
      hpAv L (fun z => quadForm (A z) (hpX x u z)) := by
  rw [hpQuad, ← hpMean_pair hPDE hA hu x, ← hpPair hA hu x hu.1]
  exact hpAv_congr (fun z => (hpQuad (A z) (hpX x u z)).symm)

private lemma hpQuad_support {M : Mat 2} (hM : M.IsSymm)
    (hpos : ∀ w, 0 ≤ quadForm M w) (x y : Euc 2) :
    2 * inner ℝ (hpAct M x) y ≤ quadForm M x + quadForm M y := by
  have h := hpos (y - x)
  rw [hpQuad, hpAct_sub, inner_sub_left, inner_sub_right,
    inner_sub_right, hpSelfAdj hM y x] at h
  rw [hpQuad, hpQuad]
  linarith

private lemma hpEnergy_min (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    {x : Euc 2} {u : Euc 2 → ℝ} (hu : hpSol L A x u)
    {v : Euc 2 → ℝ} (hv : hpTest L v) :
    quadForm (homMatrix hPDE L A) x ≤
      hpAv L (fun z => quadForm (A z) (hpX x v z)) := by
  have hcu := hpQuad_cont hA.smooth (hpX_smooth hu.1 x)
  have hcv := hpQuad_cont hA.smooth (hpX_smooth hv x)
  have hcf := hpCont_inner (hpFlux_smooth hA x hu.1).continuous (hpX_smooth hv x).continuous
  have h := hpAv_mono (L := L) (hpCont_mul continuous_const hcf) (hpCont_add hcu hcv)
    (fun z => hpQuad_support (hA.ell.1 z)
      (fun w => le_trans (by positivity) (hA.ell.2 z w).1)
      (hpX x u z) (hpX x v z))
  rw [hpAv_mul, hpAv_add hcu hcv, hpPair hA hu x hv, hpMean_pair hPDE hA hu,
    ← hpQuad, ← hpEnergy_eq hPDE hA hu] at h
  linarith

theorem homMatrix_variational (hPDE : ClassicalEllipticPDE)
    {L : ℝ} (hL : 0 < L)
    {B : Euc 2 → Mat 2} (hB_smooth : IsSmoothMat B) (hB_per : IsHexPeriodic L B)
    (hB_ell : IsSymmElliptic B (1 / 2) 2) :
    (homMatrix hPDE L B).IsSymm ∧
    ∀ (ξ : Euc 2) (φ : Euc 2 → ℝ),
      ContDiff ℝ ∞ φ → IsHexPeriodic L φ →
      (∀ z, divVec (fun w => (Matrix.toEuclideanLin (B w)) (ξ + gradVec φ w)) z = 0) →
      quadForm (homMatrix hPDE L B) ξ =
        (volume (hexCell L)).toReal⁻¹ *
          (∫ z in hexCell L, quadForm (B z) (ξ + gradVec φ z)) ∧
      ∀ (ψ : Euc 2 → ℝ), ContDiff ℝ ∞ ψ → IsHexPeriodic L ψ →
        quadForm (homMatrix hPDE L B) ξ ≤
          (volume (hexCell L)).toReal⁻¹ *
            (∫ z in hexCell L, quadForm (B z) (ξ + gradVec ψ z)) := by
  let hB : hpData L B := ⟨hL, hB_smooth, hB_per, hB_ell⟩
  refine ⟨hpHom_symm hPDE hB, ?_⟩
  intro ξ φ hs hp hd
  have hφ : hpSol L B ξ φ := ⟨⟨hs, hp⟩, hd⟩
  exact ⟨hpEnergy_eq hPDE hB hφ, fun ψ hψ hψp =>
    hpEnergy_min hPDE hB hφ (v := ψ) ⟨hψ, hψp⟩⟩

private lemma hpHom_upper (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    {b : ℝ} (hb : ∀ z x, quadForm (A z) x ≤ b * ‖x‖ ^ 2) (x : Euc 2) :
    quadForm (homMatrix hPDE L A) x ≤ b * ‖x‖ ^ 2 := by
  have h := hpEnergy_min hPDE hA (hpU_sol hPDE hA x) (hpTest_zero L)
  simp only [hpX, hpGrad_zero, add_zero] at h
  apply h.trans
  rw [← hpAv_const hA.pos (b * ‖x‖ ^ 2)]
  exact hpAv_mono (hpQuad_cont hA.smooth contDiff_const) continuous_const
    (fun z => hb z x)

private lemma hpX_lower {L : ℝ} (hL : 0 < L) (x : Euc 2)
    {u : Euc 2 → ℝ} (hu : hpTest L u) :
    ‖x‖ ^ 2 ≤ hpAv L (fun z => ‖hpX x u z‖ ^ 2) := by
  have hc := (hpGrad_smooth hu.1).continuous
  have h := hpAv_mono (L := L)
    (hpCont_add continuous_const (hpCont_mul continuous_const
      (hpCont_inner continuous_const hc)))
    (hpCont_sq (hpX_smooth hu x).continuous)
    (fun z => show ‖x‖ ^ 2 + 2 * inner ℝ x (gradVec u z) ≤ ‖hpX x u z‖ ^ 2 by
      unfold hpX
      rw [← real_inner_self_eq_norm_sq (x + gradVec u z),
        inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm (gradVec u z) x, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖gradVec u z‖])
  rw [hpAv_add continuous_const (hpCont_mul continuous_const
      (hpCont_inner continuous_const hc)),
    hpAv_const hL, hpAv_mul, hpConst_grad hL x hu, mul_zero, add_zero] at h
  exact h

private lemma hpHom_lower (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ z x, b * ‖x‖ ^ 2 ≤ quadForm (A z) x)
    (x : Euc 2) :
    b * ‖x‖ ^ 2 ≤ quadForm (homMatrix hPDE L A) x := by
  have hu := hpU_sol hPDE hA x
  have hc := hpX_smooth hu.1 x
  rw [hpEnergy_eq hPDE hA hu]
  apply (mul_le_mul_of_nonneg_left (hpX_lower hA.pos x hu.1) hb0).trans
  rw [← hpAv_mul]
  exact hpAv_mono (continuous_const.mul (hc.continuous.norm.pow 2))
    (hpQuad_cont hA.smooth hc) (fun z => hb z _)

private lemma hpX_bound (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    {x : Euc 2} {u : Euc 2 → ℝ} (hu : hpSol L A x u)
    {a b : ℝ} (ha : 0 < a) (hell : IsSymmElliptic A a b) :
    a * hpAv L (fun z => ‖hpX x u z‖ ^ 2) ≤ b * ‖x‖ ^ 2 := by
  have hc := hpX_smooth hu.1 x
  rw [← hpAv_mul]
  apply (hpAv_mono (continuous_const.mul (hc.continuous.norm.pow 2))
    (hpQuad_cont hA.smooth hc) (fun z => (hell.2 z _).1)).trans
  rw [← hpEnergy_eq hPDE hA hu]
  exact hpHom_upper hPDE hA (fun z w => (hell.2 z w).2) x

private lemma hpX_bound_four (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    {x : Euc 2} {u : Euc 2 → ℝ} (hu : hpSol L A x u) :
    hpAv L (fun z => ‖hpX x u z‖ ^ 2) ≤ 4 * ‖x‖ ^ 2 := by
  linarith [hpX_bound hPDE hA hu (by norm_num : (0 : ℝ) < 1 / 2) hA.ell]

private lemma hpX_bound_two (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    (hd : ∀ z, matOpNorm (A z - 1) ≤ 1 / 8)
    {x : Euc 2} {u : Euc 2 → ℝ} (hu : hpSol L A x u) :
    hpAv L (fun z => ‖hpX x u z‖ ^ 2) ≤ 2 * ‖x‖ ^ 2 := by
  have h := hpX_bound hPDE hA hu (by norm_num : (0 : ℝ) < 1 - 1 / 8)
    (hpEll hA.ell.1 hd)
  nlinarith [sq_nonneg ‖x‖]

private lemma hpCompare (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A B : Euc 2 → Mat 2} (hA : hpData L A) (hB : hpData L B)
    (hd : ∀ z, matOpNorm (A z - 1) ≤ 1 / 8)
    {η : ℝ} (hη : 0 ≤ η)
    (hAB : ∀ z x, quadForm (B z) x - quadForm (A z) x ≤ η * ‖x‖ ^ 2)
    (x : Euc 2) :
    quadForm (homMatrix hPDE L B) x ≤
      quadForm (homMatrix hPDE L A) x + 2 * η * ‖x‖ ^ 2 := by
  have hu := hpU_sol hPDE hA x
  have hc := hpX_smooth hu.1 x
  have hca := hpQuad_cont hA.smooth hc
  have hcb := hpQuad_cont hB.smooth hc
  have hh := hpAv_mono (L := L) (hpCont_sub hcb hca)
    (hpCont_mul continuous_const (hpCont_sq hc.continuous))
    (fun z => hAB z (hpX x (hpU hPDE hA x) z))
  rw [hpAv_sub hcb hca, hpAv_mul, ← hpEnergy_eq hPDE hA hu] at hh
  have h₁ := hpEnergy_min hPDE hB (hpU_sol hPDE hB x) hu.1
  have h₂ := mul_le_mul_of_nonneg_left (hpX_bound_two hPDE hA hd hu) hη
  linarith

private lemma hpPeriodic_mul {α : Type*} {L : ℕ} {f : Euc 2 → α}
    (hf : IsHexPeriodic (L : ℝ) f) (k : ℕ) :
    IsHexPeriodic ((L * k : ℕ) : ℝ) f := by
  intro y n m
  have h : ((L * k : ℕ) : ℝ) • hexLatticeVec n m =
      (L : ℝ) • hexLatticeVec ((k : ℤ) * n) ((k : ℤ) * m) := by
    simp only [hexLatticeVec, Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
      smul_add, smul_smul]
    congr 2 <;> ring
  rw [h]
  exact hf y _ _

private lemma hpPeriodic_dvd {α : Type*} {L K : ℕ} {f : Euc 2 → α}
    (hf : IsHexPeriodic (L : ℝ) f) (hd : L ∣ K) :
    IsHexPeriodic (K : ℝ) f := by
  obtain ⟨k, rfl⟩ := hd
  exact hpPeriodic_mul hf k

private noncomputable def hpJ : Mat 2 := !![0, -1; 1, 0]

private lemma hpPerp (u : Euc 2 → ℝ) (z : Euc 2) :
    perpGrad u z = hpAct hpJ (gradVec u z) := by
  ext i
  fin_cases i <;> simp [perpGrad, gradVec, hpAct_apply, hpJ]

private lemma hpPerp_mean {L : ℝ} (hL : 0 < L)
    {p : Euc 2 → ℝ} (hp : hpTest L p) (y : Euc 2) :
    hpAv L (fun z => inner ℝ (perpGrad p z) y) = 0 := by
  have he : (fun z => inner ℝ (perpGrad p z) y) =
      (fun z => inner ℝ (hpAct hpJ.transpose y) (gradVec p z)) := by
    funext z
    rw [hpPerp, hpAct_transpose, real_inner_comm]
  rw [he, hpConst_grad hL _ hp]

private lemma hpPerp_smooth {p : Euc 2 → ℝ} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (perpGrad p) := by
  rw [show perpGrad p = fun z => hpAct hpJ (gradVec p z) from funext (hpPerp p)]
  exact hpAct_smooth (A := fun _ => hpJ) (fun _ _ => contDiff_const) (hpGrad_smooth hp)

private lemma hpStream (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    {x : Euc 2} {u : Euc 2 → ℝ} (hu : hpSol L A x u) :
    ∃ p : Euc 2 → ℝ, hpTest L p ∧
      ∀ z, hpFlux A x u z =
        hpAct (homMatrix hPDE L A) x + perpGrad p z := by
  let F := hpFlux A x u
  let b : Euc 2 := (volume (hexCell L)).toReal⁻¹ • ∫ z in hexCell L, F z
  have hF : ContDiff ℝ ∞ F := hpFlux_smooth hA x hu.1
  have hFp : IsHexPeriodic L F := hpFlux_per hA x hu.1
  have hb : b = hpAct (homMatrix hPDE L A) x := by
    ext i
    rw [← hpMean_coord hPDE hA hu]
    let T : Euc 2 →L[ℝ] ℝ := innerSL ℝ (hpE i)
    have hT : ∀ w, T w = inner ℝ w (hpE i) := by
      intro w
      change inner ℝ (hpE i) w = _
      exact real_inner_comm _ _
    rw [← hpCoord b i, ← hT]
    unfold b
    rw [map_smul, smul_eq_mul, ← T.integral_comp_comm (hpInt L hF.continuous)]
    exact congrArg (fun t : ℝ => (volume (hexCell L)).toReal⁻¹ * t)
      (by simp only [hT, F])
  let q : Euc 1 × Euc 2 → Euc 2 := fun w => F w.2 - b
  have hq : ContDiff ℝ ∞ q := (hF.comp contDiff_snd).sub contDiff_const
  have hqp : ∀ a : Euc 1, IsHexPeriodic L (fun z => q (a, z)) := by
    intro a z n m
    simp only [q, hFp z n m]
  have hqd : ∀ a : Euc 1, ∀ z, divVec (fun w => q (a, w)) z = 0 := by
    intro a z
    have hd : divVec F z = 0 := hu.2 z
    unfold divVec at hd ⊢
    have he (i : Fin 2) :
        fderiv ℝ (fun w => q (a, w) i) z = fderiv ℝ (fun w => F w i) z := by
      change fderiv ℝ (fun w => F w i - b i) z = _
      exact ((hpCD_coord hF i).differentiable (by simp) z).hasFDerivAt.sub_const
        (b i) |>.fderiv
    simp only [he]
    exact hd
  have hqm : ∀ a : Euc 1, (∫ z in hexCell L, q (a, z)) = 0 := by
    intro a
    change (∫ z in hexCell L, F z - b) = 0
    rw [integral_sub (hpInt L hF.continuous) (hpInt L continuous_const),
      setIntegral_const]
    change (∫ z in hexCell L, F z) - (volume (hexCell L)).toReal • b = 0
    unfold b
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hpVolume hA.pos)), one_smul, sub_self]
  obtain ⟨ψ, hψ, hψp, _, hψq⟩ :=
    hPDE.torus_stream_exists L hA.pos 1 q hq hqp hqd hqm
  refine ⟨fun z => ψ (0, z),
    ⟨hψ.comp (contDiff_const.prodMk contDiff_id), hψp 0⟩, ?_⟩
  intro z
  rw [hψq 0 z, ← hb]
  change F z = b + (F z - b)
  abel

private lemma hpStream_mean (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    {x b : Euc 2} {u p : Euc 2 → ℝ} (hu : hpSol L A x u)
    (hp : hpTest L p) (he : ∀ z, hpFlux A x u z = b + perpGrad p z) :
    hpAct (homMatrix hPDE L A) x = b := by
  ext i
  rw [← hpMean_coord hPDE hA hu]
  simp only [he, inner_add_left]
  rw [hpAv_add continuous_const ((hpPerp_smooth hp.1).continuous.inner continuous_const),
    hpAv_const hA.pos, hpPerp_mean hA.pos hp, add_zero, hpCoord]

private lemma hpHom_scale (hPDE : ClassicalEllipticPDE)
    {L K : ℕ} (hd : L ∣ K)
    {A : Euc 2 → Mat 2} (hA : hpData (L : ℝ) A) (hK : 0 < (K : ℝ)) :
    homMatrix hPDE (K : ℝ) A = homMatrix hPDE (L : ℝ) A := by
  let hB : hpData (K : ℝ) A :=
    ⟨hK, hA.smooth, hpPeriodic_dvd hA.per hd, hA.ell⟩
  have hh (x : Euc 2) :
      hpAct (homMatrix hPDE (K : ℝ) A) x =
        hpAct (homMatrix hPDE (L : ℝ) A) x := by
    have hu := hpU_sol hPDE hA x
    obtain ⟨p, hp, he⟩ := hpStream hPDE hA hu
    have hu' : hpSol (K : ℝ) A x (hpU hPDE hA x) :=
      ⟨⟨hu.1.1, hpPeriodic_dvd hu.1.2 hd⟩, hu.2⟩
    exact hpStream_mean hPDE hB hu' (p := p)
      ⟨hp.1, hpPeriodic_dvd hp.2 hd⟩ he
  ext i j
  have h := congrArg (fun w : Euc 2 => w i) (hh (hpE j))
  fin_cases j <;> simpa [hpAct_apply, hpE] using h

private lemma hpD6_refl : IsD6Matrix reflS := by
  refine ⟨0, true, ?_⟩
  simp

private lemma hpD6_rot : IsD6Matrix rotPi3 := by
  refine ⟨1, false, ?_⟩
  simp

private lemma hpD6_periodic {L : ℝ} {Q : Mat 2} (hQ : IsD6Matrix Q)
    {u : Euc 2 → ℝ} (hu : IsHexPeriodic L u) :
    IsHexPeriodic L (fun z => u (hpAct Q.transpose z)) := by
  intro z n m
  obtain ⟨a, b, hab⟩ := hexLattice_D6_invariant hQ n m
  change hpAct Q.transpose (hexLatticeVec n m) = hexLatticeVec a b at hab
  change u (hpAct Q.transpose (z + L • hexLatticeVec n m)) = u (hpAct Q.transpose z)
  rw [hpAct_add, hpAct_smul, hab]
  exact hu _ _ _

private lemma hpD6_grad (Q : Mat 2) {u : Euc 2 → ℝ} (hu : ContDiff ℝ ∞ u)
    (z : Euc 2) :
    gradVec (fun w => u (hpAct Q.transpose w)) z =
      hpAct Q (gradVec u (hpAct Q.transpose z)) := by
  let T := (Matrix.toEuclideanLin Q.transpose).toContinuousLinearMap
  have hd := ((hu.differentiable (by simp) (T z)).hasFDerivAt).comp z T.hasFDerivAt
  ext i
  change fderiv ℝ (u ∘ T) z (hpE i) = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, hpAct_apply]
  have he : T (hpE i) = Q i 0 • hpE 0 + Q i 1 • hpE 1 := by
    change hpAct Q.transpose (hpE i) = _
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [hpAct_apply, hpE, Matrix.transpose_apply]
  rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

private lemma hpD6_perp (Q : Mat 2) {p : Euc 2 → ℝ} (hp : ContDiff ℝ ∞ p)
    (z : Euc 2) :
    perpGrad (fun w => Matrix.det Q * p (hpAct Q.transpose w)) z =
      Matrix.det Q • hpAct hpJ (hpAct Q (gradVec p (hpAct Q.transpose z))) := by
  let f := fun w => p (hpAct Q.transpose w)
  have hf : ContDiff ℝ ∞ f :=
    hp.comp (Matrix.toEuclideanLin Q.transpose).toContinuousLinearMap.contDiff
  have hg : gradVec (fun w => Matrix.det Q * f w) z =
      Matrix.det Q • gradVec f z := by
    ext i
    change fderiv ℝ (fun w => Matrix.det Q * f w) z (hpE i) =
      Matrix.det Q * fderiv ℝ f z (hpE i)
    rw [((hf.differentiable (by simp) z).hasFDerivAt.const_mul
      (Matrix.det Q)).fderiv]
    rfl
  rw [hpPerp, hg, hpAct_smul]
  unfold f
  rw [hpD6_grad Q hp]

private lemma hpJ_orth {Q : Mat 2} (hQ : IsD6Matrix Q) (x : Euc 2) :
    Matrix.det Q • hpAct hpJ (hpAct Q x) = hpAct Q (hpAct hpJ x) := by
  have h := (isD6Matrix_orthogonal hQ).1
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h01 h11
  ext i
  fin_cases i
  · simp [hpAct_apply, hpJ, Matrix.det_fin_two]
    linear_combination
      (Q 0 1 * x 0) * h00 + (-Q 0 0 * x 0 + Q 0 1 * x 1) * h01 +
        (-Q 0 0 * x 1) * h11
  · simp [hpAct_apply, hpJ, Matrix.det_fin_two]
    linear_combination
      (Q 1 1 * x 0) * h00 + (-Q 1 0 * x 0 + Q 1 1 * x 1) * h01 +
        (-Q 1 0 * x 1) * h11

private lemma hpStream_sol {L : ℝ} {A : Euc 2 → Mat 2}
    {x b : Euc 2} {u p : Euc 2 → ℝ} (hu : hpTest L u)
    (hp : hpTest L p) (he : ∀ z, hpFlux A x u z = b + perpGrad p z) :
    hpSol L A x u := by
  refine ⟨hu, ?_⟩
  intro z
  change divVec (hpFlux A x u) z = 0
  rw [funext he]
  have hd := divVec_perpGrad_eq_zero (hp.1.of_le (by simp)) z
  have hc := hpPerp_smooth hp.1
  unfold divVec at hd ⊢
  have he' (i : Fin 2) :
      fderiv ℝ (fun w => (b + perpGrad p w) i) z =
        fderiv ℝ (fun w => perpGrad p w i) z := by
    change fderiv ℝ (fun w => b i + perpGrad p w i) z = _
    exact (((hpCD_coord hc i).differentiable (by simp) z).hasFDerivAt.const_add
      (b i)).fderiv
  simp only [he']
  exact hd

private lemma hpCov (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A B : Euc 2 → Mat 2} (hA : hpData L A) (hB : hpData L B)
    {Q : Mat 2} (hQ : IsD6Matrix Q)
    (hAB : ∀ z, Q * A (hpAct Q.transpose z) * Q.transpose = B z) :
    Q * homMatrix hPDE L A * Q.transpose = homMatrix hPDE L B := by
  have ho := isD6Matrix_orthogonal hQ
  have hh (y : Euc 2) :
      hpAct (homMatrix hPDE L B) y =
        hpAct Q (hpAct (homMatrix hPDE L A) (hpAct Q.transpose y)) := by
    let x := hpAct Q.transpose y
    let u := hpU hPDE hA x
    have hu : hpSol L A x u := hpU_sol hPDE hA x
    obtain ⟨p, hp, he⟩ := hpStream hPDE hA hu
    let v := fun z => u (hpAct Q.transpose z)
    let r := fun z => Matrix.det Q * p (hpAct Q.transpose z)
    have ht : ContDiff ℝ ∞ (hpAct Q.transpose) :=
      (Matrix.toEuclideanLin Q.transpose).toContinuousLinearMap.contDiff
    have hv : hpTest L v :=
      ⟨hu.1.1.comp ht, hpD6_periodic hQ hu.1.2⟩
    have hr : hpTest L r := by
      refine ⟨contDiff_const.mul (hp.1.comp ht), ?_⟩
      intro z n m
      unfold r
      exact congrArg (fun t : ℝ => Matrix.det Q * t) (hpD6_periodic hQ hp.2 z n m)
    have hf (z : Euc 2) :
        hpFlux B y v z = hpAct Q (hpAct (homMatrix hPDE L A) x) + perpGrad r z := by
      have hx : hpX y v z = hpAct Q (hpX x u (hpAct Q.transpose z)) := by
        unfold hpX v
        rw [hpD6_grad Q hu.1.1, hpAct_add]
        have hxy : hpAct Q x = y := by
          unfold x
          rw [← hpAct_mul, ho.2.1, hpAct_one]
        rw [hxy]
      unfold hpFlux
      rw [← hAB z, hx, hpAct_mul, hpAct_mul,
        ← hpAct_mul Q.transpose Q, ho.1, hpAct_one]
      change hpAct Q (hpFlux A x u (hpAct Q.transpose z)) = _
      rw [he, hpAct_add, hpPerp, hpD6_perp Q hp.1, hpJ_orth hQ]
    exact hpStream_mean hPDE hB (hpStream_sol hv hr hf) hr hf
  ext i j
  have h := congrArg (fun w : Euc 2 => w i) (hh (hpE j))
  rw [← hpAct_mul, ← hpAct_mul] at h
  fin_cases j <;>
    simpa [hpAct_apply, hpE] using h.symm

private lemma hpIso_matrix {H : Mat 2}
    (hs : reflS * H * reflS.transpose = H)
    (hr : rotPi3 * H * rotPi3.transpose = H) :
    H = H 0 0 • (1 : Mat 2) := by
  have hs01 := congrFun (congrFun hs 0) 1
  have hs10 := congrFun (congrFun hs 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] at hs01 hs10
  simp [reflS] at hs01 hs10
  have h01 : H 0 1 = 0 := by linarith
  have h10 : H 1 0 = 0 := by linarith
  have h00 := congrFun (congrFun hr 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] at h00
  simp [rotPi3, h01, h10] at h00
  have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h11 : H 1 1 = H 0 0 := by
    linear_combination 4 / 3 * h00 - H 1 1 / 3 * hsqrt
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.one_apply, h01, h10, h11]

private lemma hpIso (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    (hD : IsD6Invariant A) {δ : ℝ} (hδ : δ ≤ 1 / 8)
    (hd : ∀ z, matOpNorm (A z - 1) ≤ δ) :
    ∃ a : ℝ, a ∈ Icc (1 - δ) (1 + δ) ∧
      homMatrix hPDE L A = a • (1 : Mat 2) := by
  have hs := hpCov hPDE hA hA hpD6_refl (hD _ hpD6_refl)
  have hr := hpCov hPDE hA hA hpD6_rot (hD _ hpD6_rot)
  have he := hpIso_matrix hs hr
  let a := homMatrix hPDE L A 0 0
  have hell := hpEll hA.ell.1 hd
  have hlo := hpHom_lower hPDE hA (by linarith : 0 ≤ 1 - δ)
    (fun z x => (hell.2 z x).1) (hpE 0)
  have hup := hpHom_upper hPDE hA (fun z x => (hell.2 z x).2) (hpE 0)
  change homMatrix hPDE L A = a • (1 : Mat 2) at he
  rw [he, hpQuad_scalar, hpEnorm] at hlo hup
  exact ⟨a, ⟨by simpa using hlo, by simpa using hup⟩, he⟩

private noncomputable def hpShift (A : Euc 2 → Mat 2) (t : ℝ) (M : Mat 2)
    (z : Euc 2) : Mat 2 :=
  A z + t • M

private lemma hpShift_data {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    (hd : ∀ z, matOpNorm (A z - 1) ≤ 1 / 8)
    {M : Mat 2} (hM : M.IsSymm) (hm : matOpNorm M ≤ 1)
    {t : ℝ} (ht : |t| ≤ 1 / 8) :
    hpData L (hpShift A t M) := by
  refine ⟨hA.pos, ?_, ?_, ?_⟩
  · intro i j
    simp only [hpShift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hA.smooth i j).add contDiff_const
  · intro z n m
    unfold hpShift
    rw [hA.per z n m]
  · refine ⟨?_, ?_⟩
    · intro z
      change (A z + t • M).transpose = _
      have h₁ : (A z).transpose = A z := hA.ell.1 z
      have h₂ : M.transpose = M := hM
      rw [Matrix.transpose_add, Matrix.transpose_smul, h₁, h₂]
      rfl
    · intro z x
      have ha := (hpEll hA.ell.1 hd).2 z x
      have hm' := (hpQuad_bound M x).trans
        (mul_le_mul_of_nonneg_right hm (sq_nonneg ‖x‖))
      have hh : |t * quadForm M x| ≤ 1 / 8 * ‖x‖ ^ 2 := by
        rw [abs_mul]
        exact mul_le_mul ht (by simpa using hm') (abs_nonneg _) (by norm_num)
      unfold hpShift
      rw [hpQuad_add, hpQuad_smul]
      obtain ⟨hl, hu⟩ := abs_le.mp hh
      constructor <;> nlinarith [ha.1, ha.2, sq_nonneg ‖x‖]

private noncomputable def hpD (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    (M : Mat 2) (x : Euc 2) : ℝ :=
  hpAv L (fun z => quadForm M (hpX x (hpU hPDE hA x) z))

private lemma hpD_linear (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    (M N : Mat 2) (a b : ℝ) (x : Euc 2) :
    hpD hPDE hA (a • M + b • N) x =
      a * hpD hPDE hA M x + b * hpD hPDE hA N x := by
  have hc := hpX_smooth (hpU_sol hPDE hA x).1 x
  unfold hpD
  simp only [hpQuad_add, hpQuad_smul]
  rw [hpAv_add (hpCont_mul continuous_const (hpQuad_const_cont M hc))
    (hpCont_mul continuous_const (hpQuad_const_cont N hc)), hpAv_mul, hpAv_mul]

private lemma hpShift_lower_point {A M : Mat 2} (ha : A.IsSymm) (hm : M.IsSymm)
    (hn : matOpNorm M ≤ 1) {t : ℝ}
    (he : ∀ z, 1 / 2 * ‖z‖ ^ 2 ≤ quadForm (A + t • M) z)
    (x y : Euc 2) :
    quadForm A x + t * quadForm M x +
      2 * inner ℝ (hpAct A x) (y - x) - 2 * t ^ 2 * ‖x‖ ^ 2 ≤
        quadForm (A + t • M) y := by
  let w := y - x
  have hbound : |inner ℝ (hpAct M x) w| ≤ ‖x‖ * ‖w‖ := by
    apply (abs_real_inner_le_norm _ _).trans
    exact mul_le_mul_of_nonneg_right
      ((hpAct_norm _ _).trans (by simpa using
        mul_le_mul_of_nonneg_right hn (norm_nonneg x))) (norm_nonneg _)
  have hb : -( |t| * (‖x‖ * ‖w‖)) ≤ t * inner ℝ (hpAct M x) w := by
    apply (abs_le.mp _).1
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
  have hc : -(2 * t ^ 2 * ‖x‖ ^ 2) ≤
      quadForm (A + t • M) w + 2 * t * inner ℝ (hpAct M x) w := by
    have hs := sq_nonneg (‖w‖ - 2 * |t| * ‖x‖)
    have ht2 := sq_abs t
    nlinarith [he w, congrArg (fun r : ℝ => r * ‖x‖ ^ 2) ht2]
  have hex (B : Mat 2) (hs : B.IsSymm) :
      quadForm B y =
        quadForm B x + 2 * inner ℝ (hpAct B x) w + quadForm B w := by
    have hy : y = x + w := by unfold w; abel
    calc
      quadForm B y = quadForm B (x + w) := congrArg (quadForm B) hy
      _ = _ := by
        rw [hpQuad, hpQuad, hpQuad, hpAct_add]
        simp only [inner_add_left, inner_add_right, hpSelfAdj hs w x]
        ring
  rw [hpQuad_add, hpQuad_smul] at hc ⊢
  rw [hex A ha, hex M hm]
  change _ + 2 * inner ℝ (hpAct A x) w - _ ≤ _
  linarith

private lemma hpExpansion (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    {M : Mat 2} (hM : M.IsSymm) (hm : matOpNorm M ≤ 1)
    {t : ℝ} (hB : hpData L (hpShift A t M)) (x : Euc 2) :
    |quadForm (homMatrix hPDE L (hpShift A t M)) x -
      quadForm (homMatrix hPDE L A) x - t * hpD hPDE hA M x| ≤
        8 * t ^ 2 * ‖x‖ ^ 2 := by
  let u := hpU hPDE hA x
  let v := hpU hPDE hB x
  have hu : hpSol L A x u := hpU_sol hPDE hA x
  have hv : hpSol L (hpShift A t M) x v := hpU_sol hPDE hB x
  have hcu := hpX_smooth hu.1 x
  have hcv := hpX_smooth hv.1 x
  have hf := (hpFlux_smooth hA x hu.1).continuous
  have hca := hpQuad_cont hA.smooth hcu
  have hcm := hpQuad_const_cont M hcu
  have hcb := hpQuad_cont hB.smooth hcv
  have hcn := hpCont_sq hcu.continuous
  have hcg : Continuous (fun z => inner ℝ (hpFlux A x u z)
      (gradVec v z - gradVec u z)) :=
    hpCont_inner hf ((hpGrad_smooth hv.1.1).continuous.sub
      (hpGrad_smooth hu.1.1).continuous)
  have hg : hpAv L (fun z => inner ℝ (hpFlux A x u z)
      (gradVec v z - gradVec u z)) = 0 := by
    simp only [inner_sub_right]
    rw [hpAv_sub (hf.inner (hpGrad_smooth hv.1.1).continuous)
      (hf.inner (hpGrad_smooth hu.1.1).continuous),
      hpOrth hA hu hv.1, hpOrth hA hu hu.1, sub_zero]
  have hlow := hpAv_mono (L := L)
    (hpCont_sub (hpCont_add (hpCont_add hca (hpCont_mul continuous_const hcm))
      (hpCont_mul continuous_const hcg)) (hpCont_mul continuous_const hcn)) hcb
    (fun z => show quadForm (A z) (hpX x u z) +
          t * quadForm M (hpX x u z) +
          2 * inner ℝ (hpFlux A x u z) (gradVec v z - gradVec u z) -
          2 * t ^ 2 * ‖hpX x u z‖ ^ 2 ≤
          quadForm (hpShift A t M z) (hpX x v z) by
      have h := hpShift_lower_point (hA.ell.1 z) hM hm
        (t := t) (fun w => (hB.ell.2 z w).1) (hpX x u z) (hpX x v z)
      have he : hpX x v z - hpX x u z = gradVec v z - gradVec u z := by
        unfold hpX
        abel
      rw [he] at h
      exact h)
  rw [hpAv_sub (hpCont_add (hpCont_add hca (hpCont_mul continuous_const hcm))
      (hpCont_mul continuous_const hcg)) (hpCont_mul continuous_const hcn),
    hpAv_add (hpCont_add hca (hpCont_mul continuous_const hcm))
      (hpCont_mul continuous_const hcg),
    hpAv_add hca (hpCont_mul continuous_const hcm),
    hpAv_mul, hpAv_mul, hpAv_mul, hg, ← hpEnergy_eq hPDE hA hu,
    ← hpEnergy_eq hPDE hB hv] at hlow
  have hup := hpEnergy_min hPDE hB hv hu.1
  simp only [hpShift, hpQuad_add, hpQuad_smul] at hup
  rw [hpAv_add hca (hpCont_mul continuous_const hcm), hpAv_mul,
    ← hpEnergy_eq hPDE hA hu] at hup
  have hn := mul_le_mul_of_nonneg_left (hpX_bound_four hPDE hA hu)
    (show 0 ≤ 2 * t ^ 2 by positivity)
  change |quadForm (homMatrix hPDE L (hpShift A t M)) x -
    quadForm (homMatrix hPDE L A) x -
      t * hpAv L (fun z => quadForm M (hpX x u z))| ≤ _
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith
  · have hnonneg : 0 ≤ 8 * t ^ 2 * ‖x‖ ^ 2 := by positivity
    linarith

private lemma hpSmall {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 / 8 → |t * a| ≤ b * t ^ 2) :
    a = 0 := by
  by_contra ha
  have ha' := abs_pos.mpr ha
  let t := min (1 / 8 : ℝ) (|a| / (b + 1))
  have ht : 0 < t := lt_min (by norm_num) (div_pos ha' (by linarith))
  have ht' : t ≤ 1 / 8 := min_le_left _ _
  have ht'' : t * (b + 1) ≤ |a| :=
    (le_div_iff₀ (by linarith : 0 < b + 1)).mp (min_le_right _ _)
  have hh := h t ht ht'
  rw [abs_mul, abs_of_pos ht] at hh
  nlinarith [mul_le_mul_of_nonneg_left ht'' ht.le]

private lemma hpD_cov (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    (hd : ∀ z, matOpNorm (A z - 1) ≤ 1 / 8) (hD : IsD6Invariant A)
    {M N Q : Mat 2} (hQ : IsD6Matrix Q)
    (hM : M.IsSymm) (hm : matOpNorm M ≤ 1)
    (hN : N.IsSymm) (hn : matOpNorm N ≤ 1)
    (he : Q * M * Q.transpose = N) (x : Euc 2) :
    hpD hPDE hA N x = hpD hPDE hA M (hpAct Q.transpose x) := by
  apply sub_eq_zero.mp
  apply hpSmall (b := 16 * ‖x‖ ^ 2) (by positivity)
  intro t ht ht'
  have ht'' : |t| ≤ 1 / 8 := by rwa [abs_of_pos ht]
  have hB := hpShift_data hA hd hM hm ht''
  have hC := hpShift_data hA hd hN hn ht''
  have hcov := hpCov hPDE hB hC hQ (by
    intro z
    unfold hpShift
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      he]
    exact congrArg (fun W : Mat 2 => W + t • N) (hD Q hQ z))
  have hcov₀ := hpCov hPDE hA hA hQ (hD Q hQ)
  have h₁ := hpExpansion hPDE hA hM hm hB (hpAct Q.transpose x)
  have h₂ := hpExpansion hPDE hA hN hn hC x
  have hnq : ‖hpAct Q.transpose x‖ = ‖x‖ := (isD6Matrix_orthogonal hQ).2.2 x
  rw [hnq, ← hpAct_conj, ← hpAct_conj, hcov, hcov₀] at h₁
  obtain ⟨ha, hb⟩ := abs_le.mp h₁
  obtain ⟨hc, hd'⟩ := abs_le.mp h₂
  apply abs_le.mpr
  constructor <;> linarith

private lemma hpRefl_symm : reflS.IsSymm := by
  change reflS.transpose = reflS
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma hpRefl_norm : matOpNorm reflS ≤ 1 := by
  apply hpOp_of_quad hpRefl_symm (by norm_num)
  intro x
  simp [quadForm, reflS, Fin.sum_univ_two, hpNorm]
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private noncomputable def hpK : Mat 2 :=
  !![-(1 / 2), Real.sqrt 3 / 2; Real.sqrt 3 / 2, 1 / 2]

private lemma hpK_eq : rotPi3 * reflS * rotPi3.transpose = hpK := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;>
    simp [rotPi3, reflS, hpK] <;> nlinarith

private lemma hpK_symm : hpK.IsSymm := by
  change hpK.transpose = hpK
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma hpK_norm : matOpNorm hpK ≤ 1 := by
  apply hpOp_of_quad hpK_symm (by norm_num)
  intro x
  rw [← hpK_eq, hpAct_conj]
  have h := hpQuad_bound reflS (hpAct rotPi3.transpose x)
  have hn : ‖hpAct rotPi3.transpose x‖ = ‖x‖ :=
    (isD6Matrix_orthogonal hpD6_rot).2.2 x
  rw [hn] at h
  exact h.trans (mul_le_mul_of_nonneg_right hpRefl_norm (sq_nonneg _))

private lemma hpK_rot :
    rotPi3 * hpK * rotPi3.transpose =
      (-1 : ℝ) • reflS + (-1 : ℝ) • hpK := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h' := congrArg (fun r : ℝ => Real.sqrt 3 * r) h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;>
    simp [rotPi3, reflS, hpK] <;> linarith

private lemma hpConj_symm {M : Mat 2} (hM : M.IsSymm) (Q : Mat 2) :
    (Q * M * Q.transpose).IsSymm := by
  change (Q * M * Q.transpose).transpose = _
  have h : M.transpose = M := hM
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h,
    Matrix.mul_assoc]

private lemma hpConj_norm {M Q : Mat 2} (hM : M.IsSymm) (hm : matOpNorm M ≤ 1)
    (hQ : IsD6Matrix Q) :
    matOpNorm (Q * M * Q.transpose) ≤ 1 := by
  apply hpOp_of_quad (hpConj_symm hM Q) (by norm_num)
  intro x
  rw [hpAct_conj]
  have hn : ‖hpAct Q.transpose x‖ = ‖x‖ := (isD6Matrix_orthogonal hQ).2.2 x
  exact (hpQuad_bound M _).trans (by
    rw [hn]
    exact mul_le_mul_of_nonneg_right hm (sq_nonneg _))

private lemma hpDiagonal_quad {H : Mat 2} (hs : reflS * H * reflS.transpose = H)
    (x : Euc 2) :
    quadForm H x = x 0 ^ 2 * quadForm H (hpE 0) +
      x 1 ^ 2 * quadForm H (hpE 1) := by
  have hs01 := congrFun (congrFun hs 0) 1
  have hs10 := congrFun (congrFun hs 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] at hs01 hs10
  simp [reflS] at hs01 hs10
  have h01 : H 0 1 = 0 := by linarith
  have h10 : H 1 0 = 0 := by linarith
  simp [quadForm, Fin.sum_univ_two, hpE, h01, h10]
  <;> ring

private lemma hpD_diagonal (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    (hd : ∀ z, matOpNorm (A z - 1) ≤ 1 / 8) (hD : IsD6Invariant A)
    (x : Euc 2) :
    hpD hPDE hA reflS x =
      x 0 ^ 2 * hpD hPDE hA reflS (hpE 0) +
      x 1 ^ 2 * hpD hPDE hA reflS (hpE 1) := by
  apply sub_eq_zero.mp
  apply hpSmall (b := 16 * ‖x‖ ^ 2) (by positivity)
  intro t ht ht'
  have ht'' : |t| ≤ 1 / 8 := by rwa [abs_of_pos ht]
  have hB := hpShift_data hA hd hpRefl_symm hpRefl_norm ht''
  have hcov := hpCov hPDE hB hB hpD6_refl (by
    intro z
    unfold hpShift
    have he : reflS * reflS * reflS.transpose = reflS := by
      rw [Matrix.mul_assoc, (isD6Matrix_orthogonal hpD6_refl).2.1, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      he]
    exact congrArg (fun W : Mat 2 => W + t • reflS) (hD _ hpD6_refl z))
  have hcov₀ := hpCov hPDE hA hA hpD6_refl (hD _ hpD6_refl)
  have h := hpExpansion hPDE hA hpRefl_symm hpRefl_norm hB x
  have h₀ := hpExpansion hPDE hA hpRefl_symm hpRefl_norm hB (hpE 0)
  have h₁ := hpExpansion hPDE hA hpRefl_symm hpRefl_norm hB (hpE 1)
  rw [hpDiagonal_quad hcov x, hpDiagonal_quad hcov₀ x, hpNorm] at h
  rw [hpEnorm] at h₀ h₁
  rw [hpNorm]
  obtain ⟨ha, hb⟩ := abs_le.mp h
  obtain ⟨hc, hd'⟩ := abs_le.mp h₀
  obtain ⟨he, hf⟩ := abs_le.mp h₁
  have hc' := mul_le_mul_of_nonneg_left hc (sq_nonneg (x 0))
  have hd'' := mul_le_mul_of_nonneg_left hd' (sq_nonneg (x 0))
  have he' := mul_le_mul_of_nonneg_left he (sq_nonneg (x 1))
  have hf' := mul_le_mul_of_nonneg_left hf (sq_nonneg (x 1))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma hpD_trace (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    (hd : ∀ z, matOpNorm (A z - 1) ≤ 1 / 8) (hD : IsD6Invariant A) :
    hpD hPDE hA reflS (hpE 1) = -hpD hPDE hA reflS (hpE 0) := by
  let R := rotPi3
  let x := hpE 0
  let y := hpAct R.transpose x
  let z := hpAct R.transpose y
  have h₁ := hpD_cov hPDE hA hd hD hpD6_rot hpRefl_symm hpRefl_norm
    hpK_symm hpK_norm hpK_eq x
  have h₂ := hpD_cov hPDE hA hd hD hpD6_rot hpRefl_symm hpRefl_norm
    hpK_symm hpK_norm hpK_eq y
  have h₃ := hpD_cov hPDE hA hd hD hpD6_rot hpK_symm hpK_norm
    (hpConj_symm hpK_symm rotPi3) (hpConj_norm hpK_symm hpK_norm hpD6_rot)
    rfl x
  change hpD hPDE hA hpK x = hpD hPDE hA reflS y at h₁
  change hpD hPDE hA hpK y = hpD hPDE hA reflS z at h₂
  change hpD hPDE hA (rotPi3 * hpK * rotPi3.transpose) x =
    hpD hPDE hA hpK y at h₃
  rw [hpK_rot, hpD_linear, h₁, h₂, hpD_diagonal hPDE hA hd hD y,
    hpD_diagonal hPDE hA hd hD z] at h₃
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hy0 : y 0 ^ 2 = 1 / 4 := by
    norm_num [y, x, R, hpAct_apply, hpE, rotPi3]
  have hy1 : y 1 ^ 2 = 3 / 4 := by
    simp [y, x, R, hpAct_apply, hpE, rotPi3] <;> nlinarith
  have hz0' : z 0 = -(1 / 2) := by
    simp [z, y, x, R, hpAct_apply, hpE, rotPi3] <;> nlinarith
  have hz1' : z 1 = -(Real.sqrt 3 / 2) := by
    simp [z, y, x, R, hpAct_apply, hpE, rotPi3]
    <;> ring
  have hz0 : z 0 ^ 2 = 1 / 4 := by rw [hz0']; norm_num
  have hz1 : z 1 ^ 2 = 3 / 4 := by rw [hz1']; nlinarith
  rw [hy0, hy1, hz0, hz1] at h₃
  unfold x at h₃
  linarith

private lemma hpD_refl (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    (hd : ∀ z, matOpNorm (A z - 1) ≤ 1 / 8) (hD : IsD6Invariant A)
    (x : Euc 2) :
    hpD hPDE hA reflS x =
      hpD hPDE hA reflS (hpE 0) * quadForm reflS x := by
  rw [hpD_diagonal hPDE hA hd hD x, hpD_trace hPDE hA hd hD]
  simp [quadForm, reflS, Fin.sum_univ_two]
  <;> ring

private lemma hpDecompose {M : Mat 2} (hM : M.IsSymm) (ht : Matrix.trace M = 0) :
    ∃ a b : ℝ, M = a • reflS + b • hpK := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h10 := hpSymm_entry hM 0 1
  have h11 : M 1 1 = -M 0 0 := by
    have h : M 0 0 + M 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using ht
    linarith
  let b := 2 * M 0 1 * Real.sqrt 3 / 3
  refine ⟨M 0 0 + b / 2, b, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflS, hpK, b, h10, h11] <;>
    first | ring1 | linear_combination (-M 0 1 / 3) * hs

private lemma hpD_scalar (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    (hd : ∀ z, matOpNorm (A z - 1) ≤ 1 / 8) (hD : IsD6Invariant A)
    {M : Mat 2} (hM : M.IsSymm) (ht : Matrix.trace M = 0)
    (x : Euc 2) :
    hpD hPDE hA M x =
      hpD hPDE hA reflS (hpE 0) * quadForm M x := by
  have hk := hpD_cov hPDE hA hd hD hpD6_rot hpRefl_symm hpRefl_norm
    hpK_symm hpK_norm hpK_eq x
  rw [hpD_refl hPDE hA hd hD, ← hpAct_conj, hpK_eq] at hk
  obtain ⟨a, b, rfl⟩ := hpDecompose hM ht
  rw [hpD_linear, hpD_refl hPDE hA hd hD x, hk,
    hpQuad_add, hpQuad_smul, hpQuad_smul]
  ring

private lemma hpGrad_energy_point {A : Mat 2} {δ : ℝ}
    (hd : matOpNorm (A - 1) ≤ δ) (hδ : δ ≤ 1 / 8)
    (x w : Euc 2) :
    1 / 2 * ‖w‖ ^ 2 ≤ inner ℝ (hpAct A (x + w)) w -
      inner ℝ x w + δ ^ 2 * ‖x‖ ^ 2 := by
  have h₁ := hpQuad_bound (A - 1) w
  rw [hpQuad_sub, hpQuad_one, hpQuad] at h₁
  have h₂ := (abs_le.mp (h₁.trans
    (mul_le_mul_of_nonneg_right (hd.trans hδ) (sq_nonneg ‖w‖)))).1
  have he : hpAct (A - 1) x = hpAct A x - x := by
    ext i
    fin_cases i <;> simp [hpAct_apply, Matrix.one_apply] <;> ring
  have h₃ := (abs_real_inner_le_norm (hpAct (A - 1) x) w).trans
    (mul_le_mul_of_nonneg_right ((hpAct_norm _ _).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) (norm_nonneg _))
  rw [he, inner_sub_left] at h₃
  have h₄ := (abs_le.mp h₃).1
  rw [hpAct_add, inner_add_left]
  nlinarith [sq_nonneg (δ * ‖x‖ - ‖w‖ / 2), sq_nonneg ‖w‖]

private lemma hpGrad_energy {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    {δ : ℝ} (hd : ∀ z, matOpNorm (A z - 1) ≤ δ) (hδ : δ ≤ 1 / 8)
    {x : Euc 2} {u : Euc 2 → ℝ} (hu : hpSol L A x u) :
    hpAv L (fun z => ‖gradVec u z‖ ^ 2) ≤ 2 * δ ^ 2 * ‖x‖ ^ 2 := by
  have hc := (hpGrad_smooth hu.1.1).continuous
  have hf := (hpFlux_smooth hA x hu.1).continuous
  have h := hpAv_mono (L := L) (hpCont_mul continuous_const (hpCont_sq hc))
    (hpCont_add (hpCont_sub (hpCont_inner hf hc)
      (hpCont_inner continuous_const hc)) continuous_const)
    (fun z => hpGrad_energy_point (hd z) hδ x (gradVec u z))
  rw [hpAv_mul,
    hpAv_add (hpCont_sub (hpCont_inner hf hc)
      (hpCont_inner continuous_const hc)) continuous_const,
    hpAv_sub (hpCont_inner hf hc) (hpCont_inner continuous_const hc),
    hpOrth hA hu hu.1, hpConst_grad hA.pos x hu.1, hpAv_const hA.pos] at h
  linarith

private lemma hpC_bound (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    {δ : ℝ} (hd : ∀ z, matOpNorm (A z - 1) ≤ δ) (hδ : δ ≤ 1 / 8) :
    hpD hPDE hA reflS (hpE 0) ∈ Icc (1 - 4 * δ ^ 2) (1 + 4 * δ ^ 2) := by
  let x := hpE 0
  let u := hpU hPDE hA x
  have hu : hpSol L A x u := hpU_sol hPDE hA x
  have hc := hpGrad_smooth hu.1.1
  have hn : ‖x‖ = 1 := hpEnorm 0
  have hx : quadForm reflS x = 1 := by
    simp [x, hpE, quadForm, Fin.sum_univ_two, reflS]
  have he (z : Euc 2) :
      quadForm reflS (hpX x u z) =
        1 + 2 * inner ℝ (hpAct reflS x) (gradVec u z) +
          quadForm reflS (gradVec u z) := by
    unfold hpX
    rw [← hx, hpQuad, hpQuad, hpQuad, hpAct_add]
    simp only [inner_add_left, inner_add_right, hpSelfAdj hpRefl_symm (gradVec u z) x]
    ring
  have hde : hpD hPDE hA reflS x =
      1 + hpAv L (fun z => quadForm reflS (gradVec u z)) := by
    change hpAv L (fun z => quadForm reflS (hpX x u z)) = _
    simp only [he]
    rw [hpAv_add (hpCont_add continuous_const
      (hpCont_mul continuous_const (hpCont_inner continuous_const hc.continuous)))
      (hpQuad_const_cont reflS hc),
      hpAv_add continuous_const
        (hpCont_mul continuous_const (hpCont_inner continuous_const hc.continuous)),
      hpAv_const hA.pos, hpAv_mul, hpConst_grad hA.pos _ hu.1]
    ring
  have hb := hpAv_abs (L := L) (hpQuad_const_cont reflS hc)
    (hc.continuous.norm.pow 2)
    (fun z => (hpQuad_bound reflS _).trans (by
      simpa using mul_le_mul_of_nonneg_right hpRefl_norm (sq_nonneg ‖gradVec u z‖)))
  have hg := hpGrad_energy hA hd hδ hu
  rw [hn] at hg
  obtain ⟨hl, hh⟩ := abs_le.mp (hb.trans hg)
  change hpD hPDE hA reflS x ∈ _
  rw [hde]
  constructor <;> nlinarith [sq_nonneg δ]

private lemma hpTaylor_op (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    (hd : ∀ z, matOpNorm (A z - 1) ≤ 1 / 8) (hD : IsD6Invariant A)
    {a : ℝ} (ha : homMatrix hPDE L A = a • (1 : Mat 2))
    {M : Mat 2} (hM : M.IsSymm) (ht : Matrix.trace M = 0)
    (hm : matOpNorm M ≤ 1) {η : ℝ} (hη : |η| ≤ 1 / 8) :
    matOpNorm (homMatrix hPDE L (hpShift A η M) -
      (a • 1 + (hpD hPDE hA reflS (hpE 0) * η) • M)) ≤ 64 * η ^ 2 := by
  have hB := hpShift_data hA hd hM hm hη
  have hs : (homMatrix hPDE L (hpShift A η M) -
      (a • 1 + (hpD hPDE hA reflS (hpE 0) * η) • M)).IsSymm := by
    have h₁ : (homMatrix hPDE L (hpShift A η M)).transpose = _ :=
      hpHom_symm hPDE hB
    have h₂ : M.transpose = M := hM
    change (homMatrix hPDE L (hpShift A η M) -
      (a • 1 + (hpD hPDE hA reflS (hpE 0) * η) • M)).transpose = _
    rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_one, h₁, h₂]
  apply hpOp_of_quad hs (by positivity)
  intro x
  have h := hpExpansion hPDE hA hM hm hB x
  rw [ha, hpD_scalar hPDE hA hd hD hM ht x] at h
  rw [hpQuad_sub, hpQuad_add, hpQuad_smul (hpD hPDE hA reflS (hpE 0) * η)]
  have he : quadForm (homMatrix hPDE L (hpShift A η M)) x -
      (quadForm (a • (1 : Mat 2)) x +
        hpD hPDE hA reflS (hpE 0) * η * quadForm M x) =
      quadForm (homMatrix hPDE L (hpShift A η M)) x -
        quadForm (a • (1 : Mat 2)) x -
        η * (hpD hPDE hA reflS (hpE 0) * quadForm M x) := by ring
  rw [he]
  exact h.trans (by nlinarith [mul_nonneg (sq_nonneg η) (sq_nonneg ‖x‖)])

private lemma hpRad_props (θ : ℝ) :
    (radialMat θ).IsSymm ∧ Matrix.trace (radialMat θ) = 0 ∧
      matOpNorm (radialMat θ) ≤ 1 := by
  let z := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 * Real.cos θ, 1 * Real.sin θ]
  have h : radialMatVec z = radialMat θ := radialMatVec_polar 1 θ (by norm_num)
  have hp := radialMatVec_props z
  rw [h] at hp
  exact ⟨hp.1, hp.2.1, hp.2.2.1⟩

private lemma hpRad_period (θ : ℝ) :
    radialMat (θ + 2 * Real.pi) = radialMat θ := by
  have h : 2 * (θ + 2 * Real.pi) =
      2 * θ + 2 * Real.pi + 2 * Real.pi := by ring
  simp only [radialMat, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma hpRad_cov {Q : Mat 2} (hQ : IsD6Matrix Q) (θ : ℝ) :
    let v : Euc 2 := (Matrix.toEuclideanLin Q)
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, Real.sin θ])
    Q * radialMat θ * Q.transpose = radialMat (Complex.arg ⟨v 0, v 1⟩) := by
  let x : Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, Real.sin θ]
  let v := hpAct Q x
  let w : ℂ := ⟨v 0, v 1⟩
  have hx : ‖x‖ ^ 2 = 1 := by
    rw [hpNorm]
    simpa [x, add_comm] using Real.sin_sq_add_cos_sq θ
  have he : hpAct Q.transpose v = x := by
    unfold v
    rw [← hpAct_mul, (isD6Matrix_orthogonal hQ).1, hpAct_one]
  have hv : ‖v‖ ^ 2 = 1 := by
    have h : ‖hpAct Q.transpose v‖ = ‖v‖ :=
      (isD6Matrix_orthogonal hQ).2.2 v
    rw [he] at h
    rw [← h, hx]
  have hw : w ≠ 0 := by
    intro h
    have h₀ : v 0 = 0 := congrArg Complex.re h
    have h₁ : v 1 = 0 := congrArg Complex.im h
    rw [hpNorm, h₀, h₁] at hv
    norm_num at hv
  have hpolar :
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![‖w‖ * Real.cos w.arg, ‖w‖ * Real.sin w.arg] = v := by
    ext i
    fin_cases i
    · change ‖w‖ * Real.cos w.arg = w.re
      have h := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I w)
      simpa [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using h
    · change ‖w‖ * Real.sin w.arg = w.im
      have h := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I w)
      simpa [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using h
  have hv' := radialMatVec_polar ‖w‖ w.arg (norm_pos_iff.mpr hw)
  rw [hpolar] at hv'
  have hx' : radialMatVec x = radialMat θ := by
    simpa [x] using radialMatVec_polar 1 θ (by norm_num)
  have hc := (radialMatVec_props v).2.2.2 Q hQ
  change Q * radialMatVec (hpAct Q.transpose v) * Q.transpose = radialMatVec v at hc
  rw [he, hx', hv'] at hc
  exact hc

private lemma hpRad_hom_cov (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    (hd : ∀ z, matOpNorm (A z - 1) ≤ 1 / 8) (hD : IsD6Invariant A)
    {η : ℝ} (hη : |η| ≤ 1 / 8)
    {Q : Mat 2} (hQ : IsD6Matrix Q) (θ : ℝ) :
    let v : Euc 2 := (Matrix.toEuclideanLin Q)
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, Real.sin θ])
    Q * homMatrix hPDE L (hpShift A η (radialMat θ)) * Q.transpose =
      homMatrix hPDE L (hpShift A η (radialMat (Complex.arg ⟨v 0, v 1⟩))) := by
  let v : Euc 2 := (Matrix.toEuclideanLin Q)
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, Real.sin θ])
  let α := Complex.arg ⟨v 0, v 1⟩
  have h₁ := hpRad_props θ
  have h₂ := hpRad_props α
  apply hpCov hPDE (hpShift_data hA hd h₁.1 h₁.2.2 hη)
    (hpShift_data hA hd h₂.1 h₂.2.2 hη) hQ
  intro z
  unfold hpShift
  have he : Q * radialMat θ * Q.transpose = radialMat α := hpRad_cov hQ θ
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, he]
  exact congrArg (fun W : Mat 2 => W + η • radialMat α) (hD Q hQ z)

private lemma hpRad_param_smooth :
    IsSmoothParamMat (fun p : Euc 1 => radialMat (p 0)) := by
  have hp : ContDiff ℝ ∞ (fun p : Euc 1 => p 0) := by
    exact (contDiff_pi.mp (EuclideanSpace.equiv (Fin 1) ℝ).contDiff) 0
  intro i j
  fin_cases i <;> fin_cases j <;> simp [radialMat] <;> fun_prop

private lemma hpRad_corrector (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    (hd : ∀ z, matOpNorm (A z - 1) ≤ 1 / 8)
    {η : ℝ} (hη : |η| ≤ 1 / 8) (x : Euc 2) :
    ∃ u : ℝ × Euc 2 → ℝ, ContDiff ℝ ∞ u ∧
      ∀ θ, hpSol L (hpShift A η (radialMat θ)) x (fun z => u (θ, z)) := by
  obtain ⟨φ, hφ, hs⟩ := hPDE.periodic_cell_param_smooth L hA.pos A hA.smooth hA.per
    hA.ell.1 hd 1 (fun p => radialMat (p 0)) hpRad_param_smooth
    (fun p => (hpRad_props _).1) (fun p => (hpRad_props _).2.2) x
  let p := fun θ : ℝ => EuclideanSpace.single (0 : Fin 1) θ
  have hp : ContDiff ℝ ∞ p := by
    have hh : ContDiff ℝ ∞ (fun θ : ℝ => fun _ : Fin 1 => θ) :=
      contDiff_pi.mpr (fun _ => contDiff_id)
    have he : p = fun θ =>
        (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => θ) := by
      funext θ
      ext i
      fin_cases i
      simp [p]
    rw [he]
    exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp hh
  let g := fun w : ℝ × Euc 2 => (η, p w.1, w.2)
  have hg : ContDiff ℝ ∞ g :=
    contDiff_const.prodMk ((hp.comp contDiff_fst).prodMk contDiff_snd)
  have hη' : η ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp hη
    constructor <;> linarith
  have hu : ContDiff ℝ ∞ (φ ∘ g) := by
    rw [← contDiffOn_univ]
    exact hφ.comp hg.contDiffOn (fun w _ =>
      ⟨hη', Set.mem_univ _, Set.mem_univ _⟩)
  refine ⟨φ ∘ g, hu, ?_⟩
  intro θ
  have h := hs η hη' (p θ)
  have he : p θ 0 = θ := by simp [p]
  have hsm : ContDiff ℝ ∞ (fun z => (φ ∘ g) (θ, z)) :=
    hu.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨⟨hsm, h.1⟩, ?_⟩
  have hh := h.2.2
  rw [he] at hh
  exact hh

private noncomputable def hpPartial (f : ℝ × Euc 2 → ℝ) (w : ℝ × Euc 2) : ℝ :=
  fderiv ℝ f w (1, 0)

private lemma hpPartial_smooth {f : ℝ × Euc 2 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (hpPartial f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma hpPartial_deriv {f : ℝ × Euc 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (z : Euc 2) :
    HasDerivAt (fun s => f (s, z)) (hpPartial f (t, z)) t := by
  have h : HasDerivAt (fun s : ℝ => (s, z)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t z)
  exact ((hf.differentiable (by simp) (t, z)).hasFDerivAt).comp_hasDerivAt t h

private lemma hpAverage_deriv (L : ℝ)
    {f : ℝ × Euc 2 → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    HasDerivAt (fun s => hpAv L (fun z => f (s, z)))
      (hpAv L (fun z => hpPartial f (t, z))) t := by
  let μ := volume.restrict (hexCell L)
  let B := Metric.closedBall (0 : Euc 2) (|L| * ‖vHex1‖ + |L| * ‖vHex2‖)
  let S := Metric.closedBall t 1
  have hB : IsCompact B := isCompact_closedBall _ _
  have hS : IsCompact S := isCompact_closedBall _ _
  have hs : S ∈ 𝓝 t := Metric.closedBall_mem_nhds t (by norm_num)
  have hμ : ∀ᵐ z ∂μ, z ∈ B := by
    exact ae_mono (Measure.restrict_mono_set volume (hpCell_bounded L))
      (ae_restrict_mem measurableSet_closedBall)
  have hg := hpPartial_smooth hf
  obtain ⟨C, hC⟩ := (hS.prod hB).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have hc (s : ℝ) : Continuous (fun z => f (s, z)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hc' (s : ℝ) : Continuous (fun z => hpPartial f (s, z)) :=
    hg.continuous.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun _ : Euc 2 => C) μ :=
    hpInt L continuous_const
  have hb : ∀ᵐ z ∂μ, ∀ s ∈ S, ‖hpPartial f (s, z)‖ ≤ C := by
    filter_upwards [hμ] with z hz
    intro s hsz
    exact hC (s, z) ⟨hsz, hz⟩
  have hd : ∀ᵐ z ∂μ, ∀ s ∈ S,
      HasDerivAt (fun r => f (r, z)) (hpPartial f (s, z)) s :=
    Eventually.of_forall (fun z s _ => hpPartial_deriv hf s z)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun s z => f (s, z))
    (F' := fun s z => hpPartial f (s, z))
    (bound := fun _ => C) hs
    (Eventually.of_forall (fun s => (hc s).aestronglyMeasurable))
    (hpInt L (hc t)) (hc' t).aestronglyMeasurable hb hi hd
  exact h.2.const_mul (volume (hexCell L)).toReal⁻¹

private lemma hpSmooth_average {L : ℝ} (hL : 0 < L)
    {f : ℝ × Euc 2 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun t => hpAv L (fun z => f (t, z))) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr
      (fun t => (hpAverage_deriv L hf t).continuousAt)
  | succ n ih =>
    have hd : Differentiable ℝ (fun t => hpAv L (fun z => f (t, z))) :=
      fun t => (hpAverage_deriv L hf t).differentiableAt
    have he : deriv (fun t => hpAv L (fun z => f (t, z))) =
        fun t => hpAv L (fun z => hpPartial f (t, z)) :=
      funext (fun t => (hpAverage_deriv L hf t).deriv)
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨hd, ?_⟩
    rw [he]
    first
    | exact ih (hpPartial_smooth hf)
    | exact ⟨by simp, ih (hpPartial_smooth hf)⟩

private lemma hpRad_hom_smooth (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    (hd : ∀ z, matOpNorm (A z - 1) ≤ 1 / 8)
    {η : ℝ} (hη : |η| ≤ 1 / 8) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun θ => homMatrix hPDE L (hpShift A η (radialMat θ)) i j) := by
  obtain ⟨u, hu, hsol⟩ := hpRad_corrector hPDE hA hd hη (hpE j)
  let X := fun w : ℝ × Euc 2 => hpX (hpE j) (fun z => u (w.1, z)) w.2
  have hX : ContDiff ℝ ∞ X := by
    have hg : ContDiff ℝ ∞
        (fun w : ℝ × Euc 2 => gradVec (fun z => u (w.1, z)) w.2) := by
      apply hpCD_vec
      intro k
      have he :
          (fun w : ℝ × Euc 2 => gradVec (fun z => u (w.1, z)) w.2 k) =
          (fun w => fderiv ℝ u w (0, hpE k)) := by
        funext w
        have hc : HasFDerivAt (fun _ : Euc 2 => w.1)
            (0 : Euc 2 →L[ℝ] ℝ) w.2 := hasFDerivAt_const ..
        have hd' := ((hu.differentiable (by simp) w).hasFDerivAt).comp w.2
          (hc.prodMk (hasFDerivAt_id (𝕜 := ℝ) w.2))
        change fderiv ℝ (fun z => u (w.1, z)) w.2 (hpE k) = _
        rw [show fderiv ℝ (fun z => u (w.1, z)) w.2 = _ from hd'.fderiv]
        simp
      rw [he]
      exact (hu.fderiv_right (by simp)).clm_apply contDiff_const
    exact contDiff_const.add hg
  let f := fun w : ℝ × Euc 2 => hpAct (hpShift A η (radialMat w.1) w.2) (X w) i
  have hf : ContDiff ℝ ∞ f := by
    have hm (k : Fin 2) :
        ContDiff ℝ ∞ (fun w : ℝ × Euc 2 => hpShift A η (radialMat w.1) w.2 i k) := by
      have hr : ContDiff ℝ ∞ (fun w : ℝ × Euc 2 => radialMat w.1 i k) := by
        fin_cases i <;> fin_cases k <;> simp [radialMat] <;> fun_prop
      exact ((hA.smooth i k).comp contDiff_snd).add (contDiff_const.mul hr)
    unfold f
    simp only [hpAct_apply]
    exact ((hm 0).mul (hpCD_coord hX 0)).add ((hm 1).mul (hpCD_coord hX 1))
  have he : (fun θ => homMatrix hPDE L (hpShift A η (radialMat θ)) i j) =
      (fun θ => hpAv L (fun z => f (θ, z))) := by
    funext θ
    have hr := hpRad_props θ
    have hB := hpShift_data hA hd hr.1 hr.2.2 hη
    have hh := hpMean_coord hPDE hB (hsol θ) i
    simp only [hpCoord] at hh
    have he' (M : Mat 2) : hpAct M (hpE j) i = M i j := by
      fin_cases j <;> simp [hpAct_apply, hpE]
    rw [he'] at hh
    exact hh.symm
  rw [he]
  exact hpSmooth_average hA.pos hf

private lemma hpRad_chord (s t : ℝ) :
    radialMat s = radialMat t +
      (2 * Real.sin (s - t)) • radialMat ((s + t) / 2 + Real.pi / 4) := by
  have h₁ : 2 * s = (s + t) + (s - t) := by ring
  have h₂ : 2 * t = (s + t) - (s - t) := by ring
  have h₃ : 2 * ((s + t) / 2 + Real.pi / 4) = (s + t) + Real.pi / 2 := by ring
  ext i j
  simp only [radialMat, h₁, h₂, h₃]
  simp only [Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma hpRad_mid (s t : ℝ) :
    radialMat ((s + t) / 2 + Real.pi / 4) =
      (-Real.sin (s - t)) • radialMat t +
      Real.cos (s - t) • radialMat (t + Real.pi / 4) := by
  have h₁ : 2 * ((s + t) / 2 + Real.pi / 4) =
      (s - t) + (2 * t + Real.pi / 2) := by ring
  have h₂ : 2 * (t + Real.pi / 4) = 2 * t + Real.pi / 2 := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [radialMat, h₁, h₂, Real.cos_add, Real.sin_add] <;> ring

private def hpWave (r : ℝ → ℝ) (K : ℝ) : Prop :=
  (∀ s, |r s| ≤ K) ∧
  ∀ t, ∃ p : ℝ, ∀ s,
    |r s - r t - Real.sin (2 * (s - t)) * p| ≤ K * (s - t) ^ 2

private lemma hpWave_mono {r : ℝ → ℝ} {K K' : ℝ}
    (h : hpWave r K) (hle : K ≤ K') :
    hpWave r K' := by
  refine ⟨fun s => (h.1 s).trans hle, ?_⟩
  intro t
  obtain ⟨p, hp⟩ := h.2 t
  exact ⟨p, fun s => (hp s).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))⟩

private lemma hpWave_polarize {f g h r : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hf : hpWave f K) (hg : hpWave g K) (hh : hpWave h K)
    (he : ∀ s, 2 * r s = f s - g s - h s) :
    hpWave r (2 * K) := by
  constructor
  · intro s
    obtain ⟨hf₁, hf₂⟩ := abs_le.mp (hf.1 s)
    obtain ⟨hg₁, hg₂⟩ := abs_le.mp (hg.1 s)
    obtain ⟨hh₁, hh₂⟩ := abs_le.mp (hh.1 s)
    exact abs_le.mpr ⟨by linarith [he s], by linarith [he s]⟩
  · intro t
    obtain ⟨a, ha⟩ := hf.2 t
    obtain ⟨b, hb⟩ := hg.2 t
    obtain ⟨c, hc⟩ := hh.2 t
    refine ⟨(a - b - c) / 2, ?_⟩
    intro s
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp (ha s)
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp (hb s)
    obtain ⟨hc₁, hc₂⟩ := abs_le.mp (hc s)
    have hk := mul_nonneg hK (sq_nonneg (s - t))
    apply abs_le.mpr
    constructor <;> linarith [he s, he t]

private lemma hpSlope {f : ℝ → ℝ} {t a : ℝ} (hf : HasDerivAt f a t) :
    Tendsto (fun s => (f s - f t) / (s - t)) (𝓝[≠] t) (𝓝 a) := by
  rw [hasDerivAt_iff_tendsto_slope] at hf
  apply hf.congr'
  filter_upwards with s
  rw [slope_def_field]

private lemma hpSin_slope (t : ℝ) :
    Tendsto (fun s => Real.sin (2 * (s - t)) / (s - t))
      (𝓝[≠] t) (𝓝 2) := by
  have h : HasDerivAt (fun s => Real.sin (2 * (s - t))) 2 t := by
    simpa using (((hasDerivAt_id' t).sub_const t).const_mul (2 : ℝ)).sin
  simpa using hpSlope h

private lemma hpWave_first {r : ℝ → ℝ} {K p t : ℝ}
    (hr : DifferentiableAt ℝ r t)
    (hp : ∀ s, |r s - r t - Real.sin (2 * (s - t)) * p| ≤ K * (s - t) ^ 2) :
    deriv r t = 2 * p := by
  have h₁ := hpSlope hr.hasDerivAt
  have h₂ := (hpSin_slope t).mul_const p
  have h₃ : Tendsto (fun s : ℝ => K * |s - t|) (𝓝[≠] t) (𝓝 0) := by
    have h : Continuous (fun s : ℝ => K * |s - t|) := by fun_prop
    simpa using (h.tendsto t).mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))
  have hle : |deriv r t - 2 * p| ≤ 0 := by
    apply le_of_tendsto_of_tendsto (h₁.sub h₂).abs h₃
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - t ≠ 0 := sub_ne_zero.mpr hs
    change |(r s - r t) / (s - t) -
      Real.sin (2 * (s - t)) / (s - t) * p| ≤ K * |s - t|
    rw [show (r s - r t) / (s - t) -
        Real.sin (2 * (s - t)) / (s - t) * p =
        (r s - r t - Real.sin (2 * (s - t)) * p) / (s - t) by ring,
      abs_div, div_le_iff₀ (abs_pos.mpr hne), mul_assoc, ← sq, sq_abs]
    exact hp s
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

private lemma hpWave_derivs {r : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (h : hpWave r K) (hr : ContDiff ℝ ∞ r) (t : ℝ) :
    |r t| + |deriv r t| + |deriv (deriv r) t| ≤ 10 * K := by
  have hd := hr.differentiable (by simp)
  have hw (a b : ℝ) :
      |r b - r a - Real.sin (2 * (b - a)) * (deriv r a / 2)| ≤ K * (b - a) ^ 2 := by
    obtain ⟨p, hp⟩ := h.2 a
    rw [hpWave_first (hd a) hp, show 2 * p / 2 = p by ring]
    exact hp b
  have hd₁ : |deriv r t| ≤ 6 * K := by
    have hh := hw t (t + Real.pi / 4)
    rw [show t + Real.pi / 4 - t = Real.pi / 4 by ring,
      show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two,
      one_mul] at hh
    have hπ : (Real.pi / 4) ^ 2 ≤ 1 := by
      nlinarith [Real.pi_pos, Real.pi_lt_four]
    have hb := mul_le_mul_of_nonneg_left hπ hK
    obtain ⟨h₁, h₂⟩ := abs_le.mp hh
    obtain ⟨h₃, h₄⟩ := abs_le.mp (h.1 t)
    obtain ⟨h₅, h₆⟩ := abs_le.mp (h.1 (t + Real.pi / 4))
    apply abs_le.mpr
    constructor <;> linarith
  have hdiff (s : ℝ) :
      |Real.sin (2 * (s - t)) * (deriv r s - deriv r t)| ≤
        4 * K * (s - t) ^ 2 := by
    have h₁ := hw t s
    have h₂ := hw s t
    rw [show 2 * (t - s) = -(2 * (s - t)) by ring, Real.sin_neg,
      show (t - s) ^ 2 = (s - t) ^ 2 by ring] at h₂
    obtain ⟨ha, hb⟩ := abs_le.mp h₁
    obtain ⟨hc, hd'⟩ := abs_le.mp h₂
    apply abs_le.mpr
    constructor <;> linarith
  have hdd : DifferentiableAt ℝ (deriv r) t :=
    (contDiff_infty_iff_deriv.mp hr).2.differentiable (by simp) t
  have hlim := (hpSin_slope t).mul (hpSlope hdd.hasDerivAt)
  have hd₂ : |2 * deriv (deriv r) t| ≤ 4 * K := by
    apply le_of_tendsto hlim.abs
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - t ≠ 0 := sub_ne_zero.mpr hs
    change |Real.sin (2 * (s - t)) / (s - t) *
      ((deriv r s - deriv r t) / (s - t))| ≤ 4 * K
    rw [div_mul_div_comm, ← sq (s - t), abs_div,
      abs_of_nonneg (sq_nonneg (s - t)), div_le_iff₀ (sq_pos_of_ne_zero hne)]
    exact hdiff s
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hd₂
  linarith [h.1 t]

private noncomputable def hpRem (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A) (a η θ : ℝ) : Mat 2 :=
  homMatrix hPDE L (hpShift A η (radialMat θ)) -
    (a • 1 + (hpD hPDE hA reflS (hpE 0) * η) • radialMat θ)

private lemma hpRem_symm (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    (hd : ∀ z, matOpNorm (A z - 1) ≤ 1 / 8)
    (a : ℝ) {η : ℝ} (hη : |η| ≤ 1 / 8) (s : ℝ) :
    (hpRem hPDE hA a η s).IsSymm := by
  have hm := hpRad_props s
  have hh : (homMatrix hPDE L (hpShift A η (radialMat s))).transpose =
      homMatrix hPDE L (hpShift A η (radialMat s)) :=
    hpHom_symm hPDE (hpShift_data hA hd hm.1 hm.2.2 hη)
  have hr : (radialMat s).transpose = radialMat s := hm.1
  change (hpRem hPDE hA a η s).transpose = hpRem hPDE hA a η s
  unfold hpRem
  rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_one, hh, hr]

private lemma hpRem_wave (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    (hd : ∀ z, matOpNorm (A z - 1) ≤ 1 / 8)
    (hD : IsD6Invariant A) {a : ℝ} (ha : homMatrix hPDE L A = a • (1 : Mat 2))
    {η : ℝ} (hη : |η| ≤ 1 / 8) (x : Euc 2) :
    hpWave (fun s => quadForm (hpRem hPDE hA a η s) x)
      (64 * η ^ 2 * ‖x‖ ^ 2) := by
  let B := fun s => hpShift A η (radialMat s)
  let c := hpD hPDE hA reflS (hpE 0)
  let F := fun s => quadForm (homMatrix hPDE L (B s)) x
  let F₀ := quadForm (homMatrix hPDE L A) x
  let r := fun s => quadForm (hpRem hPDE hA a η s) x
  have hB (s : ℝ) : hpData L (B s) :=
    hpShift_data hA hd (hpRad_props s).1 (hpRad_props s).2.2 hη
  have he (s : ℝ) :
      r s = F s - F₀ - η * (c * quadForm (radialMat s) x) := by
    unfold r hpRem F F₀ B c
    rw [hpQuad_sub, hpQuad_add, hpQuad_smul (hpD hPDE hA reflS (hpE 0) * η), ha]
    ring
  have hbase (s : ℝ) : |r s| ≤ 8 * η ^ 2 * ‖x‖ ^ 2 := by
    have hm := hpRad_props s
    have h := hpExpansion hPDE hA hm.1 hm.2.2 (t := η) (hB s) x
    rw [hpD_scalar hPDE hA hd hD hm.1 hm.2.1 x] at h
    rw [he]
    exact h
  change hpWave r _
  constructor
  · intro s
    exact (hbase s).trans (by
      nlinarith [mul_nonneg (sq_nonneg η) (sq_nonneg ‖x‖)])
  · intro t
    let D := fun M => hpD hPDE (hB t) M x
    let P := radialMat (t + Real.pi / 4)
    let p := η * (D P - c * quadForm P x)
    have hback : |η * (D (radialMat t) - c * quadForm (radialMat t) x)| ≤
        16 * η ^ 2 * ‖x‖ ^ 2 := by
      have hcancel : hpShift (B t) (-η) (radialMat t) = A := by
        funext z
        simp [hpShift, B, neg_smul]
      have hA' : hpData L (hpShift (B t) (-η) (radialMat t)) := by
        rw [hcancel]
        exact hA
      have hm := hpRad_props t
      have h := hpExpansion hPDE (hB t) hm.1 hm.2.2 hA' x
      rw [hcancel, neg_sq] at h
      change |F₀ - F t - -η * D (radialMat t)| ≤ 8 * η ^ 2 * ‖x‖ ^ 2 at h
      have h' := hbase t
      rw [he] at h'
      obtain ⟨h₁, h₂⟩ := abs_le.mp h
      obtain ⟨h₃, h₄⟩ := abs_le.mp h'
      apply abs_le.mpr
      constructor <;> linarith
    refine ⟨p, ?_⟩
    intro s
    let m := (s + t) / 2 + Real.pi / 4
    have hshift : hpShift (B t) (η * (2 * Real.sin (s - t))) (radialMat m) =
        B s := by
      funext z
      unfold B hpShift m
      rw [hpRad_chord s t, smul_add, smul_smul, add_assoc]
    have hB' : hpData L
        (hpShift (B t) (η * (2 * Real.sin (s - t))) (radialMat m)) := by
      rw [hshift]
      exact hB s
    have hm := hpRad_props m
    have hstep := hpExpansion hPDE (hB t) hm.1 hm.2.2 hB' x
    rw [hshift] at hstep
    have hdmid : D (radialMat m) =
        -Real.sin (s - t) * D (radialMat t) + Real.cos (s - t) * D P := by
      unfold D m P
      rw [hpRad_mid, hpD_linear]
    change |F s - F t - η * (2 * Real.sin (s - t)) * D (radialMat m)| ≤
      8 * (η * (2 * Real.sin (s - t))) ^ 2 * ‖x‖ ^ 2 at hstep
    rw [hdmid] at hstep
    have hq : quadForm (radialMat s) x =
        quadForm (radialMat t) x + 2 * Real.sin (s - t) *
          (-Real.sin (s - t) * quadForm (radialMat t) x +
            Real.cos (s - t) * quadForm P x) := by
      unfold P
      rw [hpRad_chord s t, hpQuad_add, hpQuad_smul,
        hpRad_mid, hpQuad_add, hpQuad_smul, hpQuad_smul]
    have hsin : Real.sin (s - t) ^ 2 ≤ (s - t) ^ 2 := by
      have h : |Real.sin (s - t)| ≤ |s - t| := Real.abs_sin_le_abs
      have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa only [sq_abs] using h'
    have hk : 0 ≤ 64 * η ^ 2 * ‖x‖ ^ 2 := by positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left hsin hk)
    rw [he s, he t, hq, Real.sin_two_mul]
    unfold p
    obtain ⟨hs₁, hs₂⟩ := abs_le.mp hstep
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp hback
    have hb₁' := mul_le_mul_of_nonneg_left hb₁ (sq_nonneg (Real.sin (s - t)))
    have hb₂' := mul_le_mul_of_nonneg_left hb₂ (sq_nonneg (Real.sin (s - t)))
    apply abs_le.mpr
    constructor <;> linarith only [hs₁, hs₂, hb₁', hb₂']

private lemma hpEntry_polar {M : Mat 2} (hM : M.IsSymm) (i j : Fin 2) :
    2 * M i j = quadForm M (hpE i + hpE j) -
      quadForm M (hpE i) - quadForm M (hpE j) := by
  have he : inner ℝ (hpAct M (hpE j)) (hpE i) = M i j := by
    rw [hpCoord]
    fin_cases j <;> simp [hpAct_apply, hpE]
  rw [hpQuad, hpQuad, hpQuad, hpAct_add]
  simp only [inner_add_left, inner_add_right, hpSelfAdj hM (hpE i) (hpE j), he]
  ring

private lemma hpRem_entry_wave (hPDE : ClassicalEllipticPDE)
    {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A)
    (hd : ∀ z, matOpNorm (A z - 1) ≤ 1 / 8)
    (hD : IsD6Invariant A) {a : ℝ} (ha : homMatrix hPDE L A = a • (1 : Mat 2))
    {η : ℝ} (hη : |η| ≤ 1 / 8) (i j : Fin 2) :
    hpWave (fun s => hpRem hPDE hA a η s i j) (2 * (256 * η ^ 2)) := by
  have hw (x : Euc 2) (hx : ‖x‖ ≤ 2) :
      hpWave (fun s => quadForm (hpRem hPDE hA a η s) x) (256 * η ^ 2) := by
    apply hpWave_mono (hpRem_wave hPDE hA hd hD ha hη x)
    have hsq : ‖x‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg x]
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg η)]
  have hij : ‖hpE i + hpE j‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [hpEnorm, hpEnorm]
    norm_num
  exact hpWave_polarize (by positivity)
    (hw (hpE i + hpE j) hij)
    (hw (hpE i) (by rw [hpEnorm]; norm_num))
    (hw (hpE j) (by rw [hpEnorm]; norm_num))
    (fun s => hpEntry_polar (hpRem_symm hPDE hA hd a hη s) i j)

private lemma hpAngular_estimate (hPDE : ClassicalEllipticPDE) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {L : ℝ} {A : Euc 2 → Mat 2} (hA : hpData L A),
      (∀ z, matOpNorm (A z - 1) ≤ 1 / 8) →
      IsD6Invariant A →
      ∀ a : ℝ, homMatrix hPDE L A = a • (1 : Mat 2) →
      ∀ η : ℝ, |η| ≤ 1 / 8 →
      (∀ i j : Fin 2, ContDiff ℝ ∞
        (fun θ => homMatrix hPDE L (hpShift A η (radialMat θ)) i j)) →
      ∀ θ : ℝ, ∀ i j : Fin 2,
        let R : ℝ → ℝ := fun s =>
          (homMatrix hPDE L (hpShift A η (radialMat s)) -
            (a • 1 + (hpD hPDE hA reflS (hpE 0) * η) • radialMat s)) i j
        |R θ| + |deriv R θ| + |deriv (deriv R) θ| ≤ C * η ^ 2 := by
  refine ⟨5120, by norm_num, ?_⟩
  intro L A hA hd hD a ha η hη hsm θ i j
  have hr : ContDiff ℝ ∞ (fun s => hpRem hPDE hA a η s i j) := by
    have hm : ContDiff ℝ ∞ (fun s => radialMat s i j) := by
      fin_cases i <;> fin_cases j <;> simp [radialMat] <;> fun_prop
    simp only [hpRem, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hsm i j).sub (contDiff_const.add (contDiff_const.mul hm))
  have h := hpWave_derivs (by positivity)
    (hpRem_entry_wave hPDE hA hd hD ha hη i j) hr θ
  rw [show 10 * (2 * (256 * η ^ 2)) = 5120 * η ^ 2 by ring] at h
  exact h

theorem hom_perturbation_D6 (hPDE : ClassicalEllipticPDE) :
    ∃ C_hom : ℝ, 0 < C_hom ∧
    ∀ (L : ℝ), 0 < L →
    ∀ (A₀ : Euc 2 → Mat 2),
      IsSmoothMat A₀ → IsHexPeriodic L A₀ → IsD6Invariant A₀ →
      (∀ z, (A₀ z).IsSymm) →
      ∀ (δ₀ : ℝ), 0 ≤ δ₀ → δ₀ ≤ 1 / 8 → (∀ z, matOpNorm (A₀ z - 1) ≤ δ₀) →
      ∃ (a₀ c₁ : ℝ),
        a₀ ∈ Set.Icc (1 - δ₀) (1 + δ₀) ∧
        c₁ ∈ Set.Icc (1 - 4 * δ₀ ^ 2) (1 + 4 * δ₀ ^ 2) ∧
        homMatrix hPDE L A₀ = a₀ • (1 : Mat 2) ∧
        (∀ (M : Mat 2), M.IsSymm → Matrix.trace M = 0 → matOpNorm M ≤ 1 →
          ∀ (η : ℝ), |η| ≤ 1 / 8 →
            matOpNorm (homMatrix hPDE L (fun z => A₀ z + η • M) - (a₀ • 1 + (c₁ * η) • M)) ≤
              64 * η ^ 2) ∧
        (∀ (η : ℝ), |η| ≤ 1 / 8 →
          let Abar : ℝ → Mat 2 := fun θ => homMatrix hPDE L (fun z => A₀ z + η • radialMat θ)
          (∀ i j : Fin 2, ContDiff ℝ ∞ (fun θ => Abar θ i j)) ∧
          (∀ θ, (Abar θ).IsSymm) ∧
          (∀ θ, Abar (θ + 2 * Real.pi) = Abar θ) ∧
          (∀ Q : Mat 2, IsD6Matrix Q → ∀ θ : ℝ,
            let v : Euc 2 := (Matrix.toEuclideanLin Q)
              ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, Real.sin θ])
            Q * Abar θ * Q.transpose = Abar (Complex.arg ⟨v 0, v 1⟩)) ∧
          (∀ θ : ℝ, ∀ i j : Fin 2,
            let R : ℝ → ℝ := fun s => (Abar s - (a₀ • 1 + (c₁ * η) • radialMat s)) i j
            |R θ| + |deriv R θ| + |deriv (deriv R) θ| ≤ C_hom * η ^ 2)) := by
  obtain ⟨C, hC, hangular⟩ := hpAngular_estimate hPDE
  refine ⟨C, hC, ?_⟩
  intro L hL A₀ hsm hp hD hs δ₀ hδ₀ hδ hd
  have hd' : ∀ z, matOpNorm (A₀ z - 1) ≤ 1 / 8 := fun z => (hd z).trans hδ
  let hA : hpData L A₀ :=
    ⟨hL, hsm, hp, hpEll_weak hs hd (by linarith)⟩
  obtain ⟨a, ha, he⟩ := hpIso hPDE hA hD hδ hd
  refine ⟨a, hpD hPDE hA reflS (hpE 0), ha, hpC_bound hPDE hA hd hδ, he, ?_, ?_⟩
  · intro M hM ht hm η hη
    exact hpTaylor_op hPDE hA hd' hD he hM ht hm hη
  · intro η hη
    have hsmooth := hpRad_hom_smooth hPDE hA hd' hη
    refine ⟨hsmooth, ?_, ?_, ?_, hangular hA hd' hD a he η hη hsmooth⟩
    · intro θ
      have hr := hpRad_props θ
      exact hpHom_symm hPDE (hpShift_data hA hd' hr.1 hr.2.2 hη)
    · intro θ
      simp only [hpRad_period]
    · intro Q hQ θ
      exact hpRad_hom_cov hPDE hA hd' hD hη hQ θ

theorem hom_isotropic_scale_diff (hPDE : ClassicalEllipticPDE)
    {L₁ L₂ : ℕ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hdvd : L₁ ∣ L₂)
    {A₁ A₂ : Euc 2 → Mat 2}
    (hA₁_s : IsSmoothMat A₁) (hA₁_p : IsHexPeriodic (L₁ : ℝ) A₁)
    (hA₁_sym : ∀ z, (A₁ z).IsSymm) (hA₁_d : ∀ z, matOpNorm (A₁ z - 1) ≤ 1 / 8)
    (hA₂_s : IsSmoothMat A₂) (hA₂_p : IsHexPeriodic (L₂ : ℝ) A₂)
    (hA₂_sym : ∀ z, (A₂ z).IsSymm) (hA₂_d : ∀ z, matOpNorm (A₂ z - 1) ≤ 1 / 8)
    {a₁ a₂ η : ℝ}
    (hHom₁ : homMatrix hPDE (L₁ : ℝ) A₁ = a₁ • (1 : Mat 2))
    (hHom₂ : homMatrix hPDE (L₂ : ℝ) A₂ = a₂ • (1 : Mat 2))
    (hdiff : ∀ z : Euc 2, matOpNorm (A₂ z - A₁ z) ≤ η) :
    |a₂ - a₁| ≤ 2 * η := by
  have h₁ : 0 < (L₁ : ℝ) := by exact_mod_cast hL₁
  have h₂ : 0 < (L₂ : ℝ) := by exact_mod_cast hL₂
  let hA : hpData (L₁ : ℝ) A₁ :=
    ⟨h₁, hA₁_s, hA₁_p, hpEll_weak hA₁_sym hA₁_d (by norm_num)⟩
  let hA' : hpData (L₂ : ℝ) A₁ :=
    ⟨h₂, hA₁_s, hpPeriodic_dvd hA₁_p hdvd, hA.ell⟩
  let hB : hpData (L₂ : ℝ) A₂ :=
    ⟨h₂, hA₂_s, hA₂_p, hpEll_weak hA₂_sym hA₂_d (by norm_num)⟩
  have hη : 0 ≤ η := le_trans (norm_nonneg _) (hdiff 0)
  have hq (z x : Euc 2) :
      |quadForm (A₂ z) x - quadForm (A₁ z) x| ≤ η * ‖x‖ ^ 2 := by
    rw [← hpQuad_sub]
    exact (hpQuad_bound _ _).trans
      (mul_le_mul_of_nonneg_right (hdiff z) (sq_nonneg _))
  have h12 := hpCompare hPDE hA' hB hA₁_d hη
    (fun z x => (abs_le.mp (hq z x)).2) (hpE 0)
  have h21 := hpCompare hPDE hB hA' hA₂_d hη
    (fun z x => by linarith [(abs_le.mp (hq z x)).1]) (hpE 0)
  have he := hpHom_scale hPDE hdvd hA h₂
  rw [he, hHom₁, hHom₂, hpQuad_scalar, hpQuad_scalar, hpEnorm] at h12 h21
  norm_num at h12 h21
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end AlmostPeriodicLipschitzFailure
