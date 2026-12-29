module
-- Copyright (C) the author 2026--now. See LICENSE.

public import AlmostPeriodicLipschitzFailure.Defs.Basic
public import AlmostPeriodicLipschitzFailure.Proofs.IBPAndPoincare
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

open scoped ContDiff RealInnerProductSpace
open Filter MeasureTheory Set Topology

namespace AlmostPeriodicLipschitzFailure

/-!
# Classical Elliptic Weak Maximum Principle and Dirichlet Solution Properties

All theorems in this module are proved directly from Mathlib + `IBPAndPoincare`:
1. `divVec_perpGrad_eq_zero` and `norm_perpGrad_eq_norm_gradVec`.
2. Classical weak elliptic maximum principle on bounded open sets `Ω ⊆ ℝ²`.
3. Uniqueness, Dirichlet energy minimality, and `-S`-oddness of smooth Dirichlet solutions.
-/

/-! ### Elementary `Euc 2` and Matrix Helpers -/

private noncomputable def euc2Proj (i : Fin 2) : Euc 2 →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma euc2Proj_apply (i : Fin 2) (y : Euc 2) : euc2Proj i y = y i := rfl

private lemma euc2_single_apply (i j : Fin 2) (a : ℝ) :
    (EuclideanSpace.single i a) j = if j = i then a else 0 := by
  fin_cases i <;> fin_cases j <;>
    first
    | (simp [Pi.single_apply]; done)
    | (simp [EuclideanSpace.single, Pi.single_apply]; done)
    | (change Pi.single _ a _ = _; simp [Pi.single_apply]; done)
    | rfl

private lemma euc2_eq_basis (x : Euc 2) :
    x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [euc2_single_apply]

private lemma euc2_norm_sq (ξ : Euc 2) :
    ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_two]

private lemma euc2_inner_eq (a b : Euc 2) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply]
  ring

private lemma toEuclideanLin_apply_coord (M : Mat 2) (x : Euc 2) (i : Fin 2) :
    (Matrix.toEuclideanLin M x) i = ∑ j : Fin 2, M i j * x j := by
  have hlin : Matrix.toEuclideanLin M =
      Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis M := rfl
  have hcol : ∀ j : Fin 2,
      Matrix.toEuclideanLin M (EuclideanSpace.single j (1 : ℝ)) =
        M 0 j • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        M 1 j • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    intro j
    have hj : EuclideanSpace.single j (1 : ℝ) = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j := by
      simp [EuclideanSpace.basisFun_apply]
    rw [hj, hlin, Matrix.toLin_self, Fin.sum_univ_two]
    simp [EuclideanSpace.basisFun_apply]
  conv_lhs => rw [euc2_eq_basis x]
  rw [map_add, map_smul, map_smul, hcol 0, hcol 1]
  fin_cases i <;> simp [Fin.sum_univ_two, euc2_single_apply] <;> ring

private lemma quadForm_add_of_isSymm {M : Mat 2} (hM : M.IsSymm) (ξ η : Euc 2) :
    quadForm M (ξ + η) =
      quadForm M ξ + 2 * inner ℝ ((Matrix.toEuclideanLin M) ξ) η + quadForm M η := by
  unfold quadForm
  rw [euc2_inner_eq, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord]
  simp only [Fin.sum_univ_two, PiLp.add_apply]
  have hsymm : M 1 0 = M 0 1 := hM.apply 0 1
  rw [hsymm]
  ring

/-! ### Partial Derivative and Divergence Expansion Helpers -/

private lemma hasFDerivAt_partial {f : Euc 2 → ℝ} {x : Euc 2}
    (hf : ContDiffAt ℝ 2 f x) (v : Euc 2) :
    HasFDerivAt (fun z => fderiv ℝ f z v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    hf.fderiv_right (by simp [one_add_one_eq_two])
  have hf' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    (hf1.differentiableAt (by simp)).hasFDerivAt
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hf'

private lemma fderiv_partial_eq {f : Euc 2 → ℝ} {x : Euc 2}
    (hf : ContDiffAt ℝ 2 f x) (v w : Euc 2) :
    fderiv ℝ (fun z => fderiv ℝ f z v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
  simpa [Function.comp_def] using
    congr_arg (fun L => L w) (hasFDerivAt_partial hf v).fderiv

/-- `div (∇^⊥ ψ) = 0` for every `C²` scalar function `ψ : ℝ² → ℝ`. -/
theorem divVec_perpGrad_eq_zero {ψ : Euc 2 → ℝ} (hψ : ContDiff ℝ 2 ψ) (y : Euc 2) :
    divVec (perpGrad ψ) y = 0 := by
  unfold divVec
  rw [Fin.sum_univ_two]
  have h0 : (fun z : Euc 2 => perpGrad ψ z 0) =
      -(fun z : Euc 2 => fderiv ℝ ψ z (EuclideanSpace.single 1 1)) := by
    funext z; simp [perpGrad]
  have h1 : (fun z : Euc 2 => perpGrad ψ z 1) =
      (fun z : Euc 2 => fderiv ℝ ψ z (EuclideanSpace.single 0 1)) := by
    funext z; simp [perpGrad]
  rw [h0, h1, fderiv_neg]
  have hneg : (-(fderiv ℝ (fun z => fderiv ℝ ψ z (EuclideanSpace.single 1 1)) y))
      (EuclideanSpace.single 0 1) =
      -(fderiv ℝ (fun z => fderiv ℝ ψ z (EuclideanSpace.single 1 1)) y
        (EuclideanSpace.single 0 1)) := by simp
  rw [hneg, fderiv_partial_eq hψ.contDiffAt, fderiv_partial_eq hψ.contDiffAt]
  have hsymm := (hψ.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  linarith

/-- `‖∇^⊥ ψ y‖ = ‖∇ψ y‖` pointwise on `ℝ²`. -/
theorem norm_perpGrad_eq_norm_gradVec (ψ : Euc 2 → ℝ) (y : Euc 2) :
    ‖perpGrad ψ y‖ = ‖gradVec ψ y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_two, perpGrad, gradVec, add_comm]

/-! ### Classical Weak Elliptic Maximum Principle -/

private lemma divVec_fluxVec_eq {A : Euc 2 → Mat 2} (hA : IsSmoothMat A)
    {v : Euc 2 → ℝ} {x : Euc 2} (hv : ContDiffAt ℝ 2 v x) :
    divVec (fluxVec A v) x =
      (∑ i : Fin 2, ∑ j : Fin 2,
        A x i j * fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      (∑ i : Fin 2, ∑ j : Fin 2,
        fderiv ℝ (fun z => A z i j) x (EuclideanSpace.single i 1) *
          fderiv ℝ v x (EuclideanSpace.single j 1)) := by
  unfold divVec
  have hterm : ∀ i : Fin 2,
      fderiv ℝ (fun z => fluxVec A v z i) x (EuclideanSpace.single i 1) =
        (∑ j : Fin 2,
          A x i j * fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ j : Fin 2,
          fderiv ℝ (fun z => A z i j) x (EuclideanSpace.single i 1) *
            fderiv ℝ v x (EuclideanSpace.single j 1)) := by
    intro i
    have hfun : (fun z : Euc 2 => fluxVec A v z i) =
        (fun z : Euc 2 =>
          A z i 0 * fderiv ℝ v z (EuclideanSpace.single 0 1) +
          A z i 1 * fderiv ℝ v z (EuclideanSpace.single 1 1)) := by
      funext z
      rw [fluxVec, toEuclideanLin_apply_coord, Fin.sum_univ_two]
      simp [gradVec]
    have hA0 : HasFDerivAt (fun z => A z i 0) (fderiv ℝ (fun z => A z i 0) x) x :=
      ((hA i 0).differentiable (by first | simp | exact WithTop.coe_le_coe.mpr le_top) x).hasFDerivAt
    have hA1 : HasFDerivAt (fun z => A z i 1) (fderiv ℝ (fun z => A z i 1) x) x :=
      ((hA i 1).differentiable (by first | simp | exact WithTop.coe_le_coe.mpr le_top) x).hasFDerivAt
    have hv0 := hasFDerivAt_partial hv (EuclideanSpace.single 0 1)
    have hv1 := hasFDerivAt_partial hv (EuclideanSpace.single 1 1)
    have hsum : HasFDerivAt
        (fun z : Euc 2 =>
          A z i 0 * fderiv ℝ v z (EuclideanSpace.single 0 1) +
          A z i 1 * fderiv ℝ v z (EuclideanSpace.single 1 1)) _ x :=
      (hA0.mul hv0).add (hA1.mul hv1)
    rw [hfun, hsum.fderiv]
    simp [Fin.sum_univ_two]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]

private lemma divVec_fluxVec_linear {Ω : Set (Euc 2)} (hΩ : IsOpen Ω)
    {A : Euc 2 → Mat 2} (hA : IsSmoothMat A)
    {u v : Euc 2 → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (a b : ℝ) {x : Euc 2} (hx : x ∈ Ω) :
    divVec (fluxVec A (fun z => a * u z + b * v z)) x =
      a * divVec (fluxVec A u) x + b * divVec (fluxVec A v) x := by
  let f : Euc 2 → ℝ := fun z => a * u z + b * v z
  have hf_on : ContDiffOn ℝ 2 f Ω :=
    (contDiffOn_const.mul hu).add (contDiffOn_const.mul hv)
  have hux : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx)
  have hvx : ContDiffAt ℝ 2 v x := hv.contDiffAt (hΩ.mem_nhds hx)
  have hfx : ContDiffAt ℝ 2 f x := hf_on.contDiffAt (hΩ.mem_nhds hx)
  have hfd_eq : (fun z => fderiv ℝ f z) =ᶠ[𝓝 x]
      (fun z => a • fderiv ℝ u z + b • fderiv ℝ v z) := by
    filter_upwards [hΩ.mem_nhds hx] with z hz
    have hdu : DifferentiableAt ℝ u z :=
      (hu.contDiffAt (hΩ.mem_nhds hz)).differentiableAt
        (by first | simp | exact WithTop.coe_le_coe.mpr (ENat.coe_le_coe.mpr (by omega)))
    have hdv : DifferentiableAt ℝ v z :=
      (hv.contDiffAt (hΩ.mem_nhds hz)).differentiableAt
        (by first | simp | exact WithTop.coe_le_coe.mpr (ENat.coe_le_coe.mpr (by omega)))
    exact ((hdu.hasFDerivAt.const_smul a).add (hdv.hasFDerivAt.const_smul b)).fderiv
  have hfd_x : fderiv ℝ f x = a • fderiv ℝ u x + b • fderiv ℝ v x :=
    hfd_eq.self_of_nhds
  have hu' : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    ((hux.fderiv_right (by simp [one_add_one_eq_two]) : ContDiffAt ℝ 1 _ x).differentiableAt
      (by simp)).hasFDerivAt
  have hv' : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x) x :=
    ((hvx.fderiv_right (by simp [one_add_one_eq_two]) : ContDiffAt ℝ 1 _ x).differentiableAt
      (by simp)).hasFDerivAt
  have hf'' : fderiv ℝ (fderiv ℝ f) x =
      a • fderiv ℝ (fderiv ℝ u) x + b • fderiv ℝ (fderiv ℝ v) x := by
    rw [hfd_eq.fderiv_eq]
    exact ((hu'.const_smul a).add (hv'.const_smul b)).fderiv
  change divVec (fluxVec A f) x = a * divVec (fluxVec A u) x + b * divVec (fluxVec A v) x
  rw [divVec_fluxVec_eq hA hfx, divVec_fluxVec_eq hA hux, divVec_fluxVec_eq hA hvx, hfd_x, hf'']
  simp [Fin.sum_univ_two]
  ring

private lemma hasFDerivAt_coord0_add_pow (C : ℝ) (n : ℕ) (z : Euc 2) :
    HasFDerivAt (fun x : Euc 2 => (x 0 + C) ^ n)
      (((n : ℝ) * (z 0 + C) ^ (n - 1)) • euc2Proj 0) z := by
  induction n with
  | zero =>
    simpa using hasFDerivAt_const (1 : ℝ) z
  | succ k ih =>
    have h1 : HasFDerivAt (fun x : Euc 2 => x 0 + C) (euc2Proj 0) z :=
      (euc2Proj 0).hasFDerivAt.add_const C
    have hmul : HasFDerivAt (fun x : Euc 2 => (x 0 + C) ^ k * (x 0 + C)) _ z := ih.mul h1
    have hpow : (fun x : Euc 2 => (x 0 + C) ^ k * (x 0 + C)) =
        (fun x : Euc 2 => (x 0 + C) ^ (k + 1)) := by
      funext x; rw [pow_succ]
    rw [hpow] at hmul
    convert hmul using 1
    ext v
    cases k with
    | zero => simp
    | succ m =>
      simp [pow_succ]
      ring

private lemma contDiff_coord0_add_pow (C : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (fun x : Euc 2 => (x 0 + C) ^ n) := by
  induction n with
  | zero => simpa using contDiff_const
  | succ k ih =>
    have h1 : ContDiff ℝ ∞ (fun x : Euc 2 => x 0 + C) :=
      (euc2Proj 0).contDiff.add contDiff_const
    have hpow : (fun x : Euc 2 => (x 0 + C) ^ (k + 1)) =
        (fun x : Euc 2 => (x 0 + C) ^ k * (x 0 + C)) := by
      funext x; rw [pow_succ]
    rw [hpow]
    exact ih.mul h1

private lemma divVec_fluxVec_pow {A : Euc 2 → Mat 2} (hA : IsSmoothMat A)
    (C : ℝ) (n : ℕ) (hn : 2 ≤ n) (x : Euc 2) :
    divVec (fluxVec A (fun z : Euc 2 => (z 0 + C) ^ n)) x =
      (n : ℝ) * (x 0 + C) ^ (n - 2) *
        (A x 0 0 * ((n : ℝ) - 1) +
          (x 0 + C) * (fderiv ℝ (fun z => A z 0 0) x (EuclideanSpace.single 0 1) +
                       fderiv ℝ (fun z => A z 1 0) x (EuclideanSpace.single 1 1))) := by
  let w : Euc 2 → ℝ := fun z => (z 0 + C) ^ n
  have hw0 : ∀ z : Euc 2,
      fderiv ℝ w z (EuclideanSpace.single 0 1) = (n : ℝ) * (z 0 + C) ^ (n - 1) := by
    intro z
    dsimp only [w]
    rw [(hasFDerivAt_coord0_add_pow C n z).fderiv]
    simp [euc2Proj_apply, euc2_single_apply]
  have hw1 : ∀ z : Euc 2, fderiv ℝ w z (EuclideanSpace.single 1 1) = 0 := by
    intro z
    dsimp only [w]
    rw [(hasFDerivAt_coord0_add_pow C n z).fderiv]
    simp [euc2Proj_apply, euc2_single_apply]
  have hflux : ∀ i : Fin 2, (fun z : Euc 2 => fluxVec A w z i) =
      (fun z : Euc 2 => A z i 0 * ((n : ℝ) * (z 0 + C) ^ (n - 1))) := by
    intro i
    funext z
    rw [fluxVec, toEuclideanLin_apply_coord, Fin.sum_univ_two]
    simp [gradVec, hw0, hw1]
  have hg : HasFDerivAt (fun z : Euc 2 => (n : ℝ) * (z 0 + C) ^ (n - 1))
      ((n : ℝ) • ((((n - 1 : ℕ) : ℝ) * (x 0 + C) ^ (n - 1 - 1)) • euc2Proj 0)) x :=
    (hasFDerivAt_coord0_add_pow C (n - 1) x).const_smul (n : ℝ)
  have hA0 : HasFDerivAt (fun z => A z 0 0) (fderiv ℝ (fun z => A z 0 0) x) x :=
    ((hA 0 0).differentiable (by first | simp | exact WithTop.coe_le_coe.mpr le_top) x).hasFDerivAt
  have hA1 : HasFDerivAt (fun z => A z 1 0) (fderiv ℝ (fun z => A z 1 0) x) x :=
    ((hA 1 0).differentiable (by first | simp | exact WithTop.coe_le_coe.mpr le_top) x).hasFDerivAt
  have hm0 : HasFDerivAt (fun z : Euc 2 => A z 0 0 * ((n : ℝ) * (z 0 + C) ^ (n - 1))) _ x :=
    hA0.mul hg
  have hm1 : HasFDerivAt (fun z : Euc 2 => A z 1 0 * ((n : ℝ) * (z 0 + C) ^ (n - 1))) _ x :=
    hA1.mul hg
  change divVec (fluxVec A w) x = _
  unfold divVec
  rw [Fin.sum_univ_two, hflux 0, hflux 1, hm0.fderiv, hm1.fderiv]
  simp [euc2Proj_apply, euc2_single_apply]
  have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hsub2 : n - 1 - 1 = n - 2 := by omega
  have hpow : (x 0 + C) ^ (n - 1) = (x 0 + C) ^ (n - 2) * (x 0 + C) := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  try rw [hsub1]
  try rw [hsub2]
  try rw [hpow]
  ring

private lemma localMax_sndFDeriv_nonpos {Ω : Set (Euc 2)} (hΩ : IsOpen Ω)
    {v : Euc 2 → ℝ} {x₀ : Euc 2} (hx₀ : x₀ ∈ Ω)
    (hv : ContDiffOn ℝ 2 v Ω) (hmax : IsLocalMax v x₀) (ξ : Euc 2) :
    fderiv ℝ (fderiv ℝ v) x₀ ξ ξ ≤ 0 := by
  by_contra hlt
  push_neg at hlt
  set φ : ℝ → ℝ := fun t => v (x₀ + t • ξ)
  set φ' : ℝ → ℝ := fun t => fderiv ℝ v (x₀ + t • ξ) ξ
  set φ'' : ℝ := fderiv ℝ (fderiv ℝ v) x₀ ξ ξ
  have hline_cont : Continuous (fun t : ℝ => x₀ + t • ξ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hline_tendsto : Tendsto (fun t : ℝ => x₀ + t • ξ) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
    simpa using hline_cont.tendsto (0 : ℝ)
  have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x₀ + s • ξ) ξ t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const ξ).const_add x₀
  have hΩ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), x₀ + t • ξ ∈ Ω :=
    hline_tendsto (hΩ.mem_nhds hx₀)
  have hφ_deriv_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φ (φ' t) t := by
    filter_upwards [hΩ_ev] with t ht
    have hv_diff : DifferentiableAt ℝ v (x₀ + t • ξ) :=
      (hv.contDiffAt (hΩ.mem_nhds ht)).differentiableAt
        (by first | simp | exact WithTop.coe_le_coe.mpr (ENat.coe_le_coe.mpr (by omega)))
    exact hv_diff.hasFDerivAt.comp_hasDerivAt t (hline_deriv t)
  have hφ_max_ev : ∀ᶠ t in 𝓝 (0 : ℝ), φ t ≤ φ 0 := by
    filter_upwards [hline_tendsto.eventually hmax] with t ht
    simpa [φ] using ht
  have hφ'_0 : φ' 0 = 0 := by
    simp [φ', hmax.fderiv_eq_zero]
  have hφ'_deriv : HasDerivAt φ' φ'' 0 := by
    have hpart := hasFDerivAt_partial (hv.contDiffAt (hΩ.mem_nhds hx₀)) ξ
    have hx0_eq : x₀ + (0 : ℝ) • ξ = x₀ := by simp
    have hpart' : HasFDerivAt (fun z => fderiv ℝ v z ξ)
        ((ContinuousLinearMap.apply ℝ ℝ ξ).comp (fderiv ℝ (fderiv ℝ v) x₀)) (x₀ + (0 : ℝ) • ξ) := by
      simpa [hx0_eq] using hpart
    simpa [φ', φ'', Function.comp_def] using hpart'.comp_hasDerivAt 0 (hline_deriv 0)
  have hφ'_pos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < φ' t := by
    have hslope : Tendsto (fun t : ℝ => t⁻¹ • (φ' (0 + t) - φ' 0)) (𝓝[≠] (0 : ℝ)) (𝓝 φ'') :=
      hasDerivAt_iff_tendsto_slope_zero.mp hφ'_deriv
    have hslope_pos : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ • (φ' (0 + t) - φ' 0) :=
      hslope.eventually (Ioi_mem_nhds hlt)
    have hsub_set : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht => ne_of_gt ht
    have hslope_pos' : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (φ' (0 + t) - φ' 0) :=
      hslope_pos.filter_mono (nhdsWithin_mono 0 hsub_set)
    filter_upwards [hslope_pos', self_mem_nhdsWithin] with t ht ht0
    rw [zero_add, hφ'_0, sub_zero, smul_eq_mul] at ht
    have ht_pos : 0 < t := ht0
    have hprod : 0 < t * (t⁻¹ * φ' t) := mul_pos ht_pos ht
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht_pos), one_mul] at hprod
    exact hprod
  rcases Metric.eventually_nhds_iff.mp (hφ_deriv_ev.and hφ_max_ev) with ⟨ε₁, hε₁_pos, hε₁⟩
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hφ'_pos_ev) with
    ⟨ε₂, hε₂_pos, hε₂⟩
  set δ : ℝ := min ε₁ ε₂ / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < ε₁ := by
    have : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _
    dsimp only [δ]
    linarith
  have hδ_lt2 : δ < ε₂ := by
    have : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
    dsimp only [δ]
    linarith
  have hφ_Icc : ∀ t ∈ Icc (0 : ℝ) δ, HasDerivAt φ (φ' t) t ∧ φ t ≤ φ 0 := by
    intro t ht
    apply hε₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 hδ_lt1
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) δ) := fun t ht =>
    (hφ_Icc t ht).1.continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope φ φ' hδ_pos hφ_cont
      (fun t ht => (hφ_Icc t (Ioo_subset_Icc_self ht)).1) with ⟨c, hc, hslope_eq⟩
  have hc_pos : 0 < φ' c := by
    apply hε₂
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt hc.1)]
      exact lt_trans hc.2 hδ_lt2
    · exact hc.1
  have hφ_δ : φ δ ≤ φ 0 := (hφ_Icc δ ⟨le_of_lt hδ_pos, le_rfl⟩).2
  have hdiv_nonpos : (φ δ - φ 0) / (δ - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

private lemma localMax_divVec_fluxVec_nonpos {Ω : Set (Euc 2)} (hΩ : IsOpen Ω)
    {A : Euc 2 → Mat 2} (hA_smooth : IsSmoothMat A) (hA_ell : IsSymmElliptic A (1 / 2) 2)
    {v : Euc 2 → ℝ} {x₀ : Euc 2} (hx₀ : x₀ ∈ Ω)
    (hv : ContDiffOn ℝ 2 v Ω) (hmax : IsLocalMax v x₀) :
    divVec (fluxVec A v) x₀ ≤ 0 := by
  have hv_at : ContDiffAt ℝ 2 v x₀ := hv.contDiffAt (hΩ.mem_nhds hx₀)
  let e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) 1
  let H := fderiv ℝ (fderiv ℝ v) x₀
  have hH_symm : H e0 e1 = H e1 e0 := hv_at.isSymmSndFDerivAt (by simp) e0 e1
  have hA_symm : A x₀ 1 0 = A x₀ 0 1 := (hA_ell.1 x₀).apply 0 1
  set a : ℝ := A x₀ 0 0
  set b : ℝ := A x₀ 0 1
  set c : ℝ := A x₀ 1 1
  have ha_ge : (1 / 2 : ℝ) ≤ a := by
    have h := (hA_ell.2 x₀ e0).1
    rw [euc2_norm_sq, quadForm] at h
    simpa [Fin.sum_univ_two, e0, euc2_single_apply, a] using h
  have ha_pos : 0 < a := by linarith
  have hdet_nonneg : 0 ≤ a * c - b ^ 2 := by
    let ξ : Euc 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-b, a]
    have h := (hA_ell.2 x₀ ξ).1
    rw [euc2_norm_sq, quadForm] at h
    simp only [Fin.sum_univ_two, ξ] at h
    have hξ0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![-b, a]) 0 = -b := rfl
    have hξ1 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![-b, a]) 1 = a := rfl
    rw [hξ0, hξ1, hA_symm] at h
    change (1 / 2 : ℝ) * ((-b) ^ 2 + a ^ 2) ≤
      a * (-b) * (-b) + b * (-b) * a + (b * a * (-b) + c * a * a) at h
    nlinarith
  have hH_xi1 : H (a • e0 + b • e1) (a • e0 + b • e1) ≤ 0 :=
    localMax_sndFDeriv_nonpos hΩ hx₀ hv hmax (a • e0 + b • e1)
  have hH_e1 : H e1 e1 ≤ 0 :=
    localMax_sndFDeriv_nonpos hΩ hx₀ hv hmax e1
  have hH_xi1_exp :
      H (a • e0 + b • e1) (a • e0 + b • e1) =
        a ^ 2 * H e0 e0 + 2 * a * b * H e0 e1 + b ^ 2 * H e1 e1 := by
    simp [hH_symm]
    ring
  have hdiv_eq : divVec (fluxVec A v) x₀ =
      a * H e0 e0 + 2 * b * H e0 e1 + c * H e1 e1 := by
    rw [divVec_fluxVec_eq hA_smooth hv_at, hmax.fderiv_eq_zero]
    have hz : ∀ u : Euc 2, (0 : Euc 2 →L[ℝ] ℝ) u = 0 := fun _ => by simp
    simp only [Fin.sum_univ_two, hz, mul_zero, add_zero]
    change a * H e0 e0 + b * H e0 e1 + (A x₀ 1 0 * H e1 e0 + c * H e1 e1) = _
    rw [hA_symm, hH_symm]
    ring
  have hident : a * divVec (fluxVec A v) x₀ =
      H (a • e0 + b • e1) (a • e0 + b • e1) + (a * c - b ^ 2) * H e1 e1 := by
    rw [hdiv_eq, hH_xi1_exp]
    ring
  have hprod_nonpos : (a * c - b ^ 2) * H e1 e1 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hdet_nonneg hH_e1
  nlinarith

/-- **Classical Weak Elliptic Maximum Principle** on bounded open sets `Ω ⊆ ℝ²`. -/
theorem elliptic_weak_max_principle
    {Ω : Set (Euc 2)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {A : Euc 2 → Mat 2} (hA_smooth : IsSmoothMat A) (hA_ell : IsSymmElliptic A (1 / 2) 2)
    {u : Euc 2 → ℝ} (hu_c2 : ContDiffOn ℝ 2 u Ω) (hu_cont : ContinuousOn u (closure Ω))
    {M : ℝ}
    (hsub : ∀ x ∈ Ω, 0 ≤ divVec (fluxVec A u) x)
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ M) :
    ∀ x ∈ closure Ω, u x ≤ M := by
  intro x hx
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hx0_cont : ContinuousOn (fun y : Euc 2 => y 0) (closure Ω) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn
  rcases hK.exists_bound_of_continuousOn hx0_cont with ⟨R₀, hR₀⟩
  let gA : Euc 2 → ℝ := fun y =>
    fderiv ℝ (fun z => A z 0 0) y (EuclideanSpace.single 0 1) +
    fderiv ℝ (fun z => A z 1 0) y (EuclideanSpace.single 1 1)
  have hgA_cont : Continuous gA := by
    have h0 : Continuous (fun y : Euc 2 =>
        fderiv ℝ (fun z => A z 0 0) y (EuclideanSpace.single 0 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).continuous.comp
        ((hA_smooth 0 0).continuous_fderiv (by first | simp | exact WithTop.coe_le_coe.mpr le_top))
    have h1 : Continuous (fun y : Euc 2 =>
        fderiv ℝ (fun z => A z 1 0) y (EuclideanSpace.single 1 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).continuous.comp
        ((hA_smooth 1 0).continuous_fderiv (by first | simp | exact WithTop.coe_le_coe.mpr le_top))
    exact h0.add h1
  rcases hK.exists_bound_of_continuousOn hgA_cont.continuousOn with ⟨B, hB⟩
  set R' : ℝ := max R₀ 0
  set B' : ℝ := max B 0
  set C : ℝ := R' + 1
  set K : ℝ := 2 * R' + 1
  have hR'_nonneg : 0 ≤ R' := le_max_right _ _
  have hB'_nonneg : 0 ≤ B' := le_max_right _ _
  have hK_ge1 : 1 ≤ K := by linarith
  have ht_bounds : ∀ y ∈ closure Ω, 1 ≤ y 0 + C ∧ y 0 + C ≤ K := by
    intro y hy
    have h1 : |y 0| ≤ R₀ := by simpa [Real.norm_eq_abs] using hR₀ y hy
    have h2 : |y 0| ≤ R' := le_trans h1 (le_max_left _ _)
    have h3 := abs_le.mp h2
    constructor <;> linarith
  set n : ℕ := Nat.ceil (2 * B' * K) + 2
  have hn_ge2 : 2 ≤ n := Nat.le_add_left 2 _
  have hn_bound : 2 * B' * K + 1 ≤ (n : ℝ) - 1 := by
    have hceil : 2 * B' * K ≤ (Nat.ceil (2 * B' * K) : ℝ) := Nat.le_ceil _
    have hn_cast : (n : ℝ) = (Nat.ceil (2 * B' * K) : ℝ) + 2 := by
      simp [n]
    linarith
  let w : Euc 2 → ℝ := fun y => (y 0 + C) ^ n
  have hw_smooth : ContDiff ℝ ∞ w := contDiff_coord0_add_pow C n
  have hw_pos_div : ∀ y ∈ Ω, 0 < divVec (fluxVec A w) y := by
    intro y hy
    rw [divVec_fluxVec_pow hA_smooth C n hn_ge2 y]
    have htb := ht_bounds y (subset_closure hy)
    have hA00 : (1 / 2 : ℝ) ≤ A y 0 0 := by
      have h := (hA_ell.2 y (EuclideanSpace.single (0 : Fin 2) 1)).1
      rw [euc2_norm_sq, quadForm] at h
      simpa [Fin.sum_univ_two, euc2_single_apply] using h
    have hg_bd : -B' ≤ gA y := by
      have h1 : |gA y| ≤ B := by simpa [Real.norm_eq_abs] using hB y (subset_closure hy)
      have h2 : |gA y| ≤ B' := le_trans h1 (le_max_left _ _)
      exact (abs_le.mp h2).1
    have hfactor1 : 0 < (n : ℝ) * (y 0 + C) ^ (n - 2) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hpow_pos : 0 < (y 0 + C) ^ (n - 2) := pow_pos (by linarith) _
      exact mul_pos hn_pos hpow_pos
    have hfactor2 : 0 < A y 0 0 * ((n : ℝ) - 1) + (y 0 + C) * gA y := by
      have h1 : (1 / 2 : ℝ) * (2 * B' * K + 1) ≤ A y 0 0 * ((n : ℝ) - 1) := by
        have hnn : 0 ≤ 2 * B' * K + 1 := by positivity
        nlinarith
      have h2 : -(K * B') ≤ (y 0 + C) * gA y := by nlinarith
      change 0 < A y 0 0 * ((n : ℝ) - 1) + (y 0 + C) * gA y
      linarith
    exact mul_pos hfactor1 hfactor2
  set W : ℝ := K ^ n
  have hW_pos : 0 < W := pow_pos (by linarith) n
  have hw_le_W : ∀ y ∈ closure Ω, 0 ≤ w y ∧ w y ≤ W := by
    intro y hy
    have htb := ht_bounds y hy
    refine ⟨pow_nonneg (by linarith) n, ?_⟩
    exact pow_le_pow_left₀ (by linarith) htb.2 n
  have hstep : ∀ ε : ℝ, 0 < ε → u x ≤ M + ε * W := by
    intro ε hε
    let v : Euc 2 → ℝ := fun y => u y + ε * w y
    have hv_cont : ContinuousOn v (closure Ω) :=
      hu_cont.add (continuousOn_const.mul hw_smooth.continuous.continuousOn)
    rcases hK.exists_isMaxOn ⟨x, hx⟩ hv_cont with ⟨x₀, hx₀_cl, hx₀_max⟩
    have hx₀_not_Ω : x₀ ∉ Ω := by
      intro hx₀_Ω
      have hv_c2 : ContDiffOn ℝ 2 v Ω :=
        hu_c2.add (contDiffOn_const.mul (hw_smooth.contDiffOn.of_le
          (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))))
      have hlocal : IsLocalMax v x₀ :=
        hx₀_max.isLocalMax (mem_of_superset (hΩ_open.mem_nhds hx₀_Ω) subset_closure)
      have hle : divVec (fluxVec A v) x₀ ≤ 0 :=
        localMax_divVec_fluxVec_nonpos hΩ_open hA_smooth hA_ell hx₀_Ω hv_c2 hlocal
      have hlin : divVec (fluxVec A v) x₀ =
          1 * divVec (fluxVec A u) x₀ + ε * divVec (fluxVec A w) x₀ := by
        have hv_eq : v = fun z => 1 * u z + ε * w z := by
          funext z; simp [v]
        rw [hv_eq]
        exact divVec_fluxVec_linear hΩ_open hA_smooth hu_c2
          (hw_smooth.contDiffOn.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
          1 ε hx₀_Ω
      have hgt : 0 < divVec (fluxVec A v) x₀ := by
        rw [hlin, one_mul]
        have hu0 := hsub x₀ hx₀_Ω
        have hw0 := hw_pos_div x₀ hx₀_Ω
        nlinarith
      linarith
    have hx₀_fr : x₀ ∈ frontier Ω := by
      refine ⟨hx₀_cl, ?_⟩
      rwa [hΩ_open.interior_eq]
    have hux0 : u x₀ ≤ M := hbdry x₀ hx₀_fr
    have hv_le : v x ≤ v x₀ := hx₀_max hx
    have hwx_nn : 0 ≤ w x := (hw_le_W x hx).1
    have hwx0_le : w x₀ ≤ W := (hw_le_W x₀ hx₀_cl).2
    change u x + ε * w x ≤ u x₀ + ε * w x₀ at hv_le
    nlinarith
  by_contra hgt
  push_neg at hgt
  have hε : 0 < (u x - M) / (2 * W) := div_pos (by linarith) (by linarith)
  have h := hstep ((u x - M) / (2 * W)) hε
  have hmul : (u x - M) / (2 * W) * W = (u x - M) / 2 := by
    field_simp [ne_of_gt hW_pos]
  linarith

/-! ### Uniqueness, Energy Minimality, and Oddness on Disks -/

/-- **Uniqueness of smooth Dirichlet solutions on `B_R(0) ⊆ ℝ²`**. -/
theorem dirichlet_ball_unique {R : ℝ} (hR : 0 < R)
    {A : Euc 2 → Mat 2} (hA_smooth : IsSmoothMat A) (hA_ell : IsSymmElliptic A (1 / 2) 2)
    {u v : Euc 2 → ℝ}
    (hu_c : ContDiffOn ℝ ∞ u (Metric.closedBall (0 : Euc 2) R))
    (hv_c : ContDiffOn ℝ ∞ v (Metric.closedBall (0 : Euc 2) R))
    (hu_sol : IsClassicalEllipticSol A (Metric.ball (0 : Euc 2) R) u)
    (hv_sol : IsClassicalEllipticSol A (Metric.ball (0 : Euc 2) R) v)
    (hbdry : ∀ y ∈ Metric.sphere (0 : Euc 2) R, u y = v y) :
    ∀ y ∈ Metric.closedBall (0 : Euc 2) R, u y = v y := by
  have hcl : closure (Metric.ball (0 : Euc 2) R) = Metric.closedBall (0 : Euc 2) R :=
    closure_ball (0 : Euc 2) (ne_of_gt hR)
  have hfr : frontier (Metric.ball (0 : Euc 2) R) = Metric.sphere (0 : Euc 2) R := by
    change closure (Metric.ball (0 : Euc 2) R) \ interior (Metric.ball (0 : Euc 2) R) = _
    rw [hcl, Metric.isOpen_ball.interior_eq, Metric.closedBall_diff_ball]
  have hle : ∀ {f g : Euc 2 → ℝ},
      ContDiffOn ℝ ∞ f (Metric.closedBall (0 : Euc 2) R) →
      ContDiffOn ℝ ∞ g (Metric.closedBall (0 : Euc 2) R) →
      IsClassicalEllipticSol A (Metric.ball (0 : Euc 2) R) f →
      IsClassicalEllipticSol A (Metric.ball (0 : Euc 2) R) g →
      (∀ y ∈ Metric.sphere (0 : Euc 2) R, f y = g y) →
      ∀ y ∈ Metric.closedBall (0 : Euc 2) R, f y ≤ g y := by
    intro f g hf_c hg_c hf_sol hg_sol hfg y hy
    have hdiff_c2 : ContDiffOn ℝ 2 (fun z => f z - g z) (Metric.ball (0 : Euc 2) R) :=
      (hf_sol.1.sub hg_sol.1).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hdiff_cont : ContinuousOn (fun z => f z - g z) (closure (Metric.ball (0 : Euc 2) R)) := by
      rw [hcl]
      exact (hf_c.sub hg_c).continuousOn
    have hsub : ∀ z ∈ Metric.ball (0 : Euc 2) R, 0 ≤ divVec (fluxVec A (fun w => f w - g w)) z := by
      intro z hz
      have heq : (fun w => f w - g w) = (fun w => 1 * f w + (-1) * g w) := by
        funext w; ring
      rw [heq, divVec_fluxVec_linear Metric.isOpen_ball hA_smooth
        (hf_sol.1.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
        (hg_sol.1.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) 1 (-1) hz,
        hf_sol.2 z hz, hg_sol.2 z hz]
      norm_num
    have hbd : ∀ z ∈ frontier (Metric.ball (0 : Euc 2) R), f z - g z ≤ 0 := by
      intro z hz
      rw [hfr] at hz
      linarith [hfg z hz]
    have hmax := elliptic_weak_max_principle Metric.isOpen_ball Metric.isBounded_ball
      hA_smooth hA_ell hdiff_c2 hdiff_cont hsub hbd y (by rwa [hcl])
    linarith
  intro y hy
  exact le_antisymm
    (hle hu_c hv_c hu_sol hv_sol hbdry y hy)
    (hle hv_c hu_c hv_sol hu_sol (fun z hz => (hbdry z hz).symm) y hy)

/-- **Dirichlet energy minimality on `B_R(0) ⊆ ℝ²`**. -/
theorem dirichlet_ball_energy_min {R : ℝ} (hR : 0 < R)
    {A : Euc 2 → Mat 2} (hA_smooth : IsSmoothMat A) (hA_ell : IsSymmElliptic A (1 / 2) 2)
    {u v : Euc 2 → ℝ}
    (hu_c : ContDiffOn ℝ ∞ u (Metric.closedBall (0 : Euc 2) R))
    (hv_c : ContDiffOn ℝ ∞ v (Metric.closedBall (0 : Euc 2) R))
    (hu_sol : IsClassicalEllipticSol A (Metric.ball (0 : Euc 2) R) u)
    (hbdry : ∀ y ∈ Metric.sphere (0 : Euc 2) R, u y = v y) :
    (∫ y in Metric.ball (0 : Euc 2) R, quadForm (A y) (gradVec u y)) ≤
      (∫ y in Metric.ball (0 : Euc 2) R, quadForm (A y) (gradVec v y)) := by
  let S : Set (Euc 2) := Metric.closedBall (0 : Euc 2) R
  let B : Set (Euc 2) := Metric.ball (0 : Euc 2) R
  let w : Euc 2 → ℝ := fun y => v y - u y
  have hw_c : ContDiffOn ℝ ∞ w S := hv_c.sub hu_c
  have hw_bdry : ∀ y ∈ Metric.sphere (0 : Euc 2) R, w y = 0 := by
    intro y hy
    simp [w, hbdry y hy]
  have h_ud : UniqueDiffOn ℝ S :=
    uniqueDiffOn_convex (convex_closedBall (0 : Euc 2) R)
      ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
        (Metric.mem_ball_self hR)⟩
  let gradW : (Euc 2 → ℝ) → Euc 2 → Euc 2 := fun f y =>
    (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i =>
      fderivWithin ℝ f S y (EuclideanSpace.single i 1)
  have hgradW_smooth : ∀ f : Euc 2 → ℝ, ContDiffOn ℝ ∞ f S → ContDiffOn ℝ ∞ (gradW f) S := by
    intro f hf
    have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ f S) S :=
      hf.fderivWithin h_ud (by first | simp | (rw [← WithTop.coe_one, ← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr le_top))
    have hcoord : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun y => gradW f y i) S := fun i => by
      change ContDiffOn ℝ ∞
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘ fderivWithin ℝ f S) S
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp_contDiffOn hfd
    have heq : gradW f = fun y =>
        gradW f y 0 • EuclideanSpace.single (0 : Fin 2) 1 +
        gradW f y 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
      funext y; exact euc2_eq_basis (gradW f y)
    rw [heq]
    exact ((hcoord 0).smul contDiffOn_const).add ((hcoord 1).smul contDiffOn_const)
  have hgradW_eq : ∀ (f : Euc 2 → ℝ), ∀ y ∈ B, gradW f y = gradVec f y := by
    intro f y hy
    have hnhds : S ∈ 𝓝 y :=
      mem_of_superset (Metric.isOpen_ball.mem_nhds hy) Metric.ball_subset_closedBall
    ext i
    show fderivWithin ℝ f S y (EuclideanSpace.single i 1) =
      fderiv ℝ f y (EuclideanSpace.single i 1)
    rw [fderivWithin_of_mem_nhds hnhds]
  let F_w : Euc 2 → Euc 2 := fun y => (Matrix.toEuclideanLin (A y)) (gradW u y)
  have hgu_smooth : ContDiffOn ℝ ∞ (gradW u) S := hgradW_smooth u hu_c
  have hgw_smooth : ContDiffOn ℝ ∞ (gradW w) S := hgradW_smooth w hw_c
  have hFw_coord : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun y => F_w y i) S := by
    intro i
    have heq : (fun y => F_w y i) = fun y =>
        A y i 0 * gradW u y 0 + A y i 1 * gradW u y 1 := by
      funext y
      show (Matrix.toEuclideanLin (A y) (gradW u y)) i = _
      rw [toEuclideanLin_apply_coord, Fin.sum_univ_two]
    rw [heq]
    have hgu0 : ContDiffOn ℝ ∞ (fun y => gradW u y 0) S :=
      (euc2Proj 0).contDiff.comp_contDiffOn hgu_smooth
    have hgu1 : ContDiffOn ℝ ∞ (fun y => gradW u y 1) S :=
      (euc2Proj 1).contDiff.comp_contDiffOn hgu_smooth
    exact ((hA_smooth i 0).contDiffOn.mul hgu0).add ((hA_smooth i 1).contDiffOn.mul hgu1)
  have hFw_smooth : ContDiffOn ℝ ∞ F_w S := by
    have heq : F_w = fun y =>
        F_w y 0 • EuclideanSpace.single (0 : Fin 2) 1 +
        F_w y 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
      funext y; exact euc2_eq_basis (F_w y)
    rw [heq]
    exact ((hFw_coord 0).smul contDiffOn_const).add ((hFw_coord 1).smul contDiffOn_const)
  have hFw_eq : ∀ y ∈ B, F_w y = fluxVec A u y := by
    intro y hy
    simp [F_w, fluxVec, hgradW_eq u y hy]
  have hdiv_Fw_zero : ∀ y ∈ B, divVec F_w y = 0 := by
    intro y hy
    have hev : F_w =ᶠ[𝓝 y] fluxVec A u := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      exact hFw_eq z hz
    have hdiv_eq : divVec F_w y = divVec (fluxVec A u) y := by
      unfold divVec
      refine Finset.sum_congr rfl fun i _ => ?_
      have hev_i : (fun z => F_w z i) =ᶠ[𝓝 y] (fun z => fluxVec A u z i) :=
        hev.mono fun z hz => congr_arg (fun vec : Euc 2 => vec i) hz
      rw [hev_i.fderiv_eq]
    rw [hdiv_eq, hu_sol.2 y hy]
  have hcross : (∫ y in B, inner ℝ (fluxVec A u y) (gradVec w y)) = 0 := by
    have hibp := ibp_ball2 hR hFw_smooth hw_c hw_bdry
    have hlhs : (∫ y in B, divVec F_w y * w y) = 0 := by
      calc (∫ y in B, divVec F_w y * w y)
          = ∫ _y in B, (0 : ℝ) := setIntegral_congr_fun measurableSet_ball fun y hy => by
              simp [hdiv_Fw_zero y hy]
        _ = 0 := by simp
    have hrhs : (∫ y in B, inner ℝ (F_w y) (gradVec w y)) =
        ∫ y in B, inner ℝ (fluxVec A u y) (gradVec w y) :=
      setIntegral_congr_fun measurableSet_ball fun y hy => by rw [hFw_eq y hy]
    change (∫ y in B, divVec F_w y * w y) = -(∫ y in B, inner ℝ (F_w y) (gradVec w y)) at hibp
    rw [hlhs, hrhs] at hibp
    linarith
  have hquad_cont : ∀ {G : Euc 2 → Euc 2}, ContinuousOn G S →
      ContinuousOn (fun y => quadForm (A y) (G y)) S := by
    intro G hG
    have heq : (fun y => quadForm (A y) (G y)) = fun y =>
        (A y 0 0 * G y 0 * G y 0 + A y 0 1 * G y 0 * G y 1) +
        (A y 1 0 * G y 1 * G y 0 + A y 1 1 * G y 1 * G y 1) := by
      funext y
      simp [quadForm, Fin.sum_univ_two]
    rw [heq]
    have hG0 : ContinuousOn (fun y => G y 0) S :=
      (euc2Proj 0).continuous.comp_continuousOn hG
    have hG1 : ContinuousOn (fun y => G y 1) S :=
      (euc2Proj 1).continuous.comp_continuousOn hG
    exact (((((hA_smooth 0 0).continuous.continuousOn.mul hG0).mul hG0).add
            (((hA_smooth 0 1).continuous.continuousOn.mul hG0).mul hG1)).add
           ((((hA_smooth 1 0).continuous.continuousOn.mul hG1).mul hG0).add
            (((hA_smooth 1 1).continuous.continuousOn.mul hG1).mul hG1)))
  have hcomp : IsCompact S := isCompact_closedBall (0 : Euc 2) R
  have hint_u : IntegrableOn (fun y => quadForm (A y) (gradVec u y)) B volume :=
    ((hquad_cont hgu_smooth.continuousOn).integrableOn_compact hcomp).mono_set
      Metric.ball_subset_closedBall |>.congr_fun
      (fun y hy => by dsimp only; rw [hgradW_eq u y hy]) measurableSet_ball
  have hint_w : IntegrableOn (fun y => quadForm (A y) (gradVec w y)) B volume :=
    ((hquad_cont hgw_smooth.continuousOn).integrableOn_compact hcomp).mono_set
      Metric.ball_subset_closedBall |>.congr_fun
      (fun y hy => by dsimp only; rw [hgradW_eq w y hy]) measurableSet_ball
  have hint_cross : IntegrableOn (fun y => 2 * inner ℝ (fluxVec A u y) (gradVec w y)) B volume :=
    (((continuousOn_const (c := (2 : ℝ))).mul (hFw_smooth.continuousOn.inner hgw_smooth.continuousOn)).integrableOn_compact
      hcomp).mono_set Metric.ball_subset_closedBall |>.congr_fun
      (fun y hy => by simp only [Pi.mul_apply]; rw [hFw_eq y hy, hgradW_eq w y hy]) measurableSet_ball
  have hgrad_v_eq : ∀ y ∈ B, gradVec v y = gradVec u y + gradVec w y := by
    intro y hy
    have hnhds : S ∈ 𝓝 y :=
      mem_of_superset (Metric.isOpen_ball.mem_nhds hy) Metric.ball_subset_closedBall
    have hdu : DifferentiableAt ℝ u y :=
      (hu_c.contDiffAt hnhds).differentiableAt (by first | simp | exact WithTop.coe_le_coe.mpr le_top)
    have hdw : DifferentiableAt ℝ w y :=
      (hw_c.contDiffAt hnhds).differentiableAt (by first | simp | exact WithTop.coe_le_coe.mpr le_top)
    have hv_diff : HasFDerivAt v (fderiv ℝ u y + fderiv ℝ w y) y := by
      have hv_sum : v = u + w := by
        funext z; simp [w]
      rw [hv_sum]
      exact hdu.hasFDerivAt.add hdw.hasFDerivAt
    ext i
    simp only [gradVec]
    change fderiv ℝ v y (EuclideanSpace.single i 1) =
      fderiv ℝ u y (EuclideanSpace.single i 1) + fderiv ℝ w y (EuclideanSpace.single i 1)
    rw [hv_diff.fderiv]
    simp
  have hexpand :
      (∫ y in B, quadForm (A y) (gradVec v y)) =
        (∫ y in B, quadForm (A y) (gradVec u y)) +
        2 * (∫ y in B, inner ℝ (fluxVec A u y) (gradVec w y)) +
        (∫ y in B, quadForm (A y) (gradVec w y)) := by
    calc (∫ y in B, quadForm (A y) (gradVec v y))
        = ∫ y in B, (quadForm (A y) (gradVec u y) +
            2 * inner ℝ (fluxVec A u y) (gradVec w y) +
            quadForm (A y) (gradVec w y)) := by
          refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
          rw [hgrad_v_eq y hy, quadForm_add_of_isSymm (hA_ell.1 y)]
          rfl
      _ = (∫ y in B, (quadForm (A y) (gradVec u y) +
            2 * inner ℝ (fluxVec A u y) (gradVec w y))) +
          (∫ y in B, quadForm (A y) (gradVec w y)) :=
          integral_add (hint_u.add hint_cross) hint_w
      _ = (∫ y in B, quadForm (A y) (gradVec u y)) +
          (∫ y in B, 2 * inner ℝ (fluxVec A u y) (gradVec w y)) +
          (∫ y in B, quadForm (A y) (gradVec w y)) := by
          rw [integral_add hint_u hint_cross]
      _ = (∫ y in B, quadForm (A y) (gradVec u y)) +
          2 * (∫ y in B, inner ℝ (fluxVec A u y) (gradVec w y)) +
          (∫ y in B, quadForm (A y) (gradVec w y)) := by
          rw [integral_const_mul]
  have hnonneg : 0 ≤ ∫ y in B, quadForm (A y) (gradVec w y) :=
    setIntegral_nonneg measurableSet_ball fun y _ =>
      le_trans (by positivity) (hA_ell.2 y (gradVec w y)).1
  change (∫ y in B, quadForm (A y) (gradVec u y)) ≤ ∫ y in B, quadForm (A y) (gradVec v y)
  rw [hexpand, hcross]
  linarith

/-- **Oddness in `x₁` of Dirichlet solutions** when `A` is `-S`-covariant and `u|_{\partial B_R} = c x₁`. -/
theorem dirichlet_ball_odd_x1 {R : ℝ} (hR : 0 < R) {c : ℝ}
    {A : Euc 2 → Mat 2} (hA_smooth : IsSmoothMat A) (hA_ell : IsSymmElliptic A (1 / 2) 2)
    (hA_negS : ∀ y : Euc 2,
      (-reflS) * A ((Matrix.toEuclideanLin (-reflS).transpose) y) * (-reflS).transpose = A y)
    {u : Euc 2 → ℝ}
    (hu_c : ContDiffOn ℝ ∞ u (Metric.closedBall (0 : Euc 2) R))
    (hu_sol : IsClassicalEllipticSol A (Metric.ball (0 : Euc 2) R) u)
    (hbdry : ∀ y ∈ Metric.sphere (0 : Euc 2) R, u y = c * y 0) :
    (∀ y ∈ Metric.closedBall (0 : Euc 2) R,
      u ((Matrix.toEuclideanLin (-reflS)) y) = -(u y)) ∧
    (∀ r : ℝ, 0 < r → r ≤ R → (∫ y in Metric.ball (0 : Euc 2) r, u y) = 0) := by
  let T : Euc 2 →L[ℝ] Euc 2 := (Matrix.toEuclideanLin (-reflS)).toContinuousLinearMap
  have hT0 : ∀ y : Euc 2, T y 0 = -(y 0) := by
    intro y
    show (Matrix.toEuclideanLin (-reflS) y) 0 = -(y 0)
    rw [toEuclideanLin_apply_coord, Fin.sum_univ_two]
    simp [reflS]
  have hT1 : ∀ y : Euc 2, T y 1 = y 1 := by
    intro y
    show (Matrix.toEuclideanLin (-reflS) y) 1 = y 1
    rw [toEuclideanLin_apply_coord, Fin.sum_univ_two]
    simp [reflS]
  have hT_invol : ∀ y : Euc 2, T (T y) = y := by
    intro y
    ext i
    fin_cases i <;> simp [hT0, hT1]
  have hT_norm : ∀ y : Euc 2, ‖T y‖ = ‖y‖ := by
    intro y
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_two, hT0, hT1]
  have hT_e0 : T (EuclideanSpace.single (0 : Fin 2) 1) = -(EuclideanSpace.single (0 : Fin 2) 1) := by
    ext i
    fin_cases i <;> simp [hT0, hT1, euc2_single_apply]
  have hT_e1 : T (EuclideanSpace.single (1 : Fin 2) 1) = EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i
    fin_cases i <;> simp [hT0, hT1, euc2_single_apply]
  have hnegS_trans : (-reflS).transpose = -reflS := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reflS]
  have hA_cov : ∀ y : Euc 2, (-reflS) * A (T y) * (-reflS) = A y := by
    intro y
    have h := hA_negS y
    rw [hnegS_trans] at h
    exact h
  have hA_00 : ∀ y : Euc 2, A (T y) 0 0 = A y 0 0 := by
    intro y
    have h := congr_arg (fun M : Mat 2 => M 0 0) (hA_cov y)
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, reflS] using h
  have hA_01 : ∀ y : Euc 2, -(A (T y) 0 1) = A y 0 1 := by
    intro y
    have h := congr_arg (fun M : Mat 2 => M 0 1) (hA_cov y)
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, reflS] using h
  have hA_10 : ∀ y : Euc 2, -(A (T y) 1 0) = A y 1 0 := by
    intro y
    have h := congr_arg (fun M : Mat 2 => M 1 0) (hA_cov y)
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, reflS] using h
  have hA_11 : ∀ y : Euc 2, A (T y) 1 1 = A y 1 1 := by
    intro y
    have h := congr_arg (fun M : Mat 2 => M 1 1) (hA_cov y)
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, reflS] using h
  have hT_mem_ball : ∀ {r : ℝ} {y : Euc 2}, y ∈ Metric.ball (0 : Euc 2) r →
      T y ∈ Metric.ball (0 : Euc 2) r := by
    intro r y hy
    simpa [Metric.mem_ball, dist_zero_right, hT_norm] using hy
  have hT_mem_closedBall : ∀ {y : Euc 2}, y ∈ Metric.closedBall (0 : Euc 2) R →
      T y ∈ Metric.closedBall (0 : Euc 2) R := by
    intro y hy
    simpa [Metric.mem_closedBall, dist_zero_right, hT_norm] using hy
  have hT_mem_sphere : ∀ {y : Euc 2}, y ∈ Metric.sphere (0 : Euc 2) R →
      T y ∈ Metric.sphere (0 : Euc 2) R := by
    intro y hy
    simpa [Metric.mem_sphere, dist_zero_right, hT_norm] using hy
  let v : Euc 2 → ℝ := fun y => -(u (T y))
  have hv_c : ContDiffOn ℝ ∞ v (Metric.closedBall (0 : Euc 2) R) :=
    (hu_c.comp T.contDiff.contDiffOn fun y hy => hT_mem_closedBall hy).neg
  have hv_smooth_ball : ContDiffOn ℝ ∞ v (Metric.ball (0 : Euc 2) R) :=
    (hu_sol.1.comp T.contDiff.contDiffOn fun y hy => hT_mem_ball hy).neg
  have hflux_v_0 : ∀ z ∈ Metric.ball (0 : Euc 2) R, fluxVec A v z 0 = fluxVec A u (T z) 0 := by
    intro z hz
    have hTz : T z ∈ Metric.ball (0 : Euc 2) R := hT_mem_ball hz
    have hdu : DifferentiableAt ℝ u (T z) :=
      (hu_sol.1.contDiffAt (Metric.isOpen_ball.mem_nhds hTz)).differentiableAt
        (by first | simp | exact WithTop.coe_le_coe.mpr le_top)
    have hfv : HasFDerivAt v (-((fderiv ℝ u (T z)).comp T)) z :=
      ((hdu.hasFDerivAt).comp z T.hasFDerivAt).neg
    have hg0 : gradVec v z 0 = gradVec u (T z) 0 := by
      show fderiv ℝ v z (EuclideanSpace.single 0 1) = fderiv ℝ u (T z) (EuclideanSpace.single 0 1)
      rw [hfv.fderiv]
      simp [hT_e0]
    have hg1 : gradVec v z 1 = -(gradVec u (T z) 1) := by
      show fderiv ℝ v z (EuclideanSpace.single 1 1) = -(fderiv ℝ u (T z) (EuclideanSpace.single 1 1))
      rw [hfv.fderiv]
      simp [hT_e1]
    rw [fluxVec, fluxVec, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord,
      Fin.sum_univ_two, Fin.sum_univ_two, hg0, hg1, ← hA_00 z, ← hA_01 z]
    ring
  have hflux_v_1 : ∀ z ∈ Metric.ball (0 : Euc 2) R, fluxVec A v z 1 = -(fluxVec A u (T z) 1) := by
    intro z hz
    have hTz : T z ∈ Metric.ball (0 : Euc 2) R := hT_mem_ball hz
    have hdu : DifferentiableAt ℝ u (T z) :=
      (hu_sol.1.contDiffAt (Metric.isOpen_ball.mem_nhds hTz)).differentiableAt
        (by first | simp | exact WithTop.coe_le_coe.mpr le_top)
    have hfv : HasFDerivAt v (-((fderiv ℝ u (T z)).comp T)) z :=
      ((hdu.hasFDerivAt).comp z T.hasFDerivAt).neg
    have hg0 : gradVec v z 0 = gradVec u (T z) 0 := by
      show fderiv ℝ v z (EuclideanSpace.single 0 1) = fderiv ℝ u (T z) (EuclideanSpace.single 0 1)
      rw [hfv.fderiv]
      simp [hT_e0]
    have hg1 : gradVec v z 1 = -(gradVec u (T z) 1) := by
      show fderiv ℝ v z (EuclideanSpace.single 1 1) = -(fderiv ℝ u (T z) (EuclideanSpace.single 1 1))
      rw [hfv.fderiv]
      simp [hT_e1]
    rw [fluxVec, fluxVec, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord,
      Fin.sum_univ_two, Fin.sum_univ_two, hg0, hg1, ← hA_10 z, ← hA_11 z]
    ring
  have hv_sol : IsClassicalEllipticSol A (Metric.ball (0 : Euc 2) R) v := by
    refine ⟨hv_smooth_ball, ?_⟩
    intro y hy
    have hTy : T y ∈ Metric.ball (0 : Euc 2) R := hT_mem_ball hy
    have hu_Ty : ContDiffAt ℝ 2 u (T y) :=
      (hu_sol.1.contDiffAt (Metric.isOpen_ball.mem_nhds hTy)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hflux_u_diff : ∀ i : Fin 2, DifferentiableAt ℝ (fun z => fluxVec A u z i) (T y) := by
      intro i
      have hfun : (fun z : Euc 2 => fluxVec A u z i) = fun z =>
          A z i 0 * fderiv ℝ u z (EuclideanSpace.single 0 1) +
          A z i 1 * fderiv ℝ u z (EuclideanSpace.single 1 1) := by
        funext z
        rw [fluxVec, toEuclideanLin_apply_coord, Fin.sum_univ_two]
        simp [gradVec]
      rw [hfun]
      have hA0 : DifferentiableAt ℝ (fun z => A z i 0) (T y) :=
        (hA_smooth i 0).differentiable (by first | simp | exact WithTop.coe_le_coe.mpr le_top) (T y)
      have hA1 : DifferentiableAt ℝ (fun z => A z i 1) (T y) :=
        (hA_smooth i 1).differentiable (by first | simp | exact WithTop.coe_le_coe.mpr le_top) (T y)
      have hg0 : DifferentiableAt ℝ (fun z => fderiv ℝ u z (EuclideanSpace.single 0 1)) (T y) :=
        (hasFDerivAt_partial hu_Ty (EuclideanSpace.single 0 1)).differentiableAt
      have hg1 : DifferentiableAt ℝ (fun z => fderiv ℝ u z (EuclideanSpace.single 1 1)) (T y) :=
        (hasFDerivAt_partial hu_Ty (EuclideanSpace.single 1 1)).differentiableAt
      exact (hA0.mul hg0).add (hA1.mul hg1)
    have hev0 : (fun z => fluxVec A v z 0) =ᶠ[𝓝 y] (fun z => fluxVec A u (T z) 0) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      exact hflux_v_0 z hz
    have hev1 : (fun z => fluxVec A v z 1) =ᶠ[𝓝 y] (fun z => -(fluxVec A u (T z) 1)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      exact hflux_v_1 z hz
    have hd0 : fderiv ℝ (fun z => fluxVec A v z 0) y (EuclideanSpace.single 0 1) =
        -(fderiv ℝ (fun z => fluxVec A u z 0) (T y) (EuclideanSpace.single 0 1)) := by
      rw [hev0.fderiv_eq]
      have hcomp : HasFDerivAt (fun z => fluxVec A u (T z) 0) _ y :=
        (hflux_u_diff 0).hasFDerivAt.comp y T.hasFDerivAt
      rw [hcomp.fderiv]
      simp [hT_e0]
    have hd1 : fderiv ℝ (fun z => fluxVec A v z 1) y (EuclideanSpace.single 1 1) =
        -(fderiv ℝ (fun z => fluxVec A u z 1) (T y) (EuclideanSpace.single 1 1)) := by
      rw [hev1.fderiv_eq]
      have hcomp : HasFDerivAt (fun z => -(fluxVec A u (T z) 1)) _ y :=
        ((hflux_u_diff 1).hasFDerivAt.comp y T.hasFDerivAt).neg
      rw [hcomp.fderiv]
      simp [hT_e1]
    have hdiv_Ty : divVec (fluxVec A u) (T y) = 0 := hu_sol.2 (T y) hTy
    unfold divVec at hdiv_Ty ⊢
    rw [Fin.sum_univ_two] at hdiv_Ty ⊢
    rw [hd0, hd1]
    linarith
  have hv_bdry : ∀ y ∈ Metric.sphere (0 : Euc 2) R, u y = v y := by
    intro y hy
    have hTy := hT_mem_sphere hy
    simp only [v, hbdry y hy, hbdry (T y) hTy, hT0]
    ring
  have huv : ∀ y ∈ Metric.closedBall (0 : Euc 2) R, u y = v y :=
    dirichlet_ball_unique hR hA_smooth hA_ell hu_c hv_c hu_sol hv_sol hv_bdry
  have hodd : ∀ y ∈ Metric.closedBall (0 : Euc 2) R,
      u ((Matrix.toEuclideanLin (-reflS)) y) = -(u y) := by
    intro y hy
    have h := huv y hy
    change u y = -(u ((Matrix.toEuclideanLin (-reflS)) y)) at h
    linarith
  refine ⟨hodd, ?_⟩
  intro r hr hrR
  let eT : Euc 2 ≃ᵐ Euc 2 :=
    { toFun := T
      invFun := T
      left_inv := hT_invol
      right_inv := hT_invol
      measurable_toFun := T.continuous.measurable
      measurable_invFun := T.continuous.measurable }
  have hT_mp : MeasurePreserving eT volume volume := by
    refine ⟨eT.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply eT.measurable hs]
    have hpre : eT ⁻¹' s = (Matrix.toEuclideanLin (-reflS)) '' s := by
      ext y
      simp only [mem_preimage, mem_image]
      constructor
      · intro hy
        exact ⟨T y, hy, hT_invol y⟩
      · rintro ⟨z, hz, rfl⟩
        change T (T z) ∈ s
        rwa [hT_invol]
    rw [hpre, Measure.addHaar_image_linearMap volume (Matrix.toEuclideanLin (-reflS)) s]
    have hdet : LinearMap.det (Matrix.toEuclideanLin (-reflS)) = -1 := by
      have hlin : Matrix.toEuclideanLin (-reflS) =
          Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (-reflS) := rfl
      rw [hlin, LinearMap.det_toLin, Matrix.det_fin_two]
      simp [reflS]
    rw [hdet]
    simp
  have hpre_ball : eT ⁻¹' Metric.ball (0 : Euc 2) r = Metric.ball (0 : Euc 2) r := by
    ext y
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right]
    change ‖T y‖ < r ↔ ‖y‖ < r
    rw [hT_norm]
  have hchg : (∫ y in Metric.ball (0 : Euc 2) r, u (T y)) =
      ∫ y in Metric.ball (0 : Euc 2) r, u y := by
    have h := hT_mp.setIntegral_preimage_emb eT.measurableEmbedding u (Metric.ball (0 : Euc 2) r)
    rw [hpre_ball] at h
    exact h
  have hneg : (∫ y in Metric.ball (0 : Euc 2) r, u (T y)) =
      -(∫ y in Metric.ball (0 : Euc 2) r, u y) := by
    calc (∫ y in Metric.ball (0 : Euc 2) r, u (T y))
        = ∫ y in Metric.ball (0 : Euc 2) r, -(u y) := by
          refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
          have hyR : y ∈ Metric.closedBall (0 : Euc 2) R :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball hrR hy)
          exact hodd y hyR
      _ = -(∫ y in Metric.ball (0 : Euc 2) r, u y) := integral_neg u
  linarith

end AlmostPeriodicLipschitzFailure
