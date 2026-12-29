module
-- Copyright (C) the author 2026--now. See LICENSE.

public import AlmostPeriodicLipschitzFailure.Defs.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

open scoped ContDiff RealInnerProductSpace
open Filter MeasureTheory Set Topology

namespace AlmostPeriodicLipschitzFailure

/-!
# Lemma 3.2: Exact Scale-Invariant `D_6` Modes via Real Banach-Space Contraction / IFT

Given smooth `2π`-periodic polar matrix coefficients `a_rr, a_rθ, a_θθ : ℝ → ℝ` satisfying
reflection parities (`a_rr, a_θθ` even under `θ ↦ -θ` and `θ ↦ π - θ`; `a_rθ` odd under
both) and the uniform `C²` approximation estimates (3.5) with `a₀ ∈ [7/8, 9/8]`,
`c₁ ∈ [15/16, 17/16]`, and `η ∈ (0, η_*]`, this module constructs the twin exact
scale-invariant modes `(α⁺, ψ⁺)` and `(-α⁻, ψ⁻)` solving the angular pencil
`Q(±α^±) ψ^± = 0` (eq. 3.6) with all estimates of Lemma 3.2 (`lem:mode`), plus the
polar-to-Cartesian bridge proving `-div(Abar(θ) ∇(r^α ψ(θ))) = 0` on `ℝ² \ {0}`.
-/

/-- Reflection symmetry subspace `H_oe`: `2π`-periodic, even under `θ ↦ -θ`, odd under `θ ↦ π - θ`. -/
def IsOddEvenAngular (ψ : ℝ → ℝ) : Prop :=
  (∀ θ : ℝ, ψ (θ + 2 * Real.pi) = ψ θ) ∧
  (∀ θ : ℝ, ψ (-θ) = ψ θ) ∧
  (∀ θ : ℝ, ψ (Real.pi - θ) = -(ψ θ))

/-- The angular quadratic pencil `Q(α) ψ` (eq. 3.6):
`Q(α) ψ = -(a_θθ ψ')' - α ((a_rθ ψ)' + a_rθ ψ') - α² a_rr ψ`. -/
noncomputable def angularPencil (a_rr a_rθ a_θθ : ℝ → ℝ) (α : ℝ) (ψ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -(deriv (fun s => a_θθ s * deriv ψ s) θ)
  - α * (deriv (fun s => a_rθ s * ψ s) θ + a_rθ θ * deriv ψ θ)
  - α ^ 2 * a_rr θ * ψ θ

/-- Bundled twin modes produced by Lemma 3.2 (`lem:mode`). -/
structure ScaleInvariantModes (a_rr a_rθ a_θθ : ℝ → ℝ) (a₀ c₁ η C_star' : ℝ) where
  α_pos : ℝ
  α_neg : ℝ
  ψ_pos : ℝ → ℝ
  ψ_neg : ℝ → ℝ
  hα_pos_mem : α_pos ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)
  hα_neg_mem : α_neg ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)
  hψ_pos_smooth : ContDiff ℝ ∞ ψ_pos
  hψ_neg_smooth : ContDiff ℝ ∞ ψ_neg
  hψ_pos_oe : IsOddEvenAngular ψ_pos
  hψ_neg_oe : IsOddEvenAngular ψ_neg
  hQ_pos : ∀ θ : ℝ, angularPencil a_rr a_rθ a_θθ α_pos ψ_pos θ = 0
  hQ_neg : ∀ θ : ℝ, angularPencil a_rr a_rθ a_θθ (-α_neg) ψ_neg θ = 0
  hnorm_pos : (∫ θ in (0 : ℝ)..(2 * Real.pi), ψ_pos θ * Real.cos θ) = Real.pi
  hnorm_neg : (∫ θ in (0 : ℝ)..(2 * Real.pi), ψ_neg θ * Real.cos θ) = Real.pi
  hα_pos_est : |α_pos - (1 - (c₁ / a₀) * η)| ≤ C_star' * η ^ 2
  hα_neg_est : |α_neg - (1 - (c₁ / a₀) * η)| ≤ C_star' * η ^ 2
  hψ_pos_c2 : ∀ θ : ℝ,
    |ψ_pos θ - Real.cos θ| ≤ C_star' * η ^ 2 ∧
    |deriv ψ_pos θ + Real.sin θ| ≤ C_star' * η ^ 2 ∧
    |deriv (deriv ψ_pos) θ + Real.cos θ| ≤ C_star' * η ^ 2
  hψ_neg_c2 : ∀ θ : ℝ,
    |ψ_neg θ - Real.cos θ| ≤ C_star' * η ^ 2 ∧
    |deriv ψ_neg θ + Real.sin θ| ≤ C_star' * η ^ 2 ∧
    |deriv (deriv ψ_neg) θ + Real.cos θ| ≤ C_star' * η ^ 2
  hα_pos_gap : (1 / 2 : ℝ) * η ≤ 1 - α_pos ∧ 1 - α_pos ≤ 2 * η
  hα_neg_gap : (1 / 2 : ℝ) * η ≤ 1 - α_neg ∧ 1 - α_neg ≤ 2 * η
  hψ_pos_cmp : ∀ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
    (3 / 4 : ℝ) * Real.cos θ ≤ ψ_pos θ ∧ ψ_pos θ ≤ (5 / 4 : ℝ) * Real.cos θ
  hψ_neg_cmp : ∀ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
    (3 / 4 : ℝ) * Real.cos θ ≤ ψ_neg θ ∧ ψ_neg θ ≤ (5 / 4 : ℝ) * Real.cos θ

/-! ### Private Helpers: Periodicity, Reflection Symmetries, Integrals, and Uniform Limits -/

private lemma periodic_add_int_mul {α : Type*} {f : ℝ → α}
    (hper : ∀ θ : ℝ, f (θ + 2 * Real.pi) = f θ) (θ : ℝ) (k : ℤ) :
    f (θ + (k : ℝ) * (2 * Real.pi)) = f θ := by
  induction k with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    have h1 : θ + ((n : ℝ) + 1) * (2 * Real.pi) =
        (θ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
    rw [h1, hper]
    exact ih
  | pred n ih =>
    push_cast at ih ⊢
    have h1 : θ + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
        θ + (-(n : ℝ)) * (2 * Real.pi) := by ring
    rw [← hper (θ + (-(n : ℝ) - 1) * (2 * Real.pi)), h1]
    exact ih

private lemma isOddEvenAngular_of_refl {f : ℝ → ℝ}
    (heven : ∀ θ, f (-θ) = f θ) (hodd : ∀ θ, f (Real.pi - θ) = -(f θ)) :
    IsOddEvenAngular f := by
  refine ⟨?_, heven, hodd⟩
  intro θ
  have h1 : θ + 2 * Real.pi = Real.pi - (-Real.pi - θ) := by ring
  have h2 : -(-Real.pi - θ) = Real.pi + θ := by ring
  have h3 : Real.pi + θ = Real.pi - (-θ) := by ring
  rw [h1, hodd, ← heven (-Real.pi - θ), h2, h3, hodd, neg_neg, heven]

private lemma isOddEvenAngular_zero : IsOddEvenAngular (fun _ : ℝ => (0 : ℝ)) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => by simp⟩

private lemma isOddEvenAngular_cos : IsOddEvenAngular Real.cos :=
  ⟨fun θ => Real.cos_add_two_pi θ, fun θ => Real.cos_neg θ, fun θ => Real.cos_pi_sub θ⟩

private lemma isOddEvenAngular_add {f g : ℝ → ℝ}
    (hf : IsOddEvenAngular f) (hg : IsOddEvenAngular g) :
    IsOddEvenAngular (fun θ => f θ + g θ) :=
  ⟨fun θ => by dsimp only; rw [hf.1, hg.1],
   fun θ => by dsimp only; rw [hf.2.1, hg.2.1],
   fun θ => by dsimp only; rw [hf.2.2, hg.2.2]; ring⟩

private lemma isOddEvenAngular_sub {f g : ℝ → ℝ}
    (hf : IsOddEvenAngular f) (hg : IsOddEvenAngular g) :
    IsOddEvenAngular (fun θ => f θ - g θ) :=
  ⟨fun θ => by dsimp only; rw [hf.1, hg.1],
   fun θ => by dsimp only; rw [hf.2.1, hg.2.1],
   fun θ => by dsimp only; rw [hf.2.2, hg.2.2]; ring⟩

private lemma isOddEvenAngular_smul {f : ℝ → ℝ} (c : ℝ) (hf : IsOddEvenAngular f) :
    IsOddEvenAngular (fun θ => c * f θ) :=
  ⟨fun θ => by dsimp only; rw [hf.1],
   fun θ => by dsimp only; rw [hf.2.1],
   fun θ => by dsimp only; rw [hf.2.2]; ring⟩

private lemma isOddEvenAngular_at_half_pi {f : ℝ → ℝ} (hf : IsOddEvenAngular f) :
    f (Real.pi / 2) = 0 := by
  have h := hf.2.2 (Real.pi / 2)
  have hsub : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
  rw [hsub] at h
  linarith

private lemma abs_le_of_refl_bound {f : ℝ → ℝ} {B : ℝ}
    (hper : ∀ θ, |f (θ + 2 * Real.pi)| = |f θ|)
    (hneg : ∀ θ, |f (-θ)| = |f θ|)
    (hpi : ∀ θ, |f (Real.pi - θ)| = |f θ|)
    (hB : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |f θ| ≤ B) :
    ∀ θ : ℝ, |f θ| ≤ B := by
  intro θ
  have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let t : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ : θ = t + (k : ℝ) * (2 * Real.pi) := by ring
  have hft : |f θ| = |f t| := by
    rw [hθ]
    exact periodic_add_int_mul (f := fun x => |f x|) hper t k
  have ht0 : 0 ≤ t := by
    dsimp [t, k]
    have hk : (⌊θ / (2 * Real.pi)⌋ : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
    have := (le_div_iff₀ h2pi).mp hk
    linarith
  have ht2pi : t < 2 * Real.pi := by
    dsimp [t, k]
    have hk : θ / (2 * Real.pi) < (⌊θ / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ h2pi).mp hk
    linarith
  rw [hft]
  by_cases h1 : t ≤ Real.pi / 2
  · exact hB t ⟨ht0, h1⟩
  · by_cases h2 : t ≤ Real.pi
    · rw [← hpi t]
      exact hB (Real.pi - t) ⟨by linarith, by linarith⟩
    · by_cases h3 : t ≤ 3 * Real.pi / 2
      · have heq : |f t| = |f (t - Real.pi)| := by
          rw [← hpi t, ← hneg (Real.pi - t)]
          ring_nf
        rw [heq]
        exact hB (t - Real.pi) ⟨by linarith, by linarith⟩
      · have heq : |f t| = |f (2 * Real.pi - t)| := by
          have hsub : t = (t - 2 * Real.pi) + 2 * Real.pi := by ring
          conv_lhs => rw [hsub]
          rw [hper, ← hneg (t - 2 * Real.pi)]
          ring_nf
        rw [heq]
        exact hB (2 * Real.pi - t) ⟨by linarith, by linarith⟩

private lemma deriv_symm_of_even_even {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hper : ∀ θ, f (θ + 2 * Real.pi) = f θ)
    (hneg : ∀ θ, f (-θ) = f θ)
    (hpi : ∀ θ, f (Real.pi - θ) = f θ) :
    ∀ θ : ℝ,
      deriv f (θ + 2 * Real.pi) = deriv f θ ∧
      deriv f (-θ) = -(deriv f θ) ∧
      deriv f (Real.pi - θ) = -(deriv f θ) := by
  intro θ
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun x => f (x + 2 * Real.pi)) (deriv f (θ + 2 * Real.pi) * 1) θ :=
      (hf (θ + 2 * Real.pi)).hasDerivAt.comp θ ((hasDerivAt_id θ).add_const (2 * Real.pi))
    have h2 : (fun x => f (x + 2 * Real.pi)) = f := funext hper
    rw [h2, mul_one] at h1
    exact h1.deriv.symm
  · have h1 : HasDerivAt (fun x => f (-x)) (deriv f (-θ) * (-1)) θ :=
      (hf (-θ)).hasDerivAt.comp θ (hasDerivAt_id θ).neg
    have h2 : (fun x => f (-x)) = f := funext hneg
    rw [h2] at h1
    linarith [h1.deriv]
  · have h1 : HasDerivAt (fun x => f (Real.pi - x)) (deriv f (Real.pi - θ) * (-1)) θ :=
      (hf (Real.pi - θ)).hasDerivAt.comp θ ((hasDerivAt_id θ).const_sub Real.pi)
    have h2 : (fun x => f (Real.pi - x)) = f := funext hpi
    rw [h2] at h1
    linarith [h1.deriv]

private lemma deriv_symm_of_odd_odd {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hper : ∀ θ, f (θ + 2 * Real.pi) = f θ)
    (hneg : ∀ θ, f (-θ) = -(f θ))
    (hpi : ∀ θ, f (Real.pi - θ) = -(f θ)) :
    ∀ θ : ℝ,
      deriv f (θ + 2 * Real.pi) = deriv f θ ∧
      deriv f (-θ) = deriv f θ ∧
      deriv f (Real.pi - θ) = deriv f θ := by
  intro θ
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun x => f (x + 2 * Real.pi)) (deriv f (θ + 2 * Real.pi) * 1) θ :=
      (hf (θ + 2 * Real.pi)).hasDerivAt.comp θ ((hasDerivAt_id θ).add_const (2 * Real.pi))
    have h2 : (fun x => f (x + 2 * Real.pi)) = f := funext hper
    rw [h2, mul_one] at h1
    exact h1.deriv.symm
  · have h1 : HasDerivAt (fun x => f (-x)) (deriv f (-θ) * (-1)) θ :=
      (hf (-θ)).hasDerivAt.comp θ (hasDerivAt_id θ).neg
    have h2 : (fun x => f (-x)) = fun x => -(f x) := funext hneg
    rw [h2] at h1
    have h3 : HasDerivAt (fun x => -(f x)) (-(deriv f θ)) θ := (hf θ).hasDerivAt.neg
    linarith [h1.unique h3]
  · have h1 : HasDerivAt (fun x => f (Real.pi - x)) (deriv f (Real.pi - θ) * (-1)) θ :=
      (hf (Real.pi - θ)).hasDerivAt.comp θ ((hasDerivAt_id θ).const_sub Real.pi)
    have h2 : (fun x => f (Real.pi - x)) = fun x => -(f x) := funext hpi
    rw [h2] at h1
    have h3 : HasDerivAt (fun x => -(f x)) (-(deriv f θ)) θ := (hf θ).hasDerivAt.neg
    linarith [h1.unique h3]

private lemma deriv_symm_of_oe {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hoe : IsOddEvenAngular f) :
    ∀ θ : ℝ,
      deriv f (θ + 2 * Real.pi) = deriv f θ ∧
      deriv f (-θ) = -(deriv f θ) ∧
      deriv f (Real.pi - θ) = deriv f θ := by
  intro θ
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun x => f (x + 2 * Real.pi)) (deriv f (θ + 2 * Real.pi) * 1) θ :=
      (hf (θ + 2 * Real.pi)).hasDerivAt.comp θ ((hasDerivAt_id θ).add_const (2 * Real.pi))
    have h2 : (fun x => f (x + 2 * Real.pi)) = f := funext hoe.1
    rw [h2, mul_one] at h1
    exact h1.deriv.symm
  · have h1 : HasDerivAt (fun x => f (-x)) (deriv f (-θ) * (-1)) θ :=
      (hf (-θ)).hasDerivAt.comp θ (hasDerivAt_id θ).neg
    have h2 : (fun x => f (-x)) = f := funext hoe.2.1
    rw [h2] at h1
    linarith [h1.deriv]
  · have h1 : HasDerivAt (fun x => f (Real.pi - x)) (deriv f (Real.pi - θ) * (-1)) θ :=
      (hf (Real.pi - θ)).hasDerivAt.comp θ ((hasDerivAt_id θ).const_sub Real.pi)
    have h2 : (fun x => f (Real.pi - x)) = fun x => -(f x) := funext hoe.2.2
    rw [h2] at h1
    have h3 : HasDerivAt (fun x => -(f x)) (-(deriv f θ)) θ := (hf θ).hasDerivAt.neg
    linarith [h1.unique h3]

private lemma hasDerivAt_integral_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun t => ∫ s in a..t, f s) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable a x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter
    hf.continuousAt

private lemma hasDerivAt_cos_sq_antideriv (s : ℝ) :
    HasDerivAt (fun t => t / 2 + Real.sin (2 * t) / 4) (Real.cos s * Real.cos s) s := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) s := by
    simpa using (hasDerivAt_id s).div_const (2 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * s) * 2) s := by
    have hmul : HasDerivAt (fun t : ℝ => 2 * t) (2 * 1) s := (hasDerivAt_id s).const_mul (2 : ℝ)
    have hcomp := (Real.hasDerivAt_sin (2 * s)).comp s hmul
    simpa [Function.comp_def] using hcomp
  have h3 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * s) * 2 / 4) s :=
    h2.div_const 4
  have h4 := h1.add h3
  convert h4 using 1
  rw [Real.cos_two_mul]
  ring

private lemma integral_cos_sq_half_pi :
    (∫ s in (0 : ℝ)..(Real.pi / 2), Real.cos s * Real.cos s) = Real.pi / 4 := by
  have hcont : Continuous (fun s => Real.cos s * Real.cos s) :=
    Real.continuous_cos.mul Real.continuous_cos
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_cos_sq_antideriv s) (hcont.intervalIntegrable _ _)]
  have hsin : Real.sin (2 * (Real.pi / 2)) = 0 := by
    have : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [this, Real.sin_pi]
  simp [hsin]
  ring

private lemma integral_cos_sq_two_pi :
    (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s * Real.cos s) = Real.pi := by
  have hcont : Continuous (fun s => Real.cos s * Real.cos s) :=
    Real.continuous_cos.mul Real.continuous_cos
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_cos_sq_antideriv s) (hcont.intervalIntegrable _ _)]
  have hsin : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi, Real.sin_two_pi]
  simp [hsin]

private lemma integral_two_pi_eq_four_mul_half_pi {f : ℝ → ℝ} (hf : Continuous f)
    (hper : ∀ θ, f (θ + 2 * Real.pi) = f θ)
    (hneg : ∀ θ, f (-θ) = f θ)
    (hpi : ∀ θ, f (Real.pi - θ) = f θ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) = 4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
  have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) =
      (∫ θ in (0 : ℝ)..Real.pi, f θ) + (∫ θ in Real.pi..(2 * Real.pi), f θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  have h2 : (∫ θ in Real.pi..(2 * Real.pi), f θ) = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    have hshift : (∫ θ in Real.pi..(2 * Real.pi), f θ) =
        ∫ θ in (Real.pi - 2 * Real.pi)..(2 * Real.pi - 2 * Real.pi), f (θ + 2 * Real.pi) := by
      rw [intervalIntegral.integral_comp_add_right]
      congr 1 <;> ring
    rw [hshift]
    simp_rw [hper]
    have ha : Real.pi - 2 * Real.pi = -Real.pi := by ring
    have hb : 2 * Real.pi - 2 * Real.pi = (0 : ℝ) := by ring
    rw [ha, hb]
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) (f := f)
    simp_rw [hneg] at hcomp
    simpa using hcomp.symm
  have h3 : (∫ θ in (0 : ℝ)..Real.pi, f θ) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ) + (∫ θ in (Real.pi / 2)..Real.pi, f θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  have h4 : (∫ θ in (Real.pi / 2)..Real.pi, f θ) = ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := Real.pi / 2)
      (d := Real.pi) f
    simp_rw [hpi] at hcomp
    have ha : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    have hb : Real.pi - (0 : ℝ) = Real.pi := by ring
    rw [ha, hb] at hcomp
    exact hcomp.symm
  linarith

private lemma pi_le_four : Real.pi ≤ 4 := by
  have harc1 : Real.arctan 1 = Real.pi / 4 := by
    rw [← Real.tan_pi_div_four]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hcont : Continuous (fun x : ℝ => (1 : ℝ) / (1 + x ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun x =>
      ne_of_gt (by positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => Real.hasDerivAt_arctan x) (hcont.intervalIntegrable 0 1)
  have hle : (∫ x in (0 : ℝ)..(1 : ℝ), (1 : ℝ) / (1 + x ^ 2)) ≤
      ∫ _ in (0 : ℝ)..(1 : ℝ), (1 : ℝ) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hcont.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
    intro x _
    rw [div_le_one (by positivity : (0 : ℝ) < 1 + x ^ 2)]
    linarith [sq_nonneg x]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    Real.arctan_zero, harc1] at hftc hle
  linarith

private lemma mul_le_sin_on_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) :
    (2 / Real.pi) * t ≤ Real.sin t := by
  let h : ℝ → ℝ := fun x => Real.sin x - (2 / Real.pi) * x
  let h' : ℝ → ℝ := fun x => Real.cos x - 2 / Real.pi
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (h' x) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ => (2 / Real.pi) * s) ((2 / Real.pi) * 1) x :=
      (hasDerivAt_id x).const_mul (2 / Real.pi)
    have h2 : HasDerivAt h (Real.cos x - (2 / Real.pi) * 1) x :=
      ((Real.hasDerivAt_sin x).sub h1).congr_of_eventuallyEq
        (Eventually.of_forall fun s => by simp [h])
    convert h2 using 1
    dsimp [h']
    ring
  have hh'_deriv : ∀ x : ℝ, HasDerivAt h' (-Real.sin x) x := by
    intro x
    exact ((Real.hasDerivAt_cos x).sub_const (2 / Real.pi)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [h'])
  have hh'_anti : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ Real.pi / 2 → h' y ≤ h' x := by
    intro x y hx hxy hy
    have hint : IntervalIntegrable (fun s => -Real.sin s) volume x y :=
      Real.continuous_sin.neg.intervalIntegrable x y
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hh'_deriv s) hint
    have hle : (∫ s in x..y, -Real.sin s) ≤ ∫ _ in x..y, (0 : ℝ) := by
      apply intervalIntegral.integral_mono_on hxy hint (continuous_const.intervalIntegrable x y)
      intro s hs
      have hs0 : 0 ≤ s := le_trans hx hs.1
      have hspi : s ≤ Real.pi := le_trans hs.2 (by linarith [Real.pi_pos])
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi hs0 hspi]
    simp only [intervalIntegral.integral_zero] at hle
    linarith
  have hh'_cont : Continuous h' := Real.continuous_cos.sub continuous_const
  have h_left : t * h' t ≤ h t := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hh_deriv s) (hh'_cont.intervalIntegrable 0 t)
    have hh0 : h 0 = 0 := by simp [h]
    have hle : (∫ _ in (0 : ℝ)..t, h' t) ≤ ∫ s in (0 : ℝ)..t, h' s := by
      apply intervalIntegral.integral_mono_on ht0 (continuous_const.intervalIntegrable 0 t)
        (hh'_cont.intervalIntegrable 0 t)
      intro s hs
      exact hh'_anti s t hs.1 hs.2 ht1
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    linarith
  have h_right : -(h t) ≤ (Real.pi / 2 - t) * h' t := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hh_deriv s) (hh'_cont.intervalIntegrable t (Real.pi / 2))
    have hhpi : h (Real.pi / 2) = 0 := by
      dsimp [h]
      rw [Real.sin_pi_div_two]
      have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp
      ring
    have hle : (∫ s in t..(Real.pi / 2), h' s) ≤ ∫ _ in t..(Real.pi / 2), h' t := by
      apply intervalIntegral.integral_mono_on ht1 (hh'_cont.intervalIntegrable t (Real.pi / 2))
        (continuous_const.intervalIntegrable t (Real.pi / 2))
      intro s hs
      exact hh'_anti t s ht0 hs.1 hs.2
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  have hcomb : 0 ≤ (Real.pi / 2) * h t := by
    have h1 : (Real.pi / 2 - t) * (t * h' t) ≤ (Real.pi / 2 - t) * h t :=
      mul_le_mul_of_nonneg_left h_left (by linarith)
    have h2 : t * (-(h t)) ≤ t * ((Real.pi / 2 - t) * h' t) :=
      mul_le_mul_of_nonneg_left h_right ht0
    nlinarith
  have hht : 0 ≤ h t := by nlinarith [Real.pi_pos]
  dsimp [h] at hht
  linarith

private lemma geom_cauchy_telescoping {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ n : ℕ, |f (n + 1) - f n| ≤ C * (1 / 2 : ℝ) ^ n) :
    ∀ k n : ℕ, |f (n + k) - f n| ≤ 2 * C * (1 / 2 : ℝ) ^ n := by
  intro k
  induction k with
  | zero =>
    intro n
    simp only [add_zero, sub_self, abs_zero]
    positivity
  | succ k ih =>
    intro n
    have h1 : f (n + (k + 1)) - f n = (f ((n + 1) + k) - f (n + 1)) + (f (n + 1) - f n) := by
      ring_nf
    rw [h1]
    have htri := abs_add_le (f ((n + 1) + k) - f (n + 1)) (f (n + 1) - f n)
    have hih := ih (n + 1)
    have hs := hstep n
    have hpow : 2 * C * (1 / 2 : ℝ) ^ (n + 1) = C * (1 / 2 : ℝ) ^ n := by
      rw [pow_succ]; ring
    rw [hpow] at hih
    linarith

private lemma uniform_limit_of_geom_cauchy {f : ℕ → ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hcont : ∀ n, Continuous (f n))
    (hstep : ∀ n θ, |f (n + 1) θ - f n θ| ≤ C * (1 / 2 : ℝ) ^ n) :
    ∃ limF : ℝ → ℝ,
      Continuous limF ∧
      (∀ θ, Tendsto (fun n => f n θ) atTop (𝓝 (limF θ))) ∧
      (∀ n θ, |limF θ - f n θ| ≤ 2 * C * (1 / 2 : ℝ) ^ n) := by
  have hex : ∀ θ : ℝ, ∃ L : ℝ, Tendsto (fun n => f n θ) atTop (𝓝 L) := by
    intro θ
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    by_cases hC0 : C = 0
    · refine ⟨0, fun m _ n _ => ?_⟩
      have hm : |f m θ - f 0 θ| ≤ 0 := by
        simpa [hC0] using geom_cauchy_telescoping (f := fun k => f k θ) hC (fun k => hstep k θ) m 0
      have hn : |f n θ - f 0 θ| ≤ 0 := by
        simpa [hC0] using geom_cauchy_telescoping (f := fun k => f k θ) hC (fun k => hstep k θ) n 0
      rw [Real.dist_eq]
      have hfm : f m θ = f 0 θ := by linarith [abs_le.mp hm]
      have hfn : f n θ = f 0 θ := by linarith [abs_le.mp hn]
      rw [hfm, hfn, sub_self, abs_zero]
      exact hε
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : 0 < 4 * C))
        (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hm' : |f m θ - f N θ| ≤ 2 * C * (1 / 2 : ℝ) ^ N := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
        exact geom_cauchy_telescoping (f := fun j => f j θ) hC (fun j => hstep j θ) k N
      have hn' : |f n θ - f N θ| ≤ 2 * C * (1 / 2 : ℝ) ^ N := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        exact geom_cauchy_telescoping (f := fun j => f j θ) hC (fun j => hstep j θ) k N
      rw [Real.dist_eq]
      have htri : |f m θ - f n θ| ≤ |f m θ - f N θ| + |f n θ - f N θ| := by
        have : f m θ - f n θ = (f m θ - f N θ) + (f N θ - f n θ) := by ring
        rw [this]
        simpa [abs_sub_comm] using abs_add_le (f m θ - f N θ) (f N θ - f n θ)
      have h4C : 4 * C * (1 / 2 : ℝ) ^ N < ε := by
        have := (lt_div_iff₀ (by positivity : 0 < 4 * C)).mp hN
        linarith
      linarith
  choose limF hlim using hex
  have hbound : ∀ n θ, |limF θ - f n θ| ≤ 2 * C * (1 / 2 : ℝ) ^ n := by
    intro n θ
    have ht : Tendsto (fun k => |f (n + k) θ - f n θ|) atTop (𝓝 |limF θ - f n θ|) := by
      have hshift : Tendsto (fun k => f (n + k) θ) atTop (𝓝 (limF θ)) := by
        simpa only [Function.comp_def, Nat.add_comm] using (hlim θ).comp (tendsto_add_atTop_nat n)
      exact (hshift.sub tendsto_const_nhds).abs
    exact le_of_tendsto ht (Eventually.of_forall fun k =>
      geom_cauchy_telescoping (f := fun j => f j θ) hC (fun j => hstep j θ) k n)
  have hcontLim : Continuous limF := by
    rw [Metric.continuous_iff]
    intro x ε hε
    have hden : 0 < 6 * (C + 1) := by linarith
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hden)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have herr : 2 * C * (1 / 2 : ℝ) ^ N < ε / 3 := by
      have h1 : (1 / 2 : ℝ) ^ N * (6 * (C + 1)) < ε := (lt_div_iff₀ hden).mp hN
      have hpow : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
      nlinarith
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuous_iff.mp (hcont N) x (ε / 3) (by linarith)
    refine ⟨δ, hδpos, fun y hy => ?_⟩
    have hxy := hδ y hy
    rw [Real.dist_eq] at hxy ⊢
    have h1 := hbound N y
    have h2 := hbound N x
    have htri : |limF y - limF x| ≤
        |limF y - f N y| + |f N y - f N x| + |limF x - f N x| := by
      have : limF y - limF x = (limF y - f N y) + (f N y - f N x) + (-(limF x - f N x)) := by ring
      rw [this]
      have ha := abs_add_le ((limF y - f N y) + (f N y - f N x)) (-(limF x - f N x))
      have hb := abs_add_le (limF y - f N y) (f N y - f N x)
      rw [abs_neg] at ha
      linarith
    linarith
  exact ⟨limF, hcontLim, hlim, hbound⟩

private lemma hasDerivAt_of_geom_uniform_limit {u u' : ℕ → ℝ → ℝ} {uLim u'Lim : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hu'cont : ∀ n, Continuous (u' n))
    (hu'Lim_cont : Continuous u'Lim)
    (hderiv : ∀ n θ, HasDerivAt (u n) (u' n θ) θ)
    (huLim : ∀ θ, Tendsto (fun n => u n θ) atTop (𝓝 (uLim θ)))
    (hu'bound : ∀ n θ, |u'Lim θ - u' n θ| ≤ B * (1 / 2 : ℝ) ^ n) :
    ∀ θ, HasDerivAt uLim (u'Lim θ) θ := by
  have hint_eq : ∀ θ : ℝ, uLim θ - uLim 0 = ∫ s in (0 : ℝ)..θ, u'Lim s := by
    intro θ
    have hftc : ∀ n : ℕ, u n θ - u n 0 = ∫ s in (0 : ℝ)..θ, u' n s := fun n =>
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv n s) ((hu'cont n).intervalIntegrable 0 θ)).symm
    have hL : Tendsto (fun n => u n θ - u n 0) atTop (𝓝 (uLim θ - uLim 0)) :=
      (huLim θ).sub (huLim 0)
    have hR : Tendsto (fun n => ∫ s in (0 : ℝ)..θ, u' n s) atTop
        (𝓝 (∫ s in (0 : ℝ)..θ, u'Lim s)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hden : 0 < (B + 1) * (|θ| + 1) :=
        mul_pos (by linarith) (by linarith [abs_nonneg θ])
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hden)
        (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hsub : (∫ s in (0 : ℝ)..θ, u' n s) - (∫ s in (0 : ℝ)..θ, u'Lim s) =
          ∫ s in (0 : ℝ)..θ, (u' n s - u'Lim s) :=
        (intervalIntegral.integral_sub ((hu'cont n).intervalIntegrable 0 θ)
          (hu'Lim_cont.intervalIntegrable 0 θ)).symm
      rw [hsub, ← Real.norm_eq_abs]
      have hle : ‖∫ s in (0 : ℝ)..θ, (u' n s - u'Lim s)‖ ≤
          (B * (1 / 2 : ℝ) ^ n) * |θ - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro s _
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact hu'bound n s
      have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have hlt : (1 / 2 : ℝ) ^ N * ((B + 1) * (|θ| + 1)) < ε :=
        (lt_div_iff₀ (by positivity : 0 < (B + 1) * (|θ| + 1))).mp hN
      have hθ0 : |θ - 0| = |θ| := by simp
      rw [hθ0] at hle
      have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
      have hnonnegN : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
      have h1 : B * (1 / 2 : ℝ) ^ n * |θ| ≤ B * (1 / 2 : ℝ) ^ N * |θ| := by
        have := mul_le_mul_of_nonneg_left hpow_le hB
        exact mul_le_mul_of_nonneg_right this (abs_nonneg θ)
      have h2 : B * (1 / 2 : ℝ) ^ N * |θ| ≤ (1 / 2 : ℝ) ^ N * ((B + 1) * (|θ| + 1)) := by
        nlinarith [abs_nonneg θ]
      linarith
    have hL' : Tendsto (fun n => ∫ s in (0 : ℝ)..θ, u' n s) atTop (𝓝 (uLim θ - uLim 0)) := by
      simpa only [hftc] using hL
    exact tendsto_nhds_unique hL' hR
  intro θ
  have hfun : uLim = fun t => (∫ s in (0 : ℝ)..t, u'Lim s) + uLim 0 := by
    funext t
    linarith [hint_eq t]
  rw [hfun]
  simpa using (hasDerivAt_integral_of_continuous hu'Lim_cont 0 θ).add_const (uLim 0)

/-! ### Private Helpers: Green's Operator `greenOp` for `u'' + u = -g` on `H_oe` -/

private noncomputable def projCos (h : ℝ → ℝ) : ℝ :=
  (4 / Real.pi) * ∫ s in (0 : ℝ)..(Real.pi / 2), h s * Real.cos s

private noncomputable def greenIc (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..θ, g s * Real.cos s

private noncomputable def greenIs (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..θ, g s * Real.sin s

private noncomputable def greenRaw (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -Real.sin θ * greenIc g θ + Real.cos θ * greenIs g θ

private noncomputable def greenRawDeriv (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -Real.cos θ * greenIc g θ - Real.sin θ * greenIs g θ

private noncomputable def greenOp (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  greenRaw g θ - projCos (greenRaw g) * Real.cos θ

private noncomputable def greenOpDeriv (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  greenRawDeriv g θ + projCos (greenRaw g) * Real.sin θ

private lemma projCos_abs_le {h : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |h s| ≤ M) :
    |projCos h| ≤ 2 * M := by
  dsimp [projCos]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / Real.pi), ← Real.norm_eq_abs]
  have hint : ‖∫ s in (0 : ℝ)..(Real.pi / 2), h s * Real.cos s‖ ≤ M * |Real.pi / 2 - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    have hmem : s ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
      have hpi : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
      rw [Set.uIoc_of_le hpi] at hs
      exact ⟨le_of_lt hs.1, hs.2⟩
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |h s| * |Real.cos s| ≤ M * 1 :=
        mul_le_mul (hbound s hmem) (Real.abs_cos_le_one s) (abs_nonneg _) hM
      _ = M := mul_one M
  have habs : |Real.pi / 2 - (0 : ℝ)| = Real.pi / 2 := by
    rw [sub_zero, abs_of_pos (by linarith [Real.pi_pos])]
  rw [habs] at hint
  have hmul := mul_le_mul_of_nonneg_left hint (by positivity : (0 : ℝ) ≤ 4 / Real.pi)
  have hsimp : (4 / Real.pi) * (M * (Real.pi / 2)) = 2 * M := by
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp
    ring
  linarith

private lemma projCos_sub_orth {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ s in (0 : ℝ)..(Real.pi / 2), (h s - projCos h * Real.cos s) * Real.cos s) = 0 := by
  have heq : (fun s => (h s - projCos h * Real.cos s) * Real.cos s) =
      fun s => h s * Real.cos s - projCos h * (Real.cos s * Real.cos s) := by
    funext s; ring
  have hi1 : IntervalIntegrable (fun s => h s * Real.cos s) volume 0 (Real.pi / 2) :=
    (hh.mul Real.continuous_cos).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s => projCos h * (Real.cos s * Real.cos s))
      volume 0 (Real.pi / 2) :=
    (continuous_const.mul (Real.continuous_cos.mul Real.continuous_cos)).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, integral_cos_sq_half_pi]
  dsimp [projCos]
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp
  ring

private lemma greenRaw_hasDerivAt {g : ℝ → ℝ} (hg : Continuous g) (θ : ℝ) :
    HasDerivAt (greenRaw g) (greenRawDeriv g θ) θ := by
  have h1 : HasDerivAt (fun t => -Real.sin t) (-Real.cos θ) θ := (Real.hasDerivAt_sin θ).neg
  have h2 : HasDerivAt (greenIc g) (g θ * Real.cos θ) θ :=
    hasDerivAt_integral_of_continuous (hg.mul Real.continuous_cos) 0 θ
  have h3 : HasDerivAt Real.cos (-Real.sin θ) θ := Real.hasDerivAt_cos θ
  have h4 : HasDerivAt (greenIs g) (g θ * Real.sin θ) θ :=
    hasDerivAt_integral_of_continuous (hg.mul Real.continuous_sin) 0 θ
  have h5 : HasDerivAt (greenRaw g) _ θ :=
    ((h1.mul h2).add (h3.mul h4)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [greenRaw])
  convert h5 using 1
  dsimp [greenRawDeriv]
  ring

private lemma greenRawDeriv_hasDerivAt {g : ℝ → ℝ} (hg : Continuous g) (θ : ℝ) :
    HasDerivAt (greenRawDeriv g) (-greenRaw g θ - g θ) θ := by
  have h1 : HasDerivAt (fun t => -Real.cos t) (Real.sin θ) θ := by
    have h0 : HasDerivAt (fun t => -Real.cos t) (-(-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).neg.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp)
    rwa [neg_neg] at h0
  have h2 : HasDerivAt (greenIc g) (g θ * Real.cos θ) θ :=
    hasDerivAt_integral_of_continuous (hg.mul Real.continuous_cos) 0 θ
  have h3 : HasDerivAt Real.sin (Real.cos θ) θ := Real.hasDerivAt_sin θ
  have h4 : HasDerivAt (greenIs g) (g θ * Real.sin θ) θ :=
    hasDerivAt_integral_of_continuous (hg.mul Real.continuous_sin) 0 θ
  have h5 : HasDerivAt (greenRawDeriv g) _ θ :=
    ((h1.mul h2).sub (h3.mul h4)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [greenRawDeriv])
  convert h5 using 1
  dsimp [greenRaw]
  calc -(-Real.sin θ * greenIc g θ + Real.cos θ * greenIs g θ) - g θ
      = -(-Real.sin θ * greenIc g θ + Real.cos θ * greenIs g θ) -
          (Real.sin θ ^ 2 + Real.cos θ ^ 2) * g θ := by rw [Real.sin_sq_add_cos_sq, one_mul]
    _ = Real.sin θ * greenIc g θ + -Real.cos θ * (g θ * Real.cos θ) -
          (Real.cos θ * greenIs g θ + Real.sin θ * (g θ * Real.sin θ)) := by ring

private lemma greenOp_hasDerivAt {g : ℝ → ℝ} (hg : Continuous g) (θ : ℝ) :
    HasDerivAt (greenOp g) (greenOpDeriv g θ) θ := by
  have h1 := greenRaw_hasDerivAt hg θ
  have h2 : HasDerivAt (fun t => projCos (greenRaw g) * Real.cos t)
      (projCos (greenRaw g) * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).const_mul (projCos (greenRaw g))
  have h3 : HasDerivAt (greenOp g) _ θ :=
    (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [greenOp])
  convert h3 using 1
  dsimp [greenOpDeriv]
  ring

private lemma greenOpDeriv_hasDerivAt {g : ℝ → ℝ} (hg : Continuous g) (θ : ℝ) :
    HasDerivAt (greenOpDeriv g) (-greenOp g θ - g θ) θ := by
  have h1 := greenRawDeriv_hasDerivAt hg θ
  have h2 : HasDerivAt (fun t => projCos (greenRaw g) * Real.sin t)
      (projCos (greenRaw g) * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (projCos (greenRaw g))
  have h3 : HasDerivAt (greenOpDeriv g) _ θ :=
    (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [greenOpDeriv])
  convert h3 using 1
  dsimp [greenOp]
  ring

private lemma greenOp_continuous {g : ℝ → ℝ} (hg : Continuous g) : Continuous (greenOp g) :=
  continuous_iff_continuousAt.mpr fun θ => (greenOp_hasDerivAt hg θ).continuousAt

private lemma greenOpDeriv_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (greenOpDeriv g) :=
  continuous_iff_continuousAt.mpr fun θ => (greenOpDeriv_hasDerivAt hg θ).continuousAt

private lemma greenOp_orth {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ s in (0 : ℝ)..(Real.pi / 2), greenOp g s * Real.cos s) = 0 := by
  have hcont : Continuous (greenRaw g) :=
    continuous_iff_continuousAt.mpr fun θ => (greenRaw_hasDerivAt hg θ).continuousAt
  exact projCos_sub_orth hcont

private lemma greenIc_neg {g : ℝ → ℝ} (hneg : ∀ θ, g (-θ) = g θ) (θ : ℝ) :
    greenIc g (-θ) = -(greenIc g θ) := by
  dsimp [greenIc]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := θ)
    (f := fun s => g s * Real.cos s)
  have hfn : (fun x => g (-x) * Real.cos (-x)) = fun x => g x * Real.cos x := by
    funext x; rw [hneg x, Real.cos_neg]
  rw [hfn, neg_zero] at hcomp
  rw [intervalIntegral.integral_symm (-θ) 0, ← hcomp]

private lemma greenIs_neg {g : ℝ → ℝ} (hneg : ∀ θ, g (-θ) = g θ) (θ : ℝ) :
    greenIs g (-θ) = greenIs g θ := by
  dsimp [greenIs]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := θ)
    (f := fun s => g s * Real.sin s)
  have hfn : (fun x => g (-x) * Real.sin (-x)) = fun x => -(g x * Real.sin x) := by
    funext x; rw [hneg x, Real.sin_neg]; ring
  rw [hfn, intervalIntegral.integral_neg, neg_zero] at hcomp
  rw [intervalIntegral.integral_symm (-θ) 0, ← hcomp, neg_neg]

private lemma greenIc_pi_sub {g : ℝ → ℝ} (hg : Continuous g)
    (hodd : ∀ θ, g (Real.pi - θ) = -(g θ))
    (horth : (∫ s in (0 : ℝ)..(Real.pi / 2), g s * Real.cos s) = 0) (θ : ℝ) :
    greenIc g (Real.pi - θ) = -(greenIc g θ) := by
  have hsub : ∀ t : ℝ, (∫ s in (Real.pi - t)..Real.pi, g s * Real.cos s) = greenIc g t := by
    intro t
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t) (d := Real.pi)
      (fun s => g s * Real.cos s)
    have hfn : (fun x => g (Real.pi - x) * Real.cos (Real.pi - x)) = fun x => g x * Real.cos x := by
      funext x; rw [hodd x, Real.cos_pi_sub]; ring
    rw [hfn, sub_zero] at hcomp
    exact hcomp.symm
  have hsplit : ∀ t : ℝ, greenIc g (Real.pi - t) + greenIc g t = greenIc g Real.pi := by
    intro t
    rw [← hsub t]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hg.mul Real.continuous_cos).intervalIntegrable _ _)
      ((hg.mul Real.continuous_cos).intervalIntegrable _ _)
  have hpi0 : greenIc g Real.pi = 0 := by
    have h := hsplit (Real.pi / 2)
    have heq : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [heq] at h
    dsimp [greenIc] at h ⊢
    linarith
  linarith [hsplit θ]

private lemma greenIs_pi_sub {g : ℝ → ℝ} (hg : Continuous g)
    (hodd : ∀ θ, g (Real.pi - θ) = -(g θ)) (θ : ℝ) :
    greenIs g (Real.pi - θ) = greenIs g θ := by
  have hsub : ∀ t : ℝ, (∫ s in (Real.pi - t)..Real.pi, g s * Real.sin s) = -(greenIs g t) := by
    intro t
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t) (d := Real.pi)
      (fun s => g s * Real.sin s)
    have hfn : (fun x => g (Real.pi - x) * Real.sin (Real.pi - x)) = fun x => -(g x * Real.sin x) := by
      funext x; rw [hodd x, Real.sin_pi_sub]; ring
    rw [hfn, intervalIntegral.integral_neg, sub_zero] at hcomp
    exact hcomp.symm
  have hsplit : ∀ t : ℝ, greenIs g (Real.pi - t) - greenIs g t = greenIs g Real.pi := by
    intro t
    have hi1 : IntervalIntegrable (fun s => g s * Real.sin s) volume 0 (Real.pi - t) :=
      (hg.mul Real.continuous_sin).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun s => g s * Real.sin s) volume (Real.pi - t) Real.pi :=
      (hg.mul Real.continuous_sin).intervalIntegrable _ _
    have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    rw [hsub t] at hadj
    dsimp [greenIs] at hadj ⊢
    linarith
  have hpi0 : greenIs g Real.pi = 0 := by
    have h := hsplit (Real.pi / 2)
    have heq : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [heq] at h
    linarith
  linarith [hsplit θ]

private lemma greenOp_oe {g : ℝ → ℝ} (hg : Continuous g) (hoe : IsOddEvenAngular g)
    (horth : (∫ s in (0 : ℝ)..(Real.pi / 2), g s * Real.cos s) = 0) :
    IsOddEvenAngular (greenOp g) := by
  have hraw : IsOddEvenAngular (greenRaw g) := by
    apply isOddEvenAngular_of_refl
    · intro θ
      dsimp [greenRaw]
      rw [Real.sin_neg, Real.cos_neg, greenIc_neg hoe.2.1 θ, greenIs_neg hoe.2.1 θ]
      ring
    · intro θ
      dsimp [greenRaw]
      rw [Real.sin_pi_sub, Real.cos_pi_sub, greenIc_pi_sub hg hoe.2.2 horth θ,
        greenIs_pi_sub hg hoe.2.2 θ]
      ring
  exact isOddEvenAngular_sub hraw (isOddEvenAngular_smul _ isOddEvenAngular_cos)

private lemma greenOp_bounds {g : ℝ → ℝ} {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg : Continuous g) (hoe : IsOddEvenAngular g)
    (horth : (∫ s in (0 : ℝ)..(Real.pi / 2), g s * Real.cos s) = 0)
    (hbound : ∀ θ : ℝ, |g θ| ≤ M_g) :
    ∀ θ : ℝ, |greenOp g θ| ≤ 12 * M_g ∧ |greenOpDeriv g θ| ≤ 12 * M_g := by
  have hIc_Icc : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |greenIc g θ| ≤ (Real.pi / 2) * M_g := by
    intro θ hθ
    dsimp [greenIc]
    rw [← Real.norm_eq_abs]
    have hle : ‖∫ s in (0 : ℝ)..θ, g s * Real.cos s‖ ≤ M_g * |θ - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s _
      rw [Real.norm_eq_abs, abs_mul]
      calc |g s| * |Real.cos s| ≤ M_g * 1 :=
            mul_le_mul (hbound s) (Real.abs_cos_le_one s) (abs_nonneg _) hMg
        _ = M_g := mul_one M_g
    rw [sub_zero, abs_of_nonneg hθ.1] at hle
    have := mul_le_mul_of_nonneg_left hθ.2 hMg
    linarith
  have hIs_Icc : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |greenIs g θ| ≤ (Real.pi / 2) * M_g := by
    intro θ hθ
    dsimp [greenIs]
    rw [← Real.norm_eq_abs]
    have hle : ‖∫ s in (0 : ℝ)..θ, g s * Real.sin s‖ ≤ M_g * |θ - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s _
      rw [Real.norm_eq_abs, abs_mul]
      calc |g s| * |Real.sin s| ≤ M_g * 1 :=
            mul_le_mul (hbound s) (Real.abs_sin_le_one s) (abs_nonneg _) hMg
        _ = M_g := mul_one M_g
    rw [sub_zero, abs_of_nonneg hθ.1] at hle
    have := mul_le_mul_of_nonneg_left hθ.2 hMg
    linarith
  have hraw_Icc : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |greenRaw g θ| ≤ Real.pi * M_g := by
    intro θ hθ
    dsimp [greenRaw]
    have htri := abs_add_le (-Real.sin θ * greenIc g θ) (Real.cos θ * greenIs g θ)
    rw [abs_mul, abs_neg, abs_mul] at htri
    have h1 : |Real.sin θ| * |greenIc g θ| ≤ 1 * ((Real.pi / 2) * M_g) :=
      mul_le_mul (Real.abs_sin_le_one θ) (hIc_Icc θ hθ) (abs_nonneg _) zero_le_one
    have h2 : |Real.cos θ| * |greenIs g θ| ≤ 1 * ((Real.pi / 2) * M_g) :=
      mul_le_mul (Real.abs_cos_le_one θ) (hIs_Icc θ hθ) (abs_nonneg _) zero_le_one
    linarith
  have hrawD_Icc : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |greenRawDeriv g θ| ≤ Real.pi * M_g := by
    intro θ hθ
    dsimp [greenRawDeriv]
    have htri := abs_sub (-Real.cos θ * greenIc g θ) (Real.sin θ * greenIs g θ)
    rw [abs_mul, abs_neg, abs_mul] at htri
    have h1 : |Real.cos θ| * |greenIc g θ| ≤ 1 * ((Real.pi / 2) * M_g) :=
      mul_le_mul (Real.abs_cos_le_one θ) (hIc_Icc θ hθ) (abs_nonneg _) zero_le_one
    have h2 : |Real.sin θ| * |greenIs g θ| ≤ 1 * ((Real.pi / 2) * M_g) :=
      mul_le_mul (Real.abs_sin_le_one θ) (hIs_Icc θ hθ) (abs_nonneg _) zero_le_one
    linarith
  have hproj : |projCos (greenRaw g)| ≤ 2 * (Real.pi * M_g) :=
    projCos_abs_le (by positivity) hraw_Icc
  have hu_Icc : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |greenOp g θ| ≤ 12 * M_g := by
    intro θ hθ
    dsimp [greenOp]
    have htri := abs_sub (greenRaw g θ) (projCos (greenRaw g) * Real.cos θ)
    rw [abs_mul] at htri
    have h1 : |projCos (greenRaw g)| * |Real.cos θ| ≤ (2 * (Real.pi * M_g)) * 1 :=
      mul_le_mul hproj (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)
    have hpi4 : Real.pi ≤ 4 := pi_le_four
    nlinarith [hraw_Icc θ hθ]
  have huD_Icc : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |greenOpDeriv g θ| ≤ 12 * M_g := by
    intro θ hθ
    dsimp [greenOpDeriv]
    have htri := abs_add_le (greenRawDeriv g θ) (projCos (greenRaw g) * Real.sin θ)
    rw [abs_mul] at htri
    have h1 : |projCos (greenRaw g)| * |Real.sin θ| ≤ (2 * (Real.pi * M_g)) * 1 :=
      mul_le_mul hproj (Real.abs_sin_le_one θ) (abs_nonneg _) (by positivity)
    have hpi4 : Real.pi ≤ 4 := pi_le_four
    nlinarith [hrawD_Icc θ hθ]
  have hu_oe := greenOp_oe hg hoe horth
  have hdiff : Differentiable ℝ (greenOp g) := fun θ => (greenOp_hasDerivAt hg θ).differentiableAt
  have hderiv_eq : deriv (greenOp g) = greenOpDeriv g :=
    funext fun θ => (greenOp_hasDerivAt hg θ).deriv
  have hD_symm := deriv_symm_of_oe hdiff hu_oe
  rw [hderiv_eq] at hD_symm
  intro θ
  constructor
  · exact abs_le_of_refl_bound
      (fun t => by rw [hu_oe.1 t])
      (fun t => by rw [hu_oe.2.1 t])
      (fun t => by rw [hu_oe.2.2 t, abs_neg])
      hu_Icc θ
  · exact abs_le_of_refl_bound
      (fun t => by rw [(hD_symm t).1])
      (fun t => by rw [(hD_symm t).2.1, abs_neg])
      (fun t => by rw [(hD_symm t).2.2])
      huD_Icc θ

private lemma projCos_sub {h₁ h₂ : ℝ → ℝ} (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) :
    projCos (fun s => h₁ s - h₂ s) = projCos h₁ - projCos h₂ := by
  dsimp [projCos]
  have heq : (fun s => (h₁ s - h₂ s) * Real.cos s) = fun s => h₁ s * Real.cos s - h₂ s * Real.cos s := by
    funext s; ring
  have hi1 : IntervalIntegrable (fun s => h₁ s * Real.cos s) volume 0 (Real.pi / 2) :=
    (hh₁.mul Real.continuous_cos).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s => h₂ s * Real.cos s) volume 0 (Real.pi / 2) :=
    (hh₂.mul Real.continuous_cos).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_sub hi1 hi2]
  ring

private lemma greenOp_sub {g₁ g₂ : ℝ → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (θ : ℝ) :
    greenOp (fun s => g₁ s - g₂ s) θ = greenOp g₁ θ - greenOp g₂ θ ∧
    greenOpDeriv (fun s => g₁ s - g₂ s) θ = greenOpDeriv g₁ θ - greenOpDeriv g₂ θ := by
  have hIc : ∀ t, greenIc (fun s => g₁ s - g₂ s) t = greenIc g₁ t - greenIc g₂ t := by
    intro t
    dsimp [greenIc]
    have heq : (fun s => (g₁ s - g₂ s) * Real.cos s) =
        fun s => g₁ s * Real.cos s - g₂ s * Real.cos s := by funext s; ring
    have hi1 : IntervalIntegrable (fun s => g₁ s * Real.cos s) volume 0 t :=
      (hg₁.mul Real.continuous_cos).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun s => g₂ s * Real.cos s) volume 0 t :=
      (hg₂.mul Real.continuous_cos).intervalIntegrable _ _
    rw [heq, intervalIntegral.integral_sub hi1 hi2]
  have hIs : ∀ t, greenIs (fun s => g₁ s - g₂ s) t = greenIs g₁ t - greenIs g₂ t := by
    intro t
    dsimp [greenIs]
    have heq : (fun s => (g₁ s - g₂ s) * Real.sin s) =
        fun s => g₁ s * Real.sin s - g₂ s * Real.sin s := by funext s; ring
    have hi1 : IntervalIntegrable (fun s => g₁ s * Real.sin s) volume 0 t :=
      (hg₁.mul Real.continuous_sin).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun s => g₂ s * Real.sin s) volume 0 t :=
      (hg₂.mul Real.continuous_sin).intervalIntegrable _ _
    rw [heq, intervalIntegral.integral_sub hi1 hi2]
  have hraw : greenRaw (fun s => g₁ s - g₂ s) = fun t => greenRaw g₁ t - greenRaw g₂ t := by
    funext t; dsimp [greenRaw]; rw [hIc t, hIs t]; ring
  have hrawD : greenRawDeriv (fun s => g₁ s - g₂ s) θ = greenRawDeriv g₁ θ - greenRawDeriv g₂ θ := by
    dsimp [greenRawDeriv]; rw [hIc θ, hIs θ]; ring
  have hrc₁ : Continuous (greenRaw g₁) :=
    continuous_iff_continuousAt.mpr fun t => (greenRaw_hasDerivAt hg₁ t).continuousAt
  have hrc₂ : Continuous (greenRaw g₂) :=
    continuous_iff_continuousAt.mpr fun t => (greenRaw_hasDerivAt hg₂ t).continuousAt
  have hproj : projCos (greenRaw (fun s => g₁ s - g₂ s)) =
      projCos (greenRaw g₁) - projCos (greenRaw g₂) := by
    rw [hraw]; exact projCos_sub hrc₁ hrc₂
  constructor
  · dsimp [greenOp]
    rw [hproj, congrFun hraw θ]
    ring
  · dsimp [greenOpDeriv]
    rw [hproj, hrawD]
    ring

/-! ### Private Helpers: Smoothness Bootstrap and Single-Mode Construction -/

private lemma contDiff_infty_of_ode {ψ A B : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hψ_diff : Differentiable ℝ ψ)
    (hψ'_diff : Differentiable ℝ (deriv ψ))
    (hode : ∀ θ, deriv (deriv ψ) θ = A θ * deriv ψ θ + B θ * ψ θ) :
    ContDiff ℝ ∞ ψ := by
  rw [contDiff_infty]
  have hmain : ∀ n : ℕ, ContDiff ℝ n ψ ∧ ContDiff ℝ n (deriv ψ) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, contDiff_zero]
      exact ⟨hψ_diff.continuous, hψ'_diff.continuous⟩
    | succ k ih =>
      obtain ⟨hψk, hψ'k⟩ := ih
      have hψsucc : ContDiff ℝ (k + 1 : ℕ) ψ := by
        simpa [Nat.cast_add] using contDiff_succ_iff_deriv.mpr ⟨hψ_diff, by simp, hψ'k⟩
      have hAk : ContDiff ℝ k A := hA.of_le (by simp)
      have hBk : ContDiff ℝ k B := hB.of_le (by simp)
      have hψ''k : ContDiff ℝ k (deriv (deriv ψ)) := by
        have heq : deriv (deriv ψ) = fun θ => A θ * deriv ψ θ + B θ * ψ θ := funext hode
        rw [heq]
        exact (hAk.mul hψ'k).add (hBk.mul hψk)
      have hψ'succ : ContDiff ℝ (k + 1 : ℕ) (deriv ψ) := by
        simpa [Nat.cast_add] using contDiff_succ_iff_deriv.mpr ⟨hψ'_diff, by simp, hψ''k⟩
      exact ⟨hψsucc, hψ'succ⟩
  exact fun n => (hmain n).1

private lemma mode_F_bound
    {K η R α_rad lam : ℝ} {p₁ p₂ p₃ p₄ : ℝ → ℝ}
    (hK_pos : 0 < K) (hR_pos : 0 < R) (hR_le : R ≤ 1 / 4)
    (hα_gt : (4 / 5 : ℝ) < α_rad) (hα_lt : α_rad < 1)
    (hlam_gt : 1 < lam) (hlam_lt : lam < 2)
    (hp₁_b : ∀ θ, |p₁ θ| ≤ K * η ^ 2) (hp₂_b : ∀ θ, |p₂ θ| ≤ K * η ^ 2)
    (hp₃_b : ∀ θ, |p₃ θ| ≤ K * η ^ 2) (hp₄_b : ∀ θ, |p₄ θ| ≤ K * η ^ 2)
    {b : ℝ} {f f' : ℝ → ℝ}
    (hb : |b| ≤ R) (hf : ∀ θ, |f θ| ≤ R) (hf' : ∀ θ, |f' θ| ≤ R) (θ : ℝ) :
    |(p₁ θ + 2 * (α_rad + b) * p₂ θ) * (f' θ - Real.sin θ) +
     ((α_rad + b) * p₃ θ + (α_rad + b) ^ 2 * p₄ θ) * (Real.cos θ + f θ) +
     (2 * α_rad * b + b ^ 2) * lam * f θ +
     b ^ 2 * lam * Real.cos θ| ≤ 18 * K * η ^ 2 + 8 * R ^ 2 := by
  have hαb : |α_rad + b| ≤ 2 := by
    have := abs_add_le α_rad b
    rw [abs_of_pos (by linarith only [hα_gt] : 0 < α_rad)] at this
    linarith only [this, hα_lt, hb, hR_le]
  have hαb_sq : |(α_rad + b) ^ 2| ≤ 2 := by
    rw [abs_pow]
    have h1 : |α_rad + b| ≤ 5 / 4 := by
      have := abs_add_le α_rad b
      rw [abs_of_pos (by linarith only [hα_gt] : 0 < α_rad)] at this
      linarith only [this, hα_lt, hb, hR_le]
    nlinarith only [h1, abs_nonneg (α_rad + b)]
  have h1 : |(p₁ θ + 2 * (α_rad + b) * p₂ θ) * (f' θ - Real.sin θ)| ≤ 10 * K * η ^ 2 := by
    rw [abs_mul]
    have ha : |p₁ θ + 2 * (α_rad + b) * p₂ θ| ≤ 5 * K * η ^ 2 := by
      have htri := abs_add_le (p₁ θ) (2 * (α_rad + b) * p₂ θ)
      have hm : |2 * (α_rad + b) * p₂ θ| ≤ 4 * K * η ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := mul_le_mul hαb (hp₂_b θ) (abs_nonneg _) (by norm_num)
        nlinarith only [this]
      linarith only [htri, hm, hp₁_b θ]
    have hb' : |f' θ - Real.sin θ| ≤ 2 := by
      have htri := abs_sub (f' θ) (Real.sin θ)
      linarith only [htri, hf' θ, hR_le, Real.abs_sin_le_one θ]
    have := mul_le_mul ha hb' (abs_nonneg _) (by positivity)
    linarith only [this]
  have h2 : |((α_rad + b) * p₃ θ + (α_rad + b) ^ 2 * p₄ θ) * (Real.cos θ + f θ)| ≤ 8 * K * η ^ 2 := by
    rw [abs_mul]
    have ha : |(α_rad + b) * p₃ θ + (α_rad + b) ^ 2 * p₄ θ| ≤ 4 * K * η ^ 2 := by
      have htri := abs_add_le ((α_rad + b) * p₃ θ) ((α_rad + b) ^ 2 * p₄ θ)
      rw [abs_mul, abs_mul] at htri
      have hm1 := mul_le_mul hαb (hp₃_b θ) (abs_nonneg _) (by norm_num)
      have hm2 := mul_le_mul hαb_sq (hp₄_b θ) (abs_nonneg _) (by norm_num)
      linarith only [htri, hm1, hm2]
    have hb' : |Real.cos θ + f θ| ≤ 2 := by
      have htri := abs_add_le (Real.cos θ) (f θ)
      linarith only [htri, hf θ, hR_le, Real.abs_cos_le_one θ]
    have := mul_le_mul ha hb' (abs_nonneg _) (by positivity)
    linarith only [this]
  have h3 : |(2 * α_rad * b + b ^ 2) * lam * f θ| ≤ 6 * R ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith only [hlam_gt] : 0 < lam)]
    have ha : |2 * α_rad * b + b ^ 2| ≤ 3 * R := by
      have htri := abs_add_le (2 * α_rad * b) (b ^ 2)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by linarith only [hα_gt] : 0 < α_rad), abs_pow] at htri
      nlinarith only [htri, hα_lt, hb, hR_le, abs_nonneg b]
    have hm1 : |2 * α_rad * b + b ^ 2| * lam ≤ (3 * R) * 2 :=
      mul_le_mul ha (le_of_lt hlam_lt) (by positivity) (by positivity)
    have hm2 := mul_le_mul hm1 (hf θ) (abs_nonneg _) (by positivity)
    linarith only [hm2]
  have h4 : |b ^ 2 * lam * Real.cos θ| ≤ 2 * R ^ 2 := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by linarith only [hlam_gt] : 0 < lam)]
    have hb2 : |b| ^ 2 ≤ R ^ 2 := by nlinarith only [hb, abs_nonneg b]
    have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hm1 : |b| ^ 2 * lam ≤ R ^ 2 * 2 :=
      mul_le_mul hb2 (le_of_lt hlam_lt) (by positivity) (by positivity)
    have hm2 := mul_le_mul hm1 hcos (abs_nonneg _) (by positivity)
    linarith only [hm2]
  have ht1 := abs_add_le ((p₁ θ + 2 * (α_rad + b) * p₂ θ) * (f' θ - Real.sin θ) +
    ((α_rad + b) * p₃ θ + (α_rad + b) ^ 2 * p₄ θ) * (Real.cos θ + f θ) +
    (2 * α_rad * b + b ^ 2) * lam * f θ) (b ^ 2 * lam * Real.cos θ)
  have ht2 := abs_add_le ((p₁ θ + 2 * (α_rad + b) * p₂ θ) * (f' θ - Real.sin θ) +
    ((α_rad + b) * p₃ θ + (α_rad + b) ^ 2 * p₄ θ) * (Real.cos θ + f θ))
    ((2 * α_rad * b + b ^ 2) * lam * f θ)
  have ht3 := abs_add_le ((p₁ θ + 2 * (α_rad + b) * p₂ θ) * (f' θ - Real.sin θ))
    (((α_rad + b) * p₃ θ + (α_rad + b) ^ 2 * p₄ θ) * (Real.cos θ + f θ))
  linarith only [ht1, ht2, ht3, h1, h2, h3, h4]

private lemma mode_F_lip
    {K η R α_rad lam : ℝ} {p₁ p₂ p₃ p₄ : ℝ → ℝ}
    (hK_pos : 0 < K) (hR_pos : 0 < R) (hR_le : R ≤ 1 / 4)
    (hα_gt : (4 / 5 : ℝ) < α_rad) (hα_lt : α_rad < 1)
    (hlam_gt : 1 < lam) (hlam_lt : lam < 2)
    (hp₁_b : ∀ θ, |p₁ θ| ≤ K * η ^ 2) (hp₂_b : ∀ θ, |p₂ θ| ≤ K * η ^ 2)
    (hp₃_b : ∀ θ, |p₃ θ| ≤ K * η ^ 2) (hp₄_b : ∀ θ, |p₄ θ| ≤ K * η ^ 2)
    {b₁ b₂ δ : ℝ} {f₁ f₂ f₁' f₂' : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hb₁ : |b₁| ≤ R) (hb₂ : |b₂| ≤ R)
    (hf₁ : ∀ θ, |f₁ θ| ≤ R) (hf₂ : ∀ θ, |f₂ θ| ≤ R)
    (hf₁' : ∀ θ, |f₁' θ| ≤ R) (hf₂' : ∀ θ, |f₂' θ| ≤ R)
    (hdb : |b₁ - b₂| ≤ δ) (hdf : ∀ θ, |f₁ θ - f₂ θ| ≤ δ) (hdf' : ∀ θ, |f₁' θ - f₂' θ| ≤ δ)
    (θ : ℝ) :
    |((p₁ θ + 2 * (α_rad + b₁) * p₂ θ) * (f₁' θ - Real.sin θ) +
      ((α_rad + b₁) * p₃ θ + (α_rad + b₁) ^ 2 * p₄ θ) * (Real.cos θ + f₁ θ) +
      (2 * α_rad * b₁ + b₁ ^ 2) * lam * f₁ θ + b₁ ^ 2 * lam * Real.cos θ) -
     ((p₁ θ + 2 * (α_rad + b₂) * p₂ θ) * (f₂' θ - Real.sin θ) +
      ((α_rad + b₂) * p₃ θ + (α_rad + b₂) ^ 2 * p₄ θ) * (Real.cos θ + f₂ θ) +
      (2 * α_rad * b₂ + b₂ ^ 2) * lam * f₂ θ + b₂ ^ 2 * lam * Real.cos θ)| ≤
    (21 * K * η ^ 2 + 16 * R) * δ := by
  have hαb₂ : |α_rad + b₂| ≤ 2 := by
    have := abs_add_le α_rad b₂
    rw [abs_of_pos (by linarith only [hα_gt] : 0 < α_rad)] at this
    linarith only [this, hα_lt, hb₂, hR_le]
  have hαb₂_sq : |(α_rad + b₂) ^ 2| ≤ 2 := by
    rw [abs_pow]
    have h1 : |α_rad + b₂| ≤ 5 / 4 := by
      have := abs_add_le α_rad b₂
      rw [abs_of_pos (by linarith only [hα_gt] : 0 < α_rad)] at this
      linarith only [this, hα_lt, hb₂, hR_le]
    nlinarith only [h1, abs_nonneg (α_rad + b₂)]
  have hsum_αb : |2 * α_rad + b₁ + b₂| ≤ 3 := by
    have htri1 := abs_add_le (2 * α_rad + b₁) b₂
    have htri2 := abs_add_le (2 * α_rad) b₁
    rw [abs_of_pos (by linarith only [hα_gt] : 0 < 2 * α_rad)] at htri2
    linarith only [htri1, htri2, hα_lt, hb₁, hb₂, hR_le]
  have ht1 : |(p₁ θ + 2 * (α_rad + b₁) * p₂ θ) * (f₁' θ - Real.sin θ) -
      (p₁ θ + 2 * (α_rad + b₂) * p₂ θ) * (f₂' θ - Real.sin θ)| ≤ 9 * K * η ^ 2 * δ := by
    have hrew : (p₁ θ + 2 * (α_rad + b₁) * p₂ θ) * (f₁' θ - Real.sin θ) -
        (p₁ θ + 2 * (α_rad + b₂) * p₂ θ) * (f₂' θ - Real.sin θ) =
        2 * (b₁ - b₂) * p₂ θ * (f₁' θ - Real.sin θ) +
        (p₁ θ + 2 * (α_rad + b₂) * p₂ θ) * (f₁' θ - f₂' θ) := by ring
    rw [hrew]
    have htri := abs_add_le (2 * (b₁ - b₂) * p₂ θ * (f₁' θ - Real.sin θ))
      ((p₁ θ + 2 * (α_rad + b₂) * p₂ θ) * (f₁' θ - f₂' θ))
    have ha : |2 * (b₁ - b₂) * p₂ θ * (f₁' θ - Real.sin θ)| ≤ 4 * K * η ^ 2 * δ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hf1s : |f₁' θ - Real.sin θ| ≤ 2 := by
        have := abs_sub (f₁' θ) (Real.sin θ)
        linarith only [this, hf₁' θ, hR_le, Real.abs_sin_le_one θ]
      have hm1 : 2 * |b₁ - b₂| * |p₂ θ| ≤ 2 * δ * (K * η ^ 2) := by
        have := mul_le_mul hdb (hp₂_b θ) (abs_nonneg _) hδ
        linarith only [this]
      have hm2 := mul_le_mul hm1 hf1s (abs_nonneg _) (by positivity)
      linarith only [hm2]
    have hb : |(p₁ θ + 2 * (α_rad + b₂) * p₂ θ) * (f₁' θ - f₂' θ)| ≤ 5 * K * η ^ 2 * δ := by
      rw [abs_mul]
      have hp : |p₁ θ + 2 * (α_rad + b₂) * p₂ θ| ≤ 5 * K * η ^ 2 := by
        have htr := abs_add_le (p₁ θ) (2 * (α_rad + b₂) * p₂ θ)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htr
        have := mul_le_mul hαb₂ (hp₂_b θ) (abs_nonneg _) (by norm_num)
        linarith only [htr, this, hp₁_b θ]
      have := mul_le_mul hp (hdf' θ) (abs_nonneg _) (by positivity)
      linarith only [this]
    linarith only [htri, ha, hb]
  have ht2 : |((α_rad + b₁) * p₃ θ + (α_rad + b₁) ^ 2 * p₄ θ) * (Real.cos θ + f₁ θ) -
      ((α_rad + b₂) * p₃ θ + (α_rad + b₂) ^ 2 * p₄ θ) * (Real.cos θ + f₂ θ)| ≤
      12 * K * η ^ 2 * δ := by
    have hrew : ((α_rad + b₁) * p₃ θ + (α_rad + b₁) ^ 2 * p₄ θ) * (Real.cos θ + f₁ θ) -
        ((α_rad + b₂) * p₃ θ + (α_rad + b₂) ^ 2 * p₄ θ) * (Real.cos θ + f₂ θ) =
        ((b₁ - b₂) * p₃ θ + (b₁ - b₂) * (2 * α_rad + b₁ + b₂) * p₄ θ) * (Real.cos θ + f₁ θ) +
        ((α_rad + b₂) * p₃ θ + (α_rad + b₂) ^ 2 * p₄ θ) * (f₁ θ - f₂ θ) := by ring
    rw [hrew]
    have htri := abs_add_le
      (((b₁ - b₂) * p₃ θ + (b₁ - b₂) * (2 * α_rad + b₁ + b₂) * p₄ θ) * (Real.cos θ + f₁ θ))
      (((α_rad + b₂) * p₃ θ + (α_rad + b₂) ^ 2 * p₄ θ) * (f₁ θ - f₂ θ))
    have ha : |((b₁ - b₂) * p₃ θ + (b₁ - b₂) * (2 * α_rad + b₁ + b₂) * p₄ θ) * (Real.cos θ + f₁ θ)| ≤
        8 * K * η ^ 2 * δ := by
      rw [abs_mul]
      have hp : |(b₁ - b₂) * p₃ θ + (b₁ - b₂) * (2 * α_rad + b₁ + b₂) * p₄ θ| ≤ 4 * K * η ^ 2 * δ := by
        have htr := abs_add_le ((b₁ - b₂) * p₃ θ) ((b₁ - b₂) * (2 * α_rad + b₁ + b₂) * p₄ θ)
        rw [abs_mul, abs_mul, abs_mul] at htr
        have m1 : |b₁ - b₂| * |p₃ θ| ≤ δ * (K * η ^ 2) :=
          mul_le_mul hdb (hp₃_b θ) (abs_nonneg _) hδ
        have m2 : |b₁ - b₂| * |2 * α_rad + b₁ + b₂| ≤ δ * 3 :=
          mul_le_mul hdb hsum_αb (abs_nonneg _) hδ
        have m3 : |b₁ - b₂| * |2 * α_rad + b₁ + b₂| * |p₄ θ| ≤ (δ * 3) * (K * η ^ 2) :=
          mul_le_mul m2 (hp₄_b θ) (abs_nonneg _) (by positivity)
        linarith only [htr, m1, m3]
      have hcf : |Real.cos θ + f₁ θ| ≤ 2 := by
        have := abs_add_le (Real.cos θ) (f₁ θ)
        linarith only [this, hf₁ θ, hR_le, Real.abs_cos_le_one θ]
      have := mul_le_mul hp hcf (abs_nonneg _) (by positivity)
      linarith only [this]
    have hb : |((α_rad + b₂) * p₃ θ + (α_rad + b₂) ^ 2 * p₄ θ) * (f₁ θ - f₂ θ)| ≤ 4 * K * η ^ 2 * δ := by
      rw [abs_mul]
      have hp : |(α_rad + b₂) * p₃ θ + (α_rad + b₂) ^ 2 * p₄ θ| ≤ 4 * K * η ^ 2 := by
        have htr := abs_add_le ((α_rad + b₂) * p₃ θ) ((α_rad + b₂) ^ 2 * p₄ θ)
        rw [abs_mul, abs_mul] at htr
        have m1 := mul_le_mul hαb₂ (hp₃_b θ) (abs_nonneg _) (by norm_num)
        have m2 := mul_le_mul hαb₂_sq (hp₄_b θ) (abs_nonneg _) (by norm_num)
        linarith only [htr, m1, m2]
      have := mul_le_mul hp (hdf θ) (abs_nonneg _) (by positivity)
      linarith only [this]
    linarith only [htri, ha, hb]
  have ht3 : |(2 * α_rad * b₁ + b₁ ^ 2) * lam * f₁ θ - (2 * α_rad * b₂ + b₂ ^ 2) * lam * f₂ θ| ≤
      12 * R * δ := by
    have hrew : (2 * α_rad * b₁ + b₁ ^ 2) * lam * f₁ θ - (2 * α_rad * b₂ + b₂ ^ 2) * lam * f₂ θ =
        (b₁ - b₂) * (2 * α_rad + b₁ + b₂) * lam * f₁ θ +
        (2 * α_rad * b₂ + b₂ ^ 2) * lam * (f₁ θ - f₂ θ) := by ring
    rw [hrew]
    have htri := abs_add_le ((b₁ - b₂) * (2 * α_rad + b₁ + b₂) * lam * f₁ θ)
      ((2 * α_rad * b₂ + b₂ ^ 2) * lam * (f₁ θ - f₂ θ))
    have ha : |(b₁ - b₂) * (2 * α_rad + b₁ + b₂) * lam * f₁ θ| ≤ 6 * R * δ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith only [hlam_gt] : 0 < lam)]
      have m1 : |b₁ - b₂| * |2 * α_rad + b₁ + b₂| ≤ δ * 3 :=
        mul_le_mul hdb hsum_αb (abs_nonneg _) hδ
      have m2 : |b₁ - b₂| * |2 * α_rad + b₁ + b₂| * lam ≤ (δ * 3) * 2 :=
        mul_le_mul m1 (le_of_lt hlam_lt) (by positivity) (by positivity)
      have m3 := mul_le_mul m2 (hf₁ θ) (abs_nonneg _) (by positivity)
      linarith only [m3]
    have hb : |(2 * α_rad * b₂ + b₂ ^ 2) * lam * (f₁ θ - f₂ θ)| ≤ 6 * R * δ := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith only [hlam_gt] : 0 < lam)]
      have hq : |2 * α_rad * b₂ + b₂ ^ 2| ≤ 3 * R := by
        have htr := abs_add_le (2 * α_rad * b₂) (b₂ ^ 2)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by linarith only [hα_gt] : 0 < α_rad), abs_pow] at htr
        nlinarith only [htr, hα_lt, hb₂, hR_le, abs_nonneg b₂]
      have m1 : |2 * α_rad * b₂ + b₂ ^ 2| * lam ≤ (3 * R) * 2 :=
        mul_le_mul hq (le_of_lt hlam_lt) (by positivity) (by positivity)
      have m2 := mul_le_mul m1 (hdf θ) (abs_nonneg _) (by positivity)
      linarith only [m2]
    linarith only [htri, ha, hb]
  have ht4 : |b₁ ^ 2 * lam * Real.cos θ - b₂ ^ 2 * lam * Real.cos θ| ≤ 4 * R * δ := by
    have hrew : b₁ ^ 2 * lam * Real.cos θ - b₂ ^ 2 * lam * Real.cos θ =
        (b₁ - b₂) * (b₁ + b₂) * lam * Real.cos θ := by ring
    rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith only [hlam_gt] : 0 < lam)]
    have hsum : |b₁ + b₂| ≤ 2 * R := by linarith only [abs_add_le b₁ b₂, hb₁, hb₂]
    have m1 : |b₁ - b₂| * |b₁ + b₂| ≤ δ * (2 * R) := mul_le_mul hdb hsum (abs_nonneg _) hδ
    have m2 : |b₁ - b₂| * |b₁ + b₂| * lam ≤ (δ * (2 * R)) * 2 :=
      mul_le_mul m1 (le_of_lt hlam_lt) (by positivity) (by positivity)
    have m3 := mul_le_mul m2 (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)
    linarith only [m3]
  have hsplit : ((p₁ θ + 2 * (α_rad + b₁) * p₂ θ) * (f₁' θ - Real.sin θ) +
      ((α_rad + b₁) * p₃ θ + (α_rad + b₁) ^ 2 * p₄ θ) * (Real.cos θ + f₁ θ) +
      (2 * α_rad * b₁ + b₁ ^ 2) * lam * f₁ θ + b₁ ^ 2 * lam * Real.cos θ) -
      ((p₁ θ + 2 * (α_rad + b₂) * p₂ θ) * (f₂' θ - Real.sin θ) +
      ((α_rad + b₂) * p₃ θ + (α_rad + b₂) ^ 2 * p₄ θ) * (Real.cos θ + f₂ θ) +
      (2 * α_rad * b₂ + b₂ ^ 2) * lam * f₂ θ + b₂ ^ 2 * lam * Real.cos θ) =
      ((p₁ θ + 2 * (α_rad + b₁) * p₂ θ) * (f₁' θ - Real.sin θ) -
       (p₁ θ + 2 * (α_rad + b₂) * p₂ θ) * (f₂' θ - Real.sin θ)) +
      (((α_rad + b₁) * p₃ θ + (α_rad + b₁) ^ 2 * p₄ θ) * (Real.cos θ + f₁ θ) -
       ((α_rad + b₂) * p₃ θ + (α_rad + b₂) ^ 2 * p₄ θ) * (Real.cos θ + f₂ θ)) +
      ((2 * α_rad * b₁ + b₁ ^ 2) * lam * f₁ θ - (2 * α_rad * b₂ + b₂ ^ 2) * lam * f₂ θ) +
      (b₁ ^ 2 * lam * Real.cos θ - b₂ ^ 2 * lam * Real.cos θ) := by ring
  rw [hsplit]
  have ha1 := abs_add_le
    (((p₁ θ + 2 * (α_rad + b₁) * p₂ θ) * (f₁' θ - Real.sin θ) -
      (p₁ θ + 2 * (α_rad + b₂) * p₂ θ) * (f₂' θ - Real.sin θ)) +
     (((α_rad + b₁) * p₃ θ + (α_rad + b₁) ^ 2 * p₄ θ) * (Real.cos θ + f₁ θ) -
      ((α_rad + b₂) * p₃ θ + (α_rad + b₂) ^ 2 * p₄ θ) * (Real.cos θ + f₂ θ)) +
     ((2 * α_rad * b₁ + b₁ ^ 2) * lam * f₁ θ - (2 * α_rad * b₂ + b₂ ^ 2) * lam * f₂ θ))
    (b₁ ^ 2 * lam * Real.cos θ - b₂ ^ 2 * lam * Real.cos θ)
  have ha2 := abs_add_le
    (((p₁ θ + 2 * (α_rad + b₁) * p₂ θ) * (f₁' θ - Real.sin θ) -
      (p₁ θ + 2 * (α_rad + b₂) * p₂ θ) * (f₂' θ - Real.sin θ)) +
     (((α_rad + b₁) * p₃ θ + (α_rad + b₁) ^ 2 * p₄ θ) * (Real.cos θ + f₁ θ) -
      ((α_rad + b₂) * p₃ θ + (α_rad + b₂) ^ 2 * p₄ θ) * (Real.cos θ + f₂ θ)))
    ((2 * α_rad * b₁ + b₁ ^ 2) * lam * f₁ θ - (2 * α_rad * b₂ + b₂ ^ 2) * lam * f₂ θ)
  have ha3 := abs_add_le
    ((p₁ θ + 2 * (α_rad + b₁) * p₂ θ) * (f₁' θ - Real.sin θ) -
     (p₁ θ + 2 * (α_rad + b₂) * p₂ θ) * (f₂' θ - Real.sin θ))
    (((α_rad + b₁) * p₃ θ + (α_rad + b₁) ^ 2 * p₄ θ) * (Real.cos θ + f₁ θ) -
     ((α_rad + b₂) * p₃ θ + (α_rad + b₂) ^ 2 * p₄ θ) * (Real.cos θ + f₂ θ))
  linarith only [ha1, ha2, ha3, ht1, ht2, ht3, ht4]

private lemma angular_cmp_of_deriv_bound {u u' : ℝ → ℝ} {R : ℝ}
    (hR_pos : 0 < R) (hR_tiny : 1000 * R ≤ 1 / 2)
    (hu'_cont : Continuous u')
    (hu_hasDeriv : ∀ θ, HasDerivAt u (u' θ) θ)
    (hu_oe : IsOddEvenAngular u)
    (hu'_b : ∀ θ, |u' θ| ≤ R) :
    ∀ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      (3 / 4 : ℝ) * Real.cos θ ≤ Real.cos θ + u θ ∧
      Real.cos θ + u θ ≤ (5 / 4 : ℝ) * Real.cos θ := by
  have hnonneg_case : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |u θ| ≤ (1 / 4 : ℝ) * Real.cos θ := by
    intro θ hθ
    have hu_pi2 : u (Real.pi / 2) = 0 := isOddEvenAngular_at_half_pi hu_oe
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hu_hasDeriv s) (hu'_cont.intervalIntegrable θ (Real.pi / 2))
    have hu_eq : u θ = -(∫ s in θ..(Real.pi / 2), u' s) := by linarith only [hftc, hu_pi2]
    rw [hu_eq, abs_neg, ← Real.norm_eq_abs]
    have hle : ‖∫ s in θ..(Real.pi / 2), u' s‖ ≤ R * |Real.pi / 2 - θ| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s _
      rw [Real.norm_eq_abs]
      exact hu'_b s
    rw [abs_of_nonneg (by linarith only [hθ.2])] at hle
    have hsin : (2 / Real.pi) * (Real.pi / 2 - θ) ≤ Real.sin (Real.pi / 2 - θ) :=
      mul_le_sin_on_Icc (by linarith only [hθ.2]) (by linarith only [hθ.1])
    rw [Real.sin_pi_div_two_sub] at hsin
    have hgap : Real.pi / 2 - θ ≤ (Real.pi / 2) * Real.cos θ := by
      have hpi_pos := Real.pi_pos
      have := mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ Real.pi / 2)
      have hcancel : (Real.pi / 2) * ((2 / Real.pi) * (Real.pi / 2 - θ)) = Real.pi / 2 - θ := by
        have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
        field_simp
      linarith only [this, hcancel]
    have hRpi : R * (Real.pi / 2) ≤ 1 / 4 := by
      have hpi4 : Real.pi ≤ 4 := pi_le_four
      nlinarith only [Real.pi_pos, hpi4, hR_pos, hR_tiny]
    have hcos_nonneg : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hθ.1, Real.pi_pos], hθ.2⟩
    have h1 : R * (Real.pi / 2 - θ) ≤ (R * (Real.pi / 2)) * Real.cos θ := by
      have := mul_le_mul_of_nonneg_left hgap (le_of_lt hR_pos)
      linarith only [this]
    have h2 : (R * (Real.pi / 2)) * Real.cos θ ≤ (1 / 4 : ℝ) * Real.cos θ :=
      mul_le_mul_of_nonneg_right hRpi hcos_nonneg
    linarith only [hle, h1, h2]
  intro θ hθ
  have habs : |u θ| ≤ (1 / 4 : ℝ) * Real.cos θ := by
    by_cases h0 : 0 ≤ θ
    · exact hnonneg_case θ ⟨h0, hθ.2⟩
    · have hneg : -θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith only [h0], by linarith only [hθ.1]⟩
      have h := hnonneg_case (-θ) hneg
      rwa [hu_oe.2.1 θ, Real.cos_neg] at h
  have hpair := abs_le.mp habs
  constructor <;> linarith only [hpair.1, hpair.2]

set_option maxHeartbeats 400000 in
private lemma exists_single_mode
    (C_pol : ℝ) (hC_pol : 0 < C_pol)
    (a_rr a_rθ a_θθ : ℝ → ℝ) (a₀ c₁ η : ℝ)
    (ha₀ : a₀ ∈ Set.Icc (7 / 8 : ℝ) (9 / 8))
    (hc₁ : c₁ ∈ Set.Icc (15 / 16 : ℝ) (17 / 16))
    (hη_pos : 0 < η)
    (hη_le : η ≤ 1 / (100 * (1 + (2 * (1296 * (8 * C_pol)) + 2))))
    (harr_s : ContDiff ℝ ∞ a_rr) (harθ_s : ContDiff ℝ ∞ a_rθ) (haθθ_s : ContDiff ℝ ∞ a_θθ)
    (harr_sym : ∀ θ, a_rr (θ + 2 * Real.pi) = a_rr θ ∧ a_rr (-θ) = a_rr θ ∧ a_rr (Real.pi - θ) = a_rr θ)
    (haθθ_sym : ∀ θ, a_θθ (θ + 2 * Real.pi) = a_θθ θ ∧ a_θθ (-θ) = a_θθ θ ∧ a_θθ (Real.pi - θ) = a_θθ θ)
    (harθ_sym : ∀ θ, a_rθ (θ + 2 * Real.pi) = a_rθ θ ∧ a_rθ (-θ) = -(a_rθ θ) ∧ a_rθ (Real.pi - θ) = -(a_rθ θ))
    (hc2 : ∀ θ : ℝ,
      |a_rr θ - (a₀ + c₁ * η)| + |deriv a_rr θ| + |deriv (deriv a_rr) θ| +
      |a_θθ θ - (a₀ - c₁ * η)| + |deriv a_θθ θ| + |deriv (deriv a_θθ) θ| +
      |a_rθ θ| + |deriv a_rθ θ| + |deriv (deriv a_rθ) θ| ≤ C_pol * η ^ 2) :
    let C_star' : ℝ := 2 * (1296 * (8 * C_pol)) + 2
    ∃ (α : ℝ) (ψ : ℝ → ℝ),
      α ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) ∧
      ContDiff ℝ ∞ ψ ∧
      IsOddEvenAngular ψ ∧
      (∀ θ : ℝ, angularPencil a_rr a_rθ a_θθ α ψ θ = 0) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ψ θ * Real.cos θ) = Real.pi ∧
      |α - (1 - (c₁ / a₀) * η)| ≤ C_star' * η ^ 2 ∧
      (∀ θ : ℝ,
        |ψ θ - Real.cos θ| ≤ C_star' * η ^ 2 ∧
        |deriv ψ θ + Real.sin θ| ≤ C_star' * η ^ 2 ∧
        |deriv (deriv ψ) θ + Real.cos θ| ≤ C_star' * η ^ 2) ∧
      ((1 / 2 : ℝ) * η ≤ 1 - α ∧ 1 - α ≤ 2 * η) ∧
      (∀ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
        (3 / 4 : ℝ) * Real.cos θ ≤ ψ θ ∧ ψ θ ≤ (5 / 4 : ℝ) * Real.cos θ) := by
  -- Universal constants
  set K : ℝ := 8 * C_pol with hK_def
  set M : ℝ := 1296 * K with hM_def
  set C_star' : ℝ := 2 * M + 2 with hCstar_def
  set R : ℝ := M * η ^ 2 with hR_def
  have hK_pos : 0 < K := by positivity
  have hM_pos : 0 < M := by positivity
  have hCstar_pos : 0 < C_star' := by linarith
  have hR_pos : 0 < R := by positivity
  have hη_small : η ≤ 1 / 100 := by
    have hdenom : (100 : ℝ) ≤ 100 * (1 + C_star') := by linarith
    calc η ≤ 1 / (100 * (1 + C_star')) := hη_le
      _ ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hdenom
  have hCstar_η : C_star' * η ≤ 1 / 100 := by
    have h1 : 0 < 100 * (1 + C_star') := by linarith
    have h2 : η * (100 * (1 + C_star')) ≤ 1 := (le_div_iff₀ h1).mp hη_le
    nlinarith
  have hMη : M * η ≤ 1 / 200 := by
    have h1 : M ≤ C_star' / 2 := by linarith
    have h2 : 0 ≤ η := le_of_lt hη_pos
    nlinarith
  have hMη2_small : 1000 * M * η ^ 2 ≤ 1 / 2 := by
    have h2 : 0 ≤ η := le_of_lt hη_pos
    nlinarith
  have hR_le_quarter : R ≤ 1 / 4 := by
    rw [hR_def]
    linarith
  have hCpol_η2 : C_pol * η ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg η]
  -- Parameters ε, lam, α_rad
  have ha₀_pos : 0 < a₀ := by linarith [ha₀.1]
  set ε : ℝ := (c₁ / a₀) * η with hε_def
  have hc₁_div_lo : (5 / 6 : ℝ) ≤ c₁ / a₀ := by
    rw [le_div_iff₀ ha₀_pos]
    linarith [ha₀.2, hc₁.1]
  have hc₁_div_hi : c₁ / a₀ ≤ 17 / 14 := by
    rw [div_le_iff₀ ha₀_pos]
    linarith [ha₀.1, hc₁.2]
  have hε_pos : 0 < ε := by
    have : 0 < c₁ / a₀ := by linarith
    positivity
  have hε_lt : ε < 1 / 8 := by nlinarith
  have h1mε_gt : (7 / 8 : ℝ) < 1 - ε := by linarith
  have h1pε_lt : 1 + ε < 9 / 8 := by linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1pε_pos : 0 < 1 + ε := by linarith
  set lam : ℝ := (1 + ε) / (1 - ε) with hlam_def
  have hlam_gt : 1 < lam := by
    rw [hlam_def, one_lt_div h1mε_pos]
    linarith
  have hlam_lt : lam < 2 := by
    rw [hlam_def, div_lt_iff₀ h1mε_pos]
    linarith
  set α_rad : ℝ := Real.sqrt ((1 - ε) / (1 + ε)) with hαrad_def
  have hαrad_sq : α_rad ^ 2 = (1 - ε) / (1 + ε) :=
    Real.sq_sqrt (by positivity)
  have hαrad_sq_lam : α_rad ^ 2 * lam = 1 := by
    rw [hαrad_sq, hlam_def]
    have h1 : 1 - ε ≠ 0 := ne_of_gt h1mε_pos
    have h2 : 1 + ε ≠ 0 := ne_of_gt h1pε_pos
    field_simp
  have hαrad_gt : (4 / 5 : ℝ) < α_rad := by
    rw [hαrad_def]
    have hsq : (4 / 5 : ℝ) ^ 2 < (1 - ε) / (1 + ε) := by
      rw [lt_div_iff₀ h1pε_pos]
      nlinarith
    have := Real.sqrt_lt_sqrt (by positivity) hsq
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)] using this
  have hαrad_lt : α_rad < 1 := by
    rw [hαrad_def]
    have hlt : (1 - ε) / (1 + ε) < 1 := by
      rw [div_lt_one h1pε_pos]
      linarith
    have := Real.sqrt_lt_sqrt (by positivity) hlt
    simpa using this
  have hαrad_est : |α_rad - (1 - ε)| ≤ 2 * η ^ 2 := by
    have hdiff_sq : α_rad ^ 2 - (1 - ε) ^ 2 = (1 - ε) * ε ^ 2 / (1 + ε) := by
      rw [hαrad_sq]
      have h1 : 1 + ε ≠ 0 := ne_of_gt h1pε_pos
      field_simp
      ring
    have hsum_gt : 1 < α_rad + (1 - ε) := by linarith only [hαrad_gt, h1mε_gt]
    have hnonneg : 0 ≤ α_rad - (1 - ε) := by
      have hprod : (α_rad - (1 - ε)) * (α_rad + (1 - ε)) = (1 - ε) * ε ^ 2 / (1 + ε) := by
        nlinarith only [hdiff_sq]
      have hrhs : 0 ≤ (1 - ε) * ε ^ 2 / (1 + ε) := by positivity
      nlinarith only [hprod, hrhs, hsum_gt]
    rw [abs_of_nonneg hnonneg]
    have hle1 : (1 - ε) * ε ^ 2 / (1 + ε) ≤ ε ^ 2 := by
      rw [div_le_iff₀ h1pε_pos]
      nlinarith only [hε_pos, sq_nonneg ε]
    have hprod : (α_rad - (1 - ε)) * (α_rad + (1 - ε)) ≤ ε ^ 2 := by
      nlinarith only [hdiff_sq, hle1]
    have hε2 : ε ^ 2 ≤ 2 * η ^ 2 := by
      rw [hε_def, mul_pow]
      have : (c₁ / a₀) ^ 2 ≤ 2 := by nlinarith only [hc₁_div_lo, hc₁_div_hi]
      nlinarith only [this, sq_nonneg η]
    nlinarith only [hprod, hsum_gt, hnonneg, hε2]
  -- Individual bounds from hc2
  have ha_rr_b : ∀ θ, |a_rr θ - (a₀ + c₁ * η)| ≤ C_pol * η ^ 2 := fun θ => by
    have := hc2 θ
    linarith [abs_nonneg (deriv a_rr θ), abs_nonneg (deriv (deriv a_rr) θ),
      abs_nonneg (a_θθ θ - (a₀ - c₁ * η)), abs_nonneg (deriv a_θθ θ),
      abs_nonneg (deriv (deriv a_θθ) θ), abs_nonneg (a_rθ θ),
      abs_nonneg (deriv a_rθ θ), abs_nonneg (deriv (deriv a_rθ) θ)]
  have ha_θθ_b : ∀ θ, |a_θθ θ - (a₀ - c₁ * η)| ≤ C_pol * η ^ 2 := fun θ => by
    have := hc2 θ
    linarith [abs_nonneg (a_rr θ - (a₀ + c₁ * η)), abs_nonneg (deriv a_rr θ),
      abs_nonneg (deriv (deriv a_rr) θ), abs_nonneg (deriv a_θθ θ),
      abs_nonneg (deriv (deriv a_θθ) θ), abs_nonneg (a_rθ θ),
      abs_nonneg (deriv a_rθ θ), abs_nonneg (deriv (deriv a_rθ) θ)]
  have hda_θθ_b : ∀ θ, |deriv a_θθ θ| ≤ C_pol * η ^ 2 := fun θ => by
    have := hc2 θ
    linarith [abs_nonneg (a_rr θ - (a₀ + c₁ * η)), abs_nonneg (deriv a_rr θ),
      abs_nonneg (deriv (deriv a_rr) θ), abs_nonneg (a_θθ θ - (a₀ - c₁ * η)),
      abs_nonneg (deriv (deriv a_θθ) θ), abs_nonneg (a_rθ θ),
      abs_nonneg (deriv a_rθ θ), abs_nonneg (deriv (deriv a_rθ) θ)]
  have ha_rθ_b : ∀ θ, |a_rθ θ| ≤ C_pol * η ^ 2 := fun θ => by
    have := hc2 θ
    linarith [abs_nonneg (a_rr θ - (a₀ + c₁ * η)), abs_nonneg (deriv a_rr θ),
      abs_nonneg (deriv (deriv a_rr) θ), abs_nonneg (a_θθ θ - (a₀ - c₁ * η)),
      abs_nonneg (deriv a_θθ θ), abs_nonneg (deriv (deriv a_θθ) θ),
      abs_nonneg (deriv a_rθ θ), abs_nonneg (deriv (deriv a_rθ) θ)]
  have hda_rθ_b : ∀ θ, |deriv a_rθ θ| ≤ C_pol * η ^ 2 := fun θ => by
    have := hc2 θ
    linarith [abs_nonneg (a_rr θ - (a₀ + c₁ * η)), abs_nonneg (deriv a_rr θ),
      abs_nonneg (deriv (deriv a_rr) θ), abs_nonneg (a_θθ θ - (a₀ - c₁ * η)),
      abs_nonneg (deriv a_θθ θ), abs_nonneg (deriv (deriv a_θθ) θ),
      abs_nonneg (a_rθ θ), abs_nonneg (deriv (deriv a_rθ) θ)]
  have ha_θθ_ge : ∀ θ, (1 / 2 : ℝ) ≤ a_θθ θ := by
    intro θ
    have h1 := (abs_le.mp (ha_θθ_b θ)).1
    have h2 : a₀ - c₁ * η = a₀ * (1 - ε) := by
      rw [hε_def, mul_sub, mul_one, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt ha₀_pos)]
    have h3 : (3 / 4 : ℝ) ≤ a₀ * (1 - ε) := by nlinarith [ha₀.1]
    linarith
  have ha_θθ_pos : ∀ θ, 0 < a_θθ θ := fun θ => by linarith [ha_θθ_ge θ]
  have ha_θθ_ne : ∀ θ, a_θθ θ ≠ 0 := fun θ => ne_of_gt (ha_θθ_pos θ)
  have hCη2_nn : 0 ≤ C_pol * η ^ 2 := by positivity
  -- Normalized coefficients p1, p2, p3, p4
  let p₁ : ℝ → ℝ := fun θ => deriv a_θθ θ / a_θθ θ
  let p₂ : ℝ → ℝ := fun θ => a_rθ θ / a_θθ θ
  let p₃ : ℝ → ℝ := fun θ => deriv a_rθ θ / a_θθ θ
  let p₄ : ℝ → ℝ := fun θ => a_rr θ / a_θθ θ - lam
  have hp₁_b : ∀ θ, |p₁ θ| ≤ K * η ^ 2 := by
    intro θ
    dsimp [p₁]
    rw [abs_div, abs_of_pos (ha_θθ_pos θ), div_le_iff₀ (ha_θθ_pos θ)]
    have := hda_θθ_b θ
    nlinarith [ha_θθ_ge θ, hCη2_nn]
  have hp₂_b : ∀ θ, |p₂ θ| ≤ K * η ^ 2 := by
    intro θ
    dsimp [p₂]
    rw [abs_div, abs_of_pos (ha_θθ_pos θ), div_le_iff₀ (ha_θθ_pos θ)]
    have := ha_rθ_b θ
    nlinarith [ha_θθ_ge θ, hCη2_nn]
  have hp₃_b : ∀ θ, |p₃ θ| ≤ K * η ^ 2 := by
    intro θ
    dsimp [p₃]
    rw [abs_div, abs_of_pos (ha_θθ_pos θ), div_le_iff₀ (ha_θθ_pos θ)]
    have := hda_rθ_b θ
    nlinarith [ha_θθ_ge θ, hCη2_nn]
  have hp₄_b : ∀ θ, |p₄ θ| ≤ K * η ^ 2 := by
    intro θ
    dsimp [p₄]
    have hident : a_rr θ / a_θθ θ - lam =
        ((a_rr θ - (a₀ + c₁ * η)) - lam * (a_θθ θ - (a₀ - c₁ * η))) / a_θθ θ := by
      have hlam_eq : lam * (a₀ - c₁ * η) = a₀ + c₁ * η := by
        have h1 : a₀ - c₁ * η = a₀ * (1 - ε) := by
          rw [hε_def, mul_sub, mul_one, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt ha₀_pos)]
        have h2 : a₀ + c₁ * η = a₀ * (1 + ε) := by
          rw [hε_def, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt ha₀_pos)]
        rw [h1, h2, hlam_def]
        calc (1 + ε) / (1 - ε) * (a₀ * (1 - ε))
            = a₀ * ((1 + ε) / (1 - ε) * (1 - ε)) := by ring
          _ = a₀ * (1 + ε) := by rw [div_mul_cancel₀ _ (ne_of_gt h1mε_pos)]
      have hne := ha_θθ_ne θ
      rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
      calc a_rr θ - lam * a_θθ θ
          = (a_rr θ - lam * (a₀ - c₁ * η)) - lam * (a_θθ θ - (a₀ - c₁ * η)) := by ring
        _ = (a_rr θ - (a₀ + c₁ * η)) - lam * (a_θθ θ - (a₀ - c₁ * η)) := by rw [hlam_eq]
    rw [hident, abs_div, abs_of_pos (ha_θθ_pos θ), div_le_iff₀ (ha_θθ_pos θ)]
    have htri := abs_sub (a_rr θ - (a₀ + c₁ * η)) (lam * (a_θθ θ - (a₀ - c₁ * η)))
    rw [abs_mul, abs_of_pos (by linarith : 0 < lam)] at htri
    have h1 := ha_rr_b θ
    have h2 := ha_θθ_b θ
    have h3 : lam * |a_θθ θ - (a₀ - c₁ * η)| ≤ 2 * (C_pol * η ^ 2) :=
      mul_le_mul (le_of_lt hlam_lt) h2 (abs_nonneg _) (by positivity)
    nlinarith [ha_θθ_ge θ, hCη2_nn]
  -- Smoothness and continuity of p1..p4
  have haθθ_diff : Differentiable ℝ a_θθ := haθθ_s.differentiable (by simp)
  have harθ_diff : Differentiable ℝ a_rθ := harθ_s.differentiable (by simp)
  have harr_diff : Differentiable ℝ a_rr := harr_s.differentiable (by simp)
  have hdaθθ_s : ContDiff ℝ ∞ (deriv a_θθ) := (contDiff_infty_iff_deriv.mp haθθ_s).2
  have hdarθ_s : ContDiff ℝ ∞ (deriv a_rθ) := (contDiff_infty_iff_deriv.mp harθ_s).2
  have hp₁_s : ContDiff ℝ ∞ p₁ := hdaθθ_s.div haθθ_s ha_θθ_ne
  have hp₂_s : ContDiff ℝ ∞ p₂ := harθ_s.div haθθ_s ha_θθ_ne
  have hp₃_s : ContDiff ℝ ∞ p₃ := hdarθ_s.div haθθ_s ha_θθ_ne
  have hp₄_s : ContDiff ℝ ∞ p₄ := (harr_s.div haθθ_s ha_θθ_ne).sub contDiff_const
  have hp₁_c : Continuous p₁ := hp₁_s.continuous
  have hp₂_c : Continuous p₂ := hp₂_s.continuous
  have hp₃_c : Continuous p₃ := hp₃_s.continuous
  have hp₄_c : Continuous p₄ := hp₄_s.continuous
  -- Reflection parities of p1..p4
  have hdaθθ_sym := deriv_symm_of_even_even haθθ_diff
    (fun θ => (haθθ_sym θ).1) (fun θ => (haθθ_sym θ).2.1) (fun θ => (haθθ_sym θ).2.2)
  have hdarθ_sym := deriv_symm_of_odd_odd harθ_diff
    (fun θ => (harθ_sym θ).1) (fun θ => (harθ_sym θ).2.1) (fun θ => (harθ_sym θ).2.2)
  have hp₁_sym : ∀ θ, p₁ (-θ) = -(p₁ θ) ∧ p₁ (Real.pi - θ) = -(p₁ θ) := fun θ => by
    dsimp [p₁]
    rw [(hdaθθ_sym θ).2.1, (haθθ_sym θ).2.1, (hdaθθ_sym θ).2.2, (haθθ_sym θ).2.2]
    exact ⟨neg_div _ _, neg_div _ _⟩
  have hp₂_sym : ∀ θ, p₂ (-θ) = -(p₂ θ) ∧ p₂ (Real.pi - θ) = -(p₂ θ) := fun θ => by
    dsimp [p₂]
    rw [(harθ_sym θ).2.1, (haθθ_sym θ).2.1, (harθ_sym θ).2.2, (haθθ_sym θ).2.2]
    exact ⟨neg_div _ _, neg_div _ _⟩
  have hp₃_sym : ∀ θ, p₃ (-θ) = p₃ θ ∧ p₃ (Real.pi - θ) = p₃ θ := fun θ => by
    dsimp [p₃]
    rw [(hdarθ_sym θ).2.1, (haθθ_sym θ).2.1, (hdarθ_sym θ).2.2, (haθθ_sym θ).2.2]
    exact ⟨rfl, rfl⟩
  have hp₄_sym : ∀ θ, p₄ (-θ) = p₄ θ ∧ p₄ (Real.pi - θ) = p₄ θ := fun θ => by
    dsimp [p₄]
    rw [(harr_sym θ).2.1, (haθθ_sym θ).2.1, (harr_sym θ).2.2, (haθθ_sym θ).2.2]
    exact ⟨rfl, rfl⟩
  -- Nonlinear operator F_fn and fixed-point map
  let F_fn : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun b f f' θ =>
    (p₁ θ + 2 * (α_rad + b) * p₂ θ) * (f' θ - Real.sin θ) +
    ((α_rad + b) * p₃ θ + (α_rad + b) ^ 2 * p₄ θ) * (Real.cos θ + f θ) +
    (2 * α_rad * b + b ^ 2) * lam * f θ +
    b ^ 2 * lam * Real.cos θ
  let stepβ : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun b f f' =>
    -(1 / (2 * α_rad * lam)) * projCos (F_fn b f f')
  let stepG : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun b f f' θ =>
    F_fn b f f' θ - projCos (F_fn b f f') * Real.cos θ
  let stepU : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun b f f' => greenOp (stepG b f f')
  let stepU' : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun b f f' => greenOpDeriv (stepG b f f')
  -- Regularity, parity, boundedness, and Lipschitz properties of F_fn, stepβ, stepG, stepU, stepU'
  have hF_cont : ∀ b f f', Continuous f → Continuous f' → Continuous (F_fn b f f') := by
    intro b f f' hf hf'
    dsimp [F_fn]
    exact ((((hp₁_c.add (continuous_const.mul hp₂_c)).mul (hf'.sub Real.continuous_sin)).add
      (((continuous_const.mul hp₃_c).add (continuous_const.mul hp₄_c)).mul
        (Real.continuous_cos.add hf))).add
      (continuous_const.mul hf)).add
      (continuous_const.mul Real.continuous_cos)
  have hF_oe : ∀ b f f', IsOddEvenAngular f →
      (∀ θ, f' (-θ) = -(f' θ) ∧ f' (Real.pi - θ) = f' θ) →
      IsOddEvenAngular (F_fn b f f') := by
    intro b f f' hfoe hf'sym
    apply isOddEvenAngular_of_refl
    · intro θ
      dsimp [F_fn]
      rw [(hp₁_sym θ).1, (hp₂_sym θ).1, (hp₃_sym θ).1, (hp₄_sym θ).1,
        (hf'sym θ).1, hfoe.2.1 θ, Real.sin_neg, Real.cos_neg]
      ring
    · intro θ
      dsimp [F_fn]
      rw [(hp₁_sym θ).2, (hp₂_sym θ).2, (hp₃_sym θ).2, (hp₄_sym θ).2,
        (hf'sym θ).2, hfoe.2.2 θ, Real.sin_pi_sub, Real.cos_pi_sub]
      ring
  have hF_bound : ∀ b f f', |b| ≤ R → (∀ θ, |f θ| ≤ R) → (∀ θ, |f' θ| ≤ R) →
      ∀ θ, |F_fn b f f' θ| ≤ 18 * K * η ^ 2 + 8 * R ^ 2 :=
    fun _ _ _ hb hf hf' θ =>
      mode_F_bound hK_pos hR_pos hR_le_quarter hαrad_gt hαrad_lt hlam_gt hlam_lt
        hp₁_b hp₂_b hp₃_b hp₄_b hb hf hf' θ
  have hF_lip : ∀ b₁ b₂ f₁ f₂ f₁' f₂' δ,
      0 ≤ δ →
      |b₁| ≤ R → |b₂| ≤ R →
      (∀ θ, |f₁ θ| ≤ R) → (∀ θ, |f₂ θ| ≤ R) →
      (∀ θ, |f₁' θ| ≤ R) → (∀ θ, |f₂' θ| ≤ R) →
      |b₁ - b₂| ≤ δ → (∀ θ, |f₁ θ - f₂ θ| ≤ δ) → (∀ θ, |f₁' θ - f₂' θ| ≤ δ) →
      ∀ θ, |F_fn b₁ f₁ f₁' θ - F_fn b₂ f₂ f₂' θ| ≤ (21 * K * η ^ 2 + 16 * R) * δ :=
    fun _ _ _ _ _ _ _ hδ hb₁ hb₂ hf₁ hf₂ hf₁' hf₂' hdb hdf hdf' θ =>
      mode_F_lip hK_pos hR_pos hR_le_quarter hαrad_gt hαrad_lt hlam_gt hlam_lt
        hp₁_b hp₂_b hp₃_b hp₄_b hδ hb₁ hb₂ hf₁ hf₂ hf₁' hf₂' hdb hdf hdf' θ
  -- Step self-map and contraction lemmas
  have h2αlam_gt : 1 < 2 * α_rad * lam := by nlinarith
  have hstep_self : ∀ b f f',
      Continuous f → Continuous f' → IsOddEvenAngular f →
      (∀ θ, f' (-θ) = -(f' θ) ∧ f' (Real.pi - θ) = f' θ) →
      |b| ≤ R → (∀ θ, |f θ| ≤ R) → (∀ θ, |f' θ| ≤ R) →
      Continuous (stepU b f f') ∧ Continuous (stepU' b f f') ∧
      (∀ θ, HasDerivAt (stepU b f f') (stepU' b f f' θ) θ) ∧
      IsOddEvenAngular (stepU b f f') ∧
      (∀ θ, stepU' b f f' (-θ) = -(stepU' b f f' θ) ∧
        stepU' b f f' (Real.pi - θ) = stepU' b f f' θ) ∧
      |stepβ b f f'| ≤ R ∧
      (∀ θ, |stepU b f f' θ| ≤ R) ∧
      (∀ θ, |stepU' b f f' θ| ≤ R) := by
    intro b f f' hfc hf'c hfoe hf'sym hb hf hf'
    have hFc := hF_cont b f f' hfc hf'c
    have hFoe := hF_oe b f f' hfoe hf'sym
    have hFb := hF_bound b f f' hb hf hf'
    set M_F : ℝ := 18 * K * η ^ 2 + 8 * R ^ 2
    have hMF_nonneg : 0 ≤ M_F := by positivity
    have hprojF : |projCos (F_fn b f f')| ≤ 2 * M_F :=
      projCos_abs_le hMF_nonneg (fun s _ => hFb s)
    have hGc : Continuous (stepG b f f') :=
      hFc.sub (continuous_const.mul Real.continuous_cos)
    have hGoe : IsOddEvenAngular (stepG b f f') :=
      isOddEvenAngular_sub hFoe (isOddEvenAngular_smul _ isOddEvenAngular_cos)
    have hGorth : (∫ s in (0 : ℝ)..(Real.pi / 2), stepG b f f' s * Real.cos s) = 0 :=
      projCos_sub_orth hFc
    have hGb : ∀ θ, |stepG b f f' θ| ≤ 3 * M_F := by
      intro θ
      dsimp [stepG]
      have htri := abs_sub (F_fn b f f' θ) (projCos (F_fn b f f') * Real.cos θ)
      rw [abs_mul] at htri
      have hm := mul_le_mul hprojF (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)
      linarith [hFb θ]
    have hU_b := greenOp_bounds (by positivity : 0 ≤ 3 * M_F) hGc hGoe hGorth hGb
    have h36MF : 36 * M_F ≤ R := by
      dsimp [M_F]
      have h648 : 648 * K * η ^ 2 = R / 2 := by
        rw [hR_def, hM_def]; ring
      have hR_tiny : 1000 * R ≤ 1 / 2 := by
        rw [hR_def]; linarith only [hMη2_small]
      have h288 : 288 * R ^ 2 ≤ R / 2 := by nlinarith only [hR_tiny, hR_pos]
      linarith only [h648, h288]
    have hβ_le : |stepβ b f f'| ≤ R := by
      dsimp [stepβ]
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * α_rad * lam))]
      have hinv : 1 / (2 * α_rad * lam) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have hm := mul_le_mul hinv hprojF (abs_nonneg _) zero_le_one
      linarith
    have hU_oe := greenOp_oe hGc hGoe hGorth
    have hU_deriv : ∀ θ, HasDerivAt (stepU b f f') (stepU' b f f' θ) θ :=
      fun θ => greenOp_hasDerivAt hGc θ
    have hU'_sym : ∀ θ, stepU' b f f' (-θ) = -(stepU' b f f' θ) ∧
        stepU' b f f' (Real.pi - θ) = stepU' b f f' θ := by
      have hd_eq : deriv (stepU b f f') = stepU' b f f' :=
        funext fun θ => (hU_deriv θ).deriv
      have hds := deriv_symm_of_oe (fun θ => (hU_deriv θ).differentiableAt) hU_oe
      rw [hd_eq] at hds
      exact fun θ => ⟨(hds θ).2.1, (hds θ).2.2⟩
    refine ⟨greenOp_continuous hGc, greenOpDeriv_continuous hGc, hU_deriv, hU_oe, hU'_sym,
      hβ_le, fun θ => le_trans (hU_b θ).1 (by linarith only [h36MF]),
      fun θ => le_trans (hU_b θ).2 (by linarith only [h36MF])⟩
  have hstep_contract : ∀ b₁ b₂ f₁ f₂ f₁' f₂' δ,
      0 ≤ δ →
      Continuous f₁ → Continuous f₂ → Continuous f₁' → Continuous f₂' →
      IsOddEvenAngular f₁ → IsOddEvenAngular f₂ →
      (∀ θ, f₁' (-θ) = -(f₁' θ) ∧ f₁' (Real.pi - θ) = f₁' θ) →
      (∀ θ, f₂' (-θ) = -(f₂' θ) ∧ f₂' (Real.pi - θ) = f₂' θ) →
      |b₁| ≤ R → |b₂| ≤ R →
      (∀ θ, |f₁ θ| ≤ R) → (∀ θ, |f₂ θ| ≤ R) →
      (∀ θ, |f₁' θ| ≤ R) → (∀ θ, |f₂' θ| ≤ R) →
      |b₁ - b₂| ≤ δ → (∀ θ, |f₁ θ - f₂ θ| ≤ δ) → (∀ θ, |f₁' θ - f₂' θ| ≤ δ) →
      |stepβ b₁ f₁ f₁' - stepβ b₂ f₂ f₂'| ≤ (1 / 2) * δ ∧
      (∀ θ, |stepU b₁ f₁ f₁' θ - stepU b₂ f₂ f₂' θ| ≤ (1 / 2) * δ) ∧
      (∀ θ, |stepU' b₁ f₁ f₁' θ - stepU' b₂ f₂ f₂' θ| ≤ (1 / 2) * δ) := by
    intro b₁ b₂ f₁ f₂ f₁' f₂' δ hδ hf₁c hf₂c hf₁'c hf₂'c hf₁oe hf₂oe hf₁'s hf₂'s
      hb₁ hb₂ hf₁ hf₂ hf₁' hf₂' hdb hdf hdf'
    have hF₁c := hF_cont b₁ f₁ f₁' hf₁c hf₁'c
    have hF₂c := hF_cont b₂ f₂ f₂' hf₂c hf₂'c
    have hF₁oe := hF_oe b₁ f₁ f₁' hf₁oe hf₁'s
    have hF₂oe := hF_oe b₂ f₂ f₂' hf₂oe hf₂'s
    have hG₁c : Continuous (stepG b₁ f₁ f₁') := hF₁c.sub (continuous_const.mul Real.continuous_cos)
    have hG₂c : Continuous (stepG b₂ f₂ f₂') := hF₂c.sub (continuous_const.mul Real.continuous_cos)
    set L_F : ℝ := 21 * K * η ^ 2 + 16 * R
    have hLF_nonneg : 0 ≤ L_F := by positivity
    have hFdiff := hF_lip b₁ b₂ f₁ f₂ f₁' f₂' δ hδ hb₁ hb₂ hf₁ hf₂ hf₁' hf₂' hdb hdf hdf'
    have hproj_diff : |projCos (F_fn b₁ f₁ f₁') - projCos (F_fn b₂ f₂ f₂')| ≤ 2 * (L_F * δ) := by
      rw [← projCos_sub hF₁c hF₂c]
      exact projCos_abs_le (by positivity) (fun s _ => hFdiff s)
    have hGdiff_c : Continuous (fun s => stepG b₁ f₁ f₁' s - stepG b₂ f₂ f₂' s) := hG₁c.sub hG₂c
    have hGdiff_oe : IsOddEvenAngular (fun s => stepG b₁ f₁ f₁' s - stepG b₂ f₂ f₂' s) :=
      isOddEvenAngular_sub
        (isOddEvenAngular_sub hF₁oe (isOddEvenAngular_smul _ isOddEvenAngular_cos))
        (isOddEvenAngular_sub hF₂oe (isOddEvenAngular_smul _ isOddEvenAngular_cos))
    have hGdiff_orth :
        (∫ s in (0 : ℝ)..(Real.pi / 2), (stepG b₁ f₁ f₁' s - stepG b₂ f₂ f₂' s) * Real.cos s) = 0 := by
      have heq : (fun s => (stepG b₁ f₁ f₁' s - stepG b₂ f₂ f₂' s) * Real.cos s) =
          fun s => stepG b₁ f₁ f₁' s * Real.cos s - stepG b₂ f₂ f₂' s * Real.cos s := by
        funext s; ring
      have hi1 : IntervalIntegrable (fun s => stepG b₁ f₁ f₁' s * Real.cos s) volume 0 (Real.pi / 2) :=
        (hG₁c.mul Real.continuous_cos).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun s => stepG b₂ f₂ f₂' s * Real.cos s) volume 0 (Real.pi / 2) :=
        (hG₂c.mul Real.continuous_cos).intervalIntegrable _ _
      rw [heq, intervalIntegral.integral_sub hi1 hi2,
        projCos_sub_orth hF₁c, projCos_sub_orth hF₂c, sub_self]
    have hGdiff_b : ∀ θ, |stepG b₁ f₁ f₁' θ - stepG b₂ f₂ f₂' θ| ≤ 3 * (L_F * δ) := by
      intro θ
      dsimp [stepG]
      have hrew : (F_fn b₁ f₁ f₁' θ - projCos (F_fn b₁ f₁ f₁') * Real.cos θ) -
          (F_fn b₂ f₂ f₂' θ - projCos (F_fn b₂ f₂ f₂') * Real.cos θ) =
          (F_fn b₁ f₁ f₁' θ - F_fn b₂ f₂ f₂' θ) -
          (projCos (F_fn b₁ f₁ f₁') - projCos (F_fn b₂ f₂ f₂')) * Real.cos θ := by ring
      rw [hrew]
      have htri := abs_sub (F_fn b₁ f₁ f₁' θ - F_fn b₂ f₂ f₂' θ)
        ((projCos (F_fn b₁ f₁ f₁') - projCos (F_fn b₂ f₂ f₂')) * Real.cos θ)
      rw [abs_mul] at htri
      have hm := mul_le_mul hproj_diff (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)
      linarith [hFdiff θ]
    have h36LF : 36 * L_F ≤ 1 / 2 := by
      dsimp [L_F]
      have hcoef : 756 * K + 576 * M ≤ 1000 * M := by rw [hM_def]; linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg η)
      rw [hR_def]
      linarith [hMη2_small]
    have hUb := greenOp_bounds (by positivity : 0 ≤ 3 * (L_F * δ))
      hGdiff_c hGdiff_oe hGdiff_orth hGdiff_b
    refine ⟨?_, ?_, ?_⟩
    · dsimp [stepβ]
      have hrew : -(1 / (2 * α_rad * lam)) * projCos (F_fn b₁ f₁ f₁') -
          -(1 / (2 * α_rad * lam)) * projCos (F_fn b₂ f₂ f₂') =
          -(1 / (2 * α_rad * lam)) * (projCos (F_fn b₁ f₁ f₁') - projCos (F_fn b₂ f₂ f₂')) := by
        ring
      rw [hrew, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * α_rad * lam))]
      have hinv : 1 / (2 * α_rad * lam) ≤ 1 := by
        rw [div_le_one (by linarith only [h2αlam_gt])]; linarith only [h2αlam_gt]
      have hm := mul_le_mul hinv hproj_diff (abs_nonneg _) zero_le_one
      nlinarith only [hm, h36LF, hδ, hLF_nonneg]
    · intro θ
      dsimp [stepU]
      rw [← (greenOp_sub hG₁c hG₂c θ).1]
      have h1 := (hUb θ).1
      nlinarith only [h1, h36LF, hδ]
    · intro θ
      dsimp [stepU']
      rw [← (greenOp_sub hG₁c hG₂c θ).2]
      have h2 := (hUb θ).2
      nlinarith only [h2, h36LF, hδ]
  -- Picard iteration sequence
  let seq : ℕ → ℝ × (ℝ → ℝ) × (ℝ → ℝ) :=
    Nat.rec (0, (fun _ => 0), (fun _ => 0)) fun _ prev =>
      (stepβ prev.1 prev.2.1 prev.2.2,
       stepU prev.1 prev.2.1 prev.2.2,
       stepU' prev.1 prev.2.1 prev.2.2)
  let β_seq : ℕ → ℝ := fun n => (seq n).1
  let u_seq : ℕ → ℝ → ℝ := fun n => (seq n).2.1
  let u'_seq : ℕ → ℝ → ℝ := fun n => (seq n).2.2
  have hseq_inv : ∀ n : ℕ,
      Continuous (u_seq n) ∧ Continuous (u'_seq n) ∧
      (∀ θ, HasDerivAt (u_seq n) (u'_seq n θ) θ) ∧
      IsOddEvenAngular (u_seq n) ∧
      (∀ θ, u'_seq n (-θ) = -(u'_seq n θ) ∧ u'_seq n (Real.pi - θ) = u'_seq n θ) ∧
      |β_seq n| ≤ R ∧ (∀ θ, |u_seq n θ| ≤ R) ∧ (∀ θ, |u'_seq n θ| ≤ R) := by
    intro n
    induction n with
    | zero =>
      refine ⟨continuous_const, continuous_const, fun θ => hasDerivAt_const θ 0,
        isOddEvenAngular_zero, fun _ => ⟨by simp [u'_seq, seq], rfl⟩,
        by simp [β_seq, seq]; exact le_of_lt hR_pos,
        fun _ => by simp [u_seq, seq]; exact le_of_lt hR_pos,
        fun _ => by simp [u'_seq, seq]; exact le_of_lt hR_pos⟩
    | succ k ih =>
      obtain ⟨hc, hc', hd, hoe, hs', hb, hu, hu'⟩ := ih
      exact hstep_self (β_seq k) (u_seq k) (u'_seq k) hc hc' hoe hs' hb hu hu'
  have hseq_cauchy : ∀ n : ℕ,
      |β_seq (n + 1) - β_seq n| ≤ R * (1 / 2 : ℝ) ^ n ∧
      (∀ θ, |u_seq (n + 1) θ - u_seq n θ| ≤ R * (1 / 2 : ℝ) ^ n) ∧
      (∀ θ, |u'_seq (n + 1) θ - u'_seq n θ| ≤ R * (1 / 2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨_, _, _, _, _, hb1, hu1, hu'1⟩ := hseq_inv 1
      refine ⟨?_, ?_, ?_⟩
      · simpa [β_seq, seq] using hb1
      · intro θ; simpa [u_seq, seq] using hu1 θ
      · intro θ; simpa [u'_seq, seq] using hu'1 θ
    | succ k ih =>
      obtain ⟨hc1, hc1', _, hoe1, hs1', hb1, hu1, hu'1⟩ := hseq_inv (k + 1)
      obtain ⟨hc0, hc0', _, hoe0, hs0', hb0, hu0, hu'0⟩ := hseq_inv k
      have hcon := hstep_contract (β_seq (k + 1)) (β_seq k) (u_seq (k + 1)) (u_seq k)
        (u'_seq (k + 1)) (u'_seq k) (R * (1 / 2 : ℝ) ^ k) (by positivity)
        hc1 hc0 hc1' hc0' hoe1 hoe0 hs1' hs0' hb1 hb0 hu1 hu0 hu'1 hu'0
        ih.1 ih.2.1 ih.2.2
      have hpow : (1 / 2 : ℝ) * (R * (1 / 2 : ℝ) ^ k) = R * (1 / 2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; ring
      rw [hpow] at hcon
      exact hcon
  -- Pass to the uniform limit
  obtain ⟨β_lim_fn, _, hβ_tend, hβ_err⟩ := uniform_limit_of_geom_cauchy (f := fun n _ => β_seq n)
    (le_of_lt hR_pos) (fun _ => continuous_const) (fun n _ => (hseq_cauchy n).1)
  let β : ℝ := β_lim_fn 0
  have hβ_lim : Tendsto β_seq atTop (𝓝 β) := hβ_tend 0
  have hβ_err0 : ∀ n, |β - β_seq n| ≤ 2 * R * (1 / 2 : ℝ) ^ n := fun n => hβ_err n 0
  obtain ⟨u, hu_cont, hu_tend, hu_err⟩ := uniform_limit_of_geom_cauchy (f := u_seq)
    (le_of_lt hR_pos) (fun n => (hseq_inv n).1) (fun n θ => (hseq_cauchy n).2.1 θ)
  obtain ⟨u', hu'_cont, hu'_tend, hu'_err⟩ := uniform_limit_of_geom_cauchy (f := u'_seq)
    (le_of_lt hR_pos) (fun n => (hseq_inv n).2.1) (fun n θ => (hseq_cauchy n).2.2 θ)
  have hu_hasDeriv : ∀ θ, HasDerivAt u (u' θ) θ :=
    hasDerivAt_of_geom_uniform_limit (by positivity : 0 ≤ 2 * R)
      (fun n => (hseq_inv n).2.1) hu'_cont (fun n => (hseq_inv n).2.2.1) hu_tend hu'_err
  have hβ_b : |β| ≤ R :=
    le_of_tendsto hβ_lim.abs (Eventually.of_forall fun n => (hseq_inv n).2.2.2.2.2.1)
  have hu_b : ∀ θ, |u θ| ≤ R := fun θ =>
    le_of_tendsto (hu_tend θ).abs (Eventually.of_forall fun n => (hseq_inv n).2.2.2.2.2.2.1 θ)
  have hu'_b : ∀ θ, |u' θ| ≤ R := fun θ =>
    le_of_tendsto (hu'_tend θ).abs (Eventually.of_forall fun n => (hseq_inv n).2.2.2.2.2.2.2 θ)
  have hu_oe : IsOddEvenAngular u := by
    refine ⟨fun θ => ?_, fun θ => ?_, fun θ => ?_⟩
    · have heq : (fun n => u_seq n (θ + 2 * Real.pi)) = fun n => u_seq n θ :=
        funext fun n => (hseq_inv n).2.2.2.1.1 θ
      exact tendsto_nhds_unique (hu_tend (θ + 2 * Real.pi)) (heq ▸ hu_tend θ)
    · have heq : (fun n => u_seq n (-θ)) = fun n => u_seq n θ :=
        funext fun n => (hseq_inv n).2.2.2.1.2.1 θ
      exact tendsto_nhds_unique (hu_tend (-θ)) (heq ▸ hu_tend θ)
    · have heq : (fun n => u_seq n (Real.pi - θ)) = fun n => -(u_seq n θ) :=
        funext fun n => (hseq_inv n).2.2.2.1.2.2 θ
      exact tendsto_nhds_unique (hu_tend (Real.pi - θ)) (heq ▸ (hu_tend θ).neg)
  have hu'_sym : ∀ θ, u' (-θ) = -(u' θ) ∧ u' (Real.pi - θ) = u' θ := fun θ => by
    constructor
    · have heq : (fun n => u'_seq n (-θ)) = fun n => -(u'_seq n θ) :=
        funext fun n => ((hseq_inv n).2.2.2.2.1 θ).1
      exact tendsto_nhds_unique (hu'_tend (-θ)) (heq ▸ (hu'_tend θ).neg)
    · have heq : (fun n => u'_seq n (Real.pi - θ)) = fun n => u'_seq n θ :=
        funext fun n => ((hseq_inv n).2.2.2.2.1 θ).2
      exact tendsto_nhds_unique (hu'_tend (Real.pi - θ)) (heq ▸ hu'_tend θ)
  -- Fixed point equations: β = stepβ β u u' and u = stepU β u u'
  have hstep_tend : ∀ n,
      |stepβ β u u' - β_seq (n + 1)| ≤ R * (1 / 2 : ℝ) ^ n ∧
      (∀ θ, |stepU β u u' θ - u_seq (n + 1) θ| ≤ R * (1 / 2 : ℝ) ^ n) := by
    intro n
    obtain ⟨hc, hc', _, hoe, hs', hb, hf, hf'⟩ := hseq_inv n
    have hcon := hstep_contract β (β_seq n) u (u_seq n) u' (u'_seq n)
      (2 * R * (1 / 2 : ℝ) ^ n) (by positivity)
      hu_cont hc hu'_cont hc' hu_oe hoe hu'_sym hs'
      hβ_b hb hu_b hf hu'_b hf' (hβ_err0 n) (hu_err n) (hu'_err n)
    have hhalf : (1 / 2 : ℝ) * (2 * R * (1 / 2 : ℝ) ^ n) = R * (1 / 2 : ℝ) ^ n := by ring
    rw [hhalf] at hcon
    exact ⟨hcon.1, hcon.2.1⟩
  have hpow_zero : Tendsto (fun n : ℕ => R * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul R
  have hβ_fix : β = stepβ β u u' := by
    have h1 : Tendsto (fun n => β_seq (n + 1)) atTop (𝓝 β) :=
      hβ_lim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => β_seq (n + 1)) atTop (𝓝 (stepβ β u u')) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow_zero) ε hε
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have hNn := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
      exact lt_of_le_of_lt (hstep_tend n).1 hNn
    exact tendsto_nhds_unique h1 h2
  have hu_fix : u = stepU β u u' := by
    funext θ
    have h1 : Tendsto (fun n => u_seq (n + 1) θ) atTop (𝓝 (u θ)) :=
      (hu_tend θ).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => u_seq (n + 1) θ) atTop (𝓝 (stepU β u u' θ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow_zero) ε hε
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have hNn := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
      exact lt_of_le_of_lt ((hstep_tend n).2 θ) hNn
    exact tendsto_nhds_unique h1 h2
  -- Deduce second derivative and ODE for ψ = cos + u, α = α_rad + β
  have hFc : Continuous (F_fn β u u') := hF_cont β u u' hu_cont hu'_cont
  have hGc : Continuous (stepG β u u') := hFc.sub (continuous_const.mul Real.continuous_cos)
  have hu'_eq_green : u' = greenOpDeriv (stepG β u u') := by
    funext θ
    have h1 := hu_hasDeriv θ
    have h2 : HasDerivAt u (greenOpDeriv (stepG β u u') θ) θ := by
      have hg : HasDerivAt (stepU β u u') (greenOpDeriv (stepG β u u') θ) θ :=
        greenOp_hasDerivAt hGc θ
      rwa [← hu_fix] at hg
    exact h1.unique h2
  have hu''_hasDeriv : ∀ θ, HasDerivAt u' (-u θ - stepG β u u' θ) θ := by
    intro θ
    have hg : HasDerivAt (greenOpDeriv (stepG β u u'))
        (-stepU β u u' θ - stepG β u u' θ) θ :=
      greenOpDeriv_hasDerivAt hGc θ
    rwa [← hu'_eq_green, ← hu_fix] at hg
  set α : ℝ := α_rad + β with hα_def
  let ψ : ℝ → ℝ := fun θ => Real.cos θ + u θ
  have hψ_deriv : ∀ θ, HasDerivAt ψ (-Real.sin θ + u' θ) θ := fun θ =>
    ((Real.hasDerivAt_cos θ).add (hu_hasDeriv θ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [ψ])
  have hψ_deriv_eq : deriv ψ = fun θ => -Real.sin θ + u' θ :=
    funext fun θ => (hψ_deriv θ).deriv
  have hψ'_deriv : ∀ θ, HasDerivAt (deriv ψ) (-Real.cos θ + (-u θ - stepG β u u' θ)) θ := by
    intro θ
    rw [hψ_deriv_eq]
    exact ((Real.hasDerivAt_sin θ).neg.add (hu''_hasDeriv θ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp)
  have hψ''_eq : ∀ θ, deriv (deriv ψ) θ = -Real.cos θ + (-u θ - stepG β u u' θ) :=
    fun θ => (hψ'_deriv θ).deriv
  have hproj_eq : projCos (F_fn β u u') = -(2 * α_rad * lam * β) := by
    have h2 : 2 * α_rad * lam ≠ 0 := ne_of_gt (by linarith only [h2αlam_gt])
    have hmul : (2 * α_rad * lam) * β =
        (2 * α_rad * lam) * (-(1 / (2 * α_rad * lam)) * projCos (F_fn β u u')) :=
      congrArg (fun x => (2 * α_rad * lam) * x) hβ_fix
    have hcancel : (2 * α_rad * lam) * (-(1 / (2 * α_rad * lam)) * projCos (F_fn β u u')) =
        -projCos (F_fn β u u') := by
      rw [one_div, neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    linarith only [hmul, hcancel]
  have hψ''_ode : ∀ θ,
      deriv (deriv ψ) θ =
        -(p₁ θ + 2 * α * p₂ θ) * deriv ψ θ - (α * p₃ θ + α ^ 2 * (a_rr θ / a_θθ θ)) * ψ θ := by
    intro θ
    rw [hψ''_eq θ, hψ_deriv_eq]
    dsimp [stepG, F_fn, p₄, ψ]
    rw [hproj_eq, hα_def]
    have hdiff : (-Real.cos θ + (-u θ - ((p₁ θ + 2 * (α_rad + β) * p₂ θ) * (u' θ - Real.sin θ) +
        ((α_rad + β) * p₃ θ + (α_rad + β) ^ 2 * (a_rr θ / a_θθ θ - lam)) * (Real.cos θ + u θ) +
        (2 * α_rad * β + β ^ 2) * lam * u θ + β ^ 2 * lam * Real.cos θ -
        -(2 * α_rad * lam * β) * Real.cos θ))) -
        (-(p₁ θ + 2 * (α_rad + β) * p₂ θ) * (-Real.sin θ + u' θ) -
        ((α_rad + β) * p₃ θ + (α_rad + β) ^ 2 * (a_rr θ / a_θθ θ)) * (Real.cos θ + u θ)) =
        (α_rad ^ 2 * lam - 1) * (Real.cos θ + u θ) := by ring
    rw [hαrad_sq_lam, sub_self, zero_mul] at hdiff
    linarith only [hdiff]
  -- Smoothness C^∞ via ODE bootstrap
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    refine contDiff_infty_of_ode
      (A := fun θ => -(p₁ θ + 2 * α * p₂ θ))
      (B := fun θ => -(α * p₃ θ + α ^ 2 * (a_rr θ / a_θθ θ))) ?_ ?_
      (fun θ => (hψ_deriv θ).differentiableAt)
      (fun θ => (hψ'_deriv θ).differentiableAt) ?_
    · exact (hp₁_s.add (contDiff_const.mul hp₂_s)).neg
    · exact ((contDiff_const.mul hp₃_s).add
        (contDiff_const.mul (harr_s.div haθθ_s ha_θθ_ne))).neg
    · intro θ; rw [hψ''_ode θ]; ring
  -- Angular pencil Q(α) ψ = 0
  have hQ : ∀ θ, angularPencil a_rr a_rθ a_θθ α ψ θ = 0 := by
    intro θ
    dsimp [angularPencil]
    have hψ_d : DifferentiableAt ℝ ψ θ := (hψ_deriv θ).differentiableAt
    have hψ'_d : DifferentiableAt ℝ (deriv ψ) θ := (hψ'_deriv θ).differentiableAt
    have hd1 : deriv (fun s => a_θθ s * deriv ψ s) θ =
        deriv a_θθ θ * deriv ψ θ + a_θθ θ * deriv (deriv ψ) θ :=
      (((haθθ_diff θ).hasDerivAt.mul hψ'_d.hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun s => by simp)).deriv
    have hd2 : deriv (fun s => a_rθ s * ψ s) θ =
        deriv a_rθ θ * ψ θ + a_rθ θ * deriv ψ θ :=
      (((harθ_diff θ).hasDerivAt.mul hψ_d.hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun s => by simp)).deriv
    rw [hd1, hd2, hψ''_ode θ]
    dsimp [p₁, p₂, p₃]
    have hne := ha_θθ_ne θ
    field_simp
    ring
  -- Symmetry and normalization
  have hψ_oe : IsOddEvenAngular ψ := isOddEvenAngular_add isOddEvenAngular_cos hu_oe
  have hu_orth_half : (∫ θ in (0 : ℝ)..(Real.pi / 2), u θ * Real.cos θ) = 0 := by
    rw [hu_fix]; exact greenOp_orth hGc
  have hnorm : (∫ θ in (0 : ℝ)..(2 * Real.pi), ψ θ * Real.cos θ) = Real.pi := by
    have heq : (fun θ => ψ θ * Real.cos θ) =
        fun θ => Real.cos θ * Real.cos θ + u θ * Real.cos θ := by
      funext θ; dsimp [ψ]; ring
    have hi1 : IntervalIntegrable (fun θ => Real.cos θ * Real.cos θ) volume 0 (2 * Real.pi) :=
      (Real.continuous_cos.mul Real.continuous_cos).intervalIntegrable _ _
    have huc : Continuous (fun θ => u θ * Real.cos θ) := hu_cont.mul Real.continuous_cos
    have hi2 : IntervalIntegrable (fun θ => u θ * Real.cos θ) volume 0 (2 * Real.pi) :=
      huc.intervalIntegrable _ _
    rw [heq, intervalIntegral.integral_add hi1 hi2, integral_cos_sq_two_pi]
    have hu_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ * Real.cos θ) = 0 := by
      rw [integral_two_pi_eq_four_mul_half_pi huc
        (fun θ => by rw [hu_oe.1 θ, Real.cos_add_two_pi])
        (fun θ => by rw [hu_oe.2.1 θ, Real.cos_neg])
        (fun θ => by rw [hu_oe.2.2 θ, Real.cos_pi_sub]; ring),
        hu_orth_half, mul_zero]
    rw [hu_int, add_zero]
  -- Quantitative estimates
  have hR_le_Cstar : R ≤ C_star' * η ^ 2 := by
    rw [hR_def, hCstar_def]
    exact mul_le_mul_of_nonneg_right (by linarith only [hM_pos]) (sq_nonneg η)
  have h2R_le_Cstar : 2 * R ≤ C_star' * η ^ 2 := by
    rw [hR_def, hCstar_def]
    have h1 := mul_le_mul_of_nonneg_right (show 2 * M ≤ 2 * M + 2 by linarith only) (sq_nonneg η)
    linarith only [h1]
  have h2pR_le_Cstar : 2 * η ^ 2 + R ≤ C_star' * η ^ 2 := by
    rw [hR_def, hCstar_def]
    have h1 := mul_le_mul_of_nonneg_right (show 2 + M ≤ 2 * M + 2 by linarith only [hM_pos]) (sq_nonneg η)
    linarith only [h1]
  have hα_est : |α - (1 - (c₁ / a₀) * η)| ≤ C_star' * η ^ 2 := by
    have hrew : α - (1 - (c₁ / a₀) * η) = (α_rad - (1 - ε)) + β := by
      rw [hα_def, hε_def]; ring
    rw [hrew]
    have htri := abs_add_le (α_rad - (1 - ε)) β
    linarith only [htri, hαrad_est, hβ_b, h2pR_le_Cstar]
  have hψ_c2 : ∀ θ,
      |ψ θ - Real.cos θ| ≤ C_star' * η ^ 2 ∧
      |deriv ψ θ + Real.sin θ| ≤ C_star' * η ^ 2 ∧
      |deriv (deriv ψ) θ + Real.cos θ| ≤ C_star' * η ^ 2 := by
    intro θ
    refine ⟨?_, ?_, ?_⟩
    · have h1 : ψ θ - Real.cos θ = u θ := by dsimp [ψ]; ring
      rw [h1]
      linarith only [hu_b θ, hR_le_Cstar]
    · rw [hψ_deriv_eq]
      have h1 : -Real.sin θ + u' θ + Real.sin θ = u' θ := by ring
      rw [h1]
      linarith only [hu'_b θ, hR_le_Cstar]
    · rw [hψ''_eq θ]
      have h1 : -Real.cos θ + (-u θ - stepG β u u' θ) + Real.cos θ = -(u θ + stepG β u u' θ) := by
        ring
      rw [h1, abs_neg]
      have hFb := hF_bound β u u' hβ_b hu_b hu'_b
      set M_F : ℝ := 18 * K * η ^ 2 + 8 * R ^ 2
      have hprojF : |projCos (F_fn β u u')| ≤ 2 * M_F :=
        projCos_abs_le (by positivity) (fun s _ => hFb s)
      have hGb : |stepG β u u' θ| ≤ 3 * M_F := by
        dsimp [stepG]
        have htri := abs_sub (F_fn β u u' θ) (projCos (F_fn β u u') * Real.cos θ)
        rw [abs_mul] at htri
        have hm := mul_le_mul hprojF (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)
        linarith only [htri, hm, hFb θ]
      have h36MF : 36 * M_F ≤ R := by
        have h648 : 648 * K * η ^ 2 = R / 2 := by rw [hR_def, hM_def]; ring
        have hR_tiny : 1000 * R ≤ 1 / 2 := by rw [hR_def, ← mul_assoc]; exact hMη2_small
        have h288 : 288 * R ^ 2 ≤ R / 2 := by nlinarith only [hR_pos, hR_tiny]
        have hMF_eq : 36 * M_F = 648 * K * η ^ 2 + 288 * R ^ 2 := by dsimp [M_F]; ring
        linarith only [hMF_eq, h648, h288]
      have htri := abs_add_le (u θ) (stepG β u u' θ)
      linarith only [htri, hGb, h36MF, hR_pos, hu_b θ, h2R_le_Cstar]
  have hα_gap : (1 / 2 : ℝ) * η ≤ 1 - α ∧ 1 - α ≤ 2 * η := by
    have hdiff := abs_le.mp hα_est
    have hCη2 : C_star' * η ^ 2 ≤ (1 / 4) * η := by
      have : C_star' * η ^ 2 = (C_star' * η) * η := by ring
      rw [this]
      nlinarith only [hCstar_η, hη_pos]
    have hc_lo : (5 / 6 : ℝ) * η ≤ (c₁ / a₀) * η := by nlinarith only [hc₁_div_lo, hη_pos]
    have hc_hi : (c₁ / a₀) * η ≤ (17 / 14 : ℝ) * η := by nlinarith only [hc₁_div_hi, hη_pos]
    constructor <;> linarith only [hdiff.1, hdiff.2, hCη2, hc_lo, hc_hi, hη_pos]
  have hα_mem : α ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) := by
    constructor <;> linarith only [hα_gap.1, hα_gap.2, hη_pos, hη_small]
  have hR_tiny_all : 1000 * R ≤ 1 / 2 := by rw [hR_def, ← mul_assoc]; exact hMη2_small
  have hψ_cmp : ∀ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      (3 / 4 : ℝ) * Real.cos θ ≤ ψ θ ∧ ψ θ ≤ (5 / 4 : ℝ) * Real.cos θ :=
    angular_cmp_of_deriv_bound hR_pos hR_tiny_all hu'_cont hu_hasDeriv hu_oe hu'_b
  exact ⟨α, ψ, hα_mem, hψ_smooth, hψ_oe, hQ, hnorm, hα_est, hψ_c2, hα_gap, hψ_cmp⟩

/-- **Lemma 3.2 (`lem:mode`)**: Universal existence of exact twin scale-invariant `D_6` modes
for any polar coefficient triple satisfying the `C²` approximation bounds (3.5) with
universal constant `C_pol > 0`. -/
theorem exists_scale_invariant_modes (C_pol : ℝ) (hC_pol : 0 < C_pol) :
    ∃ (η_star C_star' : ℝ), 0 < η_star ∧ η_star < 1 / 8 ∧ 0 < C_star' ∧
    ∀ (a_rr a_rθ a_θθ : ℝ → ℝ) (a₀ c₁ η : ℝ),
      a₀ ∈ Set.Icc (7 / 8 : ℝ) (9 / 8) →
      c₁ ∈ Set.Icc (15 / 16 : ℝ) (17 / 16) →
      η ∈ Set.Ioc (0 : ℝ) η_star →
      ContDiff ℝ ∞ a_rr → ContDiff ℝ ∞ a_rθ → ContDiff ℝ ∞ a_θθ →
      (∀ θ, a_rr (θ + 2 * Real.pi) = a_rr θ ∧ a_rr (-θ) = a_rr θ ∧ a_rr (Real.pi - θ) = a_rr θ) →
      (∀ θ, a_θθ (θ + 2 * Real.pi) = a_θθ θ ∧ a_θθ (-θ) = a_θθ θ ∧ a_θθ (Real.pi - θ) = a_θθ θ) →
      (∀ θ, a_rθ (θ + 2 * Real.pi) = a_rθ θ ∧ a_rθ (-θ) = -(a_rθ θ) ∧ a_rθ (Real.pi - θ) = -(a_rθ θ)) →
      (∀ θ : ℝ,
        |a_rr θ - (a₀ + c₁ * η)| + |deriv a_rr θ| + |deriv (deriv a_rr) θ| +
        |a_θθ θ - (a₀ - c₁ * η)| + |deriv a_θθ θ| + |deriv (deriv a_θθ) θ| +
        |a_rθ θ| + |deriv a_rθ θ| + |deriv (deriv a_rθ) θ| ≤ C_pol * η ^ 2) →
      Nonempty (ScaleInvariantModes a_rr a_rθ a_θθ a₀ c₁ η C_star') := by
  let C_star' : ℝ := 2 * (1296 * (8 * C_pol)) + 2
  let η_star : ℝ := 1 / (100 * (1 + C_star'))
  have hCstar_pos : 0 < C_star' := by positivity
  have hηstar_pos : 0 < η_star := by positivity
  have hηstar_lt : η_star < 1 / 8 := by
    dsimp [η_star]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨η_star, C_star', hηstar_pos, hηstar_lt, hCstar_pos, ?_⟩
  intro a_rr a_rθ a_θθ a₀ c₁ η ha₀ hc₁ hη harr_s harθ_s haθθ_s harr_sym haθθ_sym harθ_sym hc2
  obtain ⟨α_pos, ψ_pos, hαp_mem, hψp_s, hψp_oe, hQp, hnormp, hαp_est, hψp_c2, hαp_gap, hψp_cmp⟩ :=
    exists_single_mode C_pol hC_pol a_rr a_rθ a_θθ a₀ c₁ η ha₀ hc₁ hη.1 hη.2
      harr_s harθ_s haθθ_s harr_sym haθθ_sym harθ_sym hc2
  have hneg_rθ_s : ContDiff ℝ ∞ (fun θ => -(a_rθ θ)) := harθ_s.neg
  have hneg_rθ_sym : ∀ θ,
      (-(a_rθ (θ + 2 * Real.pi)) = -(a_rθ θ)) ∧
      (-(a_rθ (-θ)) = -(-(a_rθ θ))) ∧
      (-(a_rθ (Real.pi - θ)) = -(-(a_rθ θ))) := fun θ =>
    ⟨by rw [(harθ_sym θ).1], by rw [(harθ_sym θ).2.1], by rw [(harθ_sym θ).2.2]⟩
  have hderiv_neg : ∀ {f : ℝ → ℝ} {x : ℝ}, DifferentiableAt ℝ f x →
      deriv (fun s => -(f s)) x = -(deriv f x) := fun hf =>
    (hf.hasDerivAt.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp)).deriv
  have harθ_diff : Differentiable ℝ a_rθ := harθ_s.differentiable (by simp)
  have hdarθ_diff : Differentiable ℝ (deriv a_rθ) :=
    (contDiff_infty_iff_deriv.mp harθ_s).2.differentiable (by simp)
  have hneg_c2 : ∀ θ : ℝ,
      |a_rr θ - (a₀ + c₁ * η)| + |deriv a_rr θ| + |deriv (deriv a_rr) θ| +
      |a_θθ θ - (a₀ - c₁ * η)| + |deriv a_θθ θ| + |deriv (deriv a_θθ) θ| +
      |-(a_rθ θ)| + |deriv (fun s => -(a_rθ s)) θ| + |deriv (deriv (fun s => -(a_rθ s))) θ| ≤
      C_pol * η ^ 2 := by
    intro θ
    have hd1 : deriv (fun s => -(a_rθ s)) = fun s => -(deriv a_rθ s) :=
      funext fun s => hderiv_neg (harθ_diff s)
    have hd2 : deriv (deriv (fun s => -(a_rθ s))) θ = -(deriv (deriv a_rθ) θ) := by
      rw [hd1]; exact hderiv_neg (hdarθ_diff θ)
    rw [hd2, congrFun hd1 θ, abs_neg, abs_neg, abs_neg]
    exact hc2 θ
  obtain ⟨α_neg, ψ_neg, hαn_mem, hψn_s, hψn_oe, hQn_flip, hnormn, hαn_est, hψn_c2, hαn_gap, hψn_cmp⟩ :=
    exists_single_mode C_pol hC_pol a_rr (fun θ => -(a_rθ θ)) a_θθ a₀ c₁ η ha₀ hc₁ hη.1 hη.2
      harr_s hneg_rθ_s haθθ_s harr_sym haθθ_sym hneg_rθ_sym hneg_c2
  have hψn_diff : Differentiable ℝ ψ_neg := hψn_s.differentiable (by simp)
  have hQn : ∀ θ, angularPencil a_rr a_rθ a_θθ (-α_neg) ψ_neg θ = 0 := by
    intro θ
    have hflip := hQn_flip θ
    dsimp [angularPencil] at hflip ⊢
    have hd : deriv (fun s => -(a_rθ s) * ψ_neg s) θ = -(deriv (fun s => a_rθ s * ψ_neg s) θ) := by
      have heq : (fun s => -(a_rθ s) * ψ_neg s) = fun s => -(a_rθ s * ψ_neg s) := by
        funext s; ring
      rw [heq]
      exact hderiv_neg ((harθ_diff θ).mul (hψn_diff θ))
    rw [hd] at hflip
    linarith
  exact ⟨{
    α_pos := α_pos
    α_neg := α_neg
    ψ_pos := ψ_pos
    ψ_neg := ψ_neg
    hα_pos_mem := hαp_mem
    hα_neg_mem := hαn_mem
    hψ_pos_smooth := hψp_s
    hψ_neg_smooth := hψn_s
    hψ_pos_oe := hψp_oe
    hψ_neg_oe := hψn_oe
    hQ_pos := hQp
    hQ_neg := hQn
    hnorm_pos := hnormp
    hnorm_neg := hnormn
    hα_pos_est := hαp_est
    hα_neg_est := hαn_est
    hψ_pos_c2 := hψp_c2
    hψ_neg_c2 := hψn_c2
    hα_pos_gap := hαp_gap
    hα_neg_gap := hαn_gap
    hψ_pos_cmp := hψp_cmp
    hψ_neg_cmp := hψn_cmp
  }⟩

/-! ### Private Helpers for Polar-to-Cartesian PDE Bridge -/

private noncomputable def coordCLM (i : Fin 2) : Euc 2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma euc2_equiv_symm_apply (v : Fin 2 → ℝ) (i : Fin 2) :
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm v) i = v i := rfl

private lemma coordCLM_apply (i : Fin 2) (y : Euc 2) : coordCLM i y = y i := rfl

private lemma coordCLM_single (i j : Fin 2) :
    coordCLM i (EuclideanSpace.single j (1 : ℝ)) = if i = j then 1 else 0 := by
  rw [coordCLM_apply]
  simp [EuclideanSpace.single, Pi.single_apply]

private lemma euc2_norm_sq (y : Euc 2) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma complex_norm_eq_euc2_norm (y : Euc 2) :
    ‖(⟨y 0, y 1⟩ : ℂ)‖ = ‖y‖ := by
  have h1 : ‖(⟨y 0, y 1⟩ : ℂ)‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]
    ring
  have h2 := euc2_norm_sq y
  have hsq : ‖(⟨y 0, y 1⟩ : ℂ)‖ ^ 2 = ‖y‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (⟨y 0, y 1⟩ : ℂ), norm_nonneg y]

private lemma exists_int_eq_of_cos_sin_eq {θ₁ θ₂ : ℝ}
    (hc : Real.cos θ₁ = Real.cos θ₂) (hs : Real.sin θ₁ = Real.sin θ₂) :
    ∃ k : ℤ, θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
  have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  refine ⟨k, ?_⟩
  have him := congrArg Complex.im hk
  simpa using him

private lemma toEuclideanLin_apply_coord (M : Mat 2) (v : Euc 2) (i : Fin 2) :
    (Matrix.toEuclideanLin M v) i = M i 0 * v 0 + M i 1 * v 1 := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma inner_euc2 (x y : Euc 2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma contDiffAt_rpow_of_pos {s₀ p : ℝ} (hs₀ : 0 < s₀) :
    ContDiffAt ℝ 2 (fun s : ℝ => s ^ p) s₀ := by
  have hev : (fun s : ℝ => s ^ p) =ᶠ[𝓝 s₀] (fun s : ℝ => Real.exp (Real.log s * p)) := by
    filter_upwards [Ioi_mem_nhds hs₀] with s hs
    exact Real.rpow_def_of_pos hs p
  have hlog : ContDiffAt ℝ 2 Real.log s₀ := Real.contDiffAt_log.mpr (ne_of_gt hs₀)
  have hexp : ContDiffAt ℝ 2 (fun s : ℝ => Real.exp (Real.log s * p)) s₀ :=
    Real.contDiff_exp.contDiffAt.comp s₀ (hlog.mul contDiffAt_const)
  exact hexp.congr_of_eventuallyEq hev

private lemma contDiff_two_arctan : ContDiff ℝ 2 Real.arctan := by
  have hdiff : Differentiable ℝ Real.arctan := fun x => (Real.hasDerivAt_arctan' x).differentiableAt
  have hd : deriv Real.arctan = fun x => (1 + x ^ 2)⁻¹ :=
    funext fun x => (Real.hasDerivAt_arctan' x).deriv
  have hd1 : ContDiff ℝ 1 (deriv Real.arctan) := by
    rw [hd]
    exact (contDiff_const.add (contDiff_id.pow 2)).inv fun x => ne_of_gt (by positivity)
  simpa [one_add_one_eq_two] using contDiff_succ_iff_deriv.mpr ⟨hdiff, by simp, hd1⟩

private lemma hasFDerivAt_euc2_norm_rpow {y : Euc 2} (hy : y ≠ 0) (p : ℝ) :
    HasFDerivAt (fun z : Euc 2 => ‖z‖ ^ p)
      ((p * ‖y‖ ^ (p - 2) * y 0) • coordCLM 0 + (p * ‖y‖ ^ (p - 2) * y 1) • coordCLM 1) y := by
  have hr_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hsq_pos : 0 < y 0 ^ 2 + y 1 ^ 2 := by rw [← euc2_norm_sq y]; positivity
  have hfn : (fun z : Euc 2 => ‖z‖ ^ p) = fun z : Euc 2 => (z 0 ^ 2 + z 1 ^ 2) ^ (p / 2) := by
    funext z
    have hs : 0 ≤ z 0 ^ 2 + z 1 ^ 2 := by positivity
    have hnorm : ‖z‖ = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := by
      rw [← euc2_norm_sq z, Real.sqrt_sq (norm_nonneg z)]
    rw [hnorm, Real.sqrt_eq_rpow, ← Real.rpow_mul hs]
    congr 1
    ring
  rw [hfn]
  have h0 : HasFDerivAt (fun z : Euc 2 => z 0) (coordCLM 0) y := (coordCLM 0).hasFDerivAt
  have h1 : HasFDerivAt (fun z : Euc 2 => z 1) (coordCLM 1) y := (coordCLM 1).hasFDerivAt
  have h0sq : HasFDerivAt (fun z : Euc 2 => z 0 ^ 2) ((2 * y 0) • coordCLM 0) y := by
    have hd : HasFDerivAt (fun z : Euc 2 => z 0 ^ 2) _ y :=
      (h0.pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    convert hd using 1
    ext v
    simp [smul_eq_mul]
  have h1sq : HasFDerivAt (fun z : Euc 2 => z 1 ^ 2) ((2 * y 1) • coordCLM 1) y := by
    have hd : HasFDerivAt (fun z : Euc 2 => z 1 ^ 2) _ y :=
      (h1.pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    convert hd using 1
    ext v
    simp [smul_eq_mul]
  have hsum : HasFDerivAt (fun z : Euc 2 => z 0 ^ 2 + z 1 ^ 2)
      ((2 * y 0) • coordCLM 0 + (2 * y 1) • coordCLM 1) y :=
    (h0sq.add h1sq).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hrpow : HasDerivAt (fun s : ℝ => s ^ (p / 2))
      ((p / 2) * (y 0 ^ 2 + y 1 ^ 2) ^ (p / 2 - 1)) (y 0 ^ 2 + y 1 ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hsq_pos))
  have hcomp : HasFDerivAt (fun z : Euc 2 => (z 0 ^ 2 + z 1 ^ 2) ^ (p / 2)) _ y :=
    (hrpow.comp_hasFDerivAt y hsum).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hcoeff : (p / 2) * (y 0 ^ 2 + y 1 ^ 2) ^ (p / 2 - 1) = (p / 2) * ‖y‖ ^ (p - 2) := by
    rw [← euc2_norm_sq y, ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (le_of_lt hr_pos)]
    congr 2
    ring
  convert hcomp using 1
  ext v
  simp [smul_eq_mul, hcoeff]
  ring

/-- **Polar-to-Cartesian PDE bridge**: if `Abar(θ)` is a smooth `2π`-periodic symmetric matrix
field whose polar entries `(a_rr, a_rθ, a_θθ)` satisfy `angularPencil a_rr a_rθ a_θθ α ψ = 0`,
then `w(y) = ‖y‖^α * ψ(arg y)` solves `div (Abar(arg y) ∇w) = 0` on `ℝ² \ {0}`. -/
theorem polar_mode_is_elliptic_sol
    {Abar : ℝ → Mat 2}
    (hAbar_smooth : ∀ i j : Fin 2, ContDiff ℝ 2 (fun θ => Abar θ i j))
    (hAbar_per : ∀ θ, Abar (θ + 2 * Real.pi) = Abar θ)
    (hAbar_symm : ∀ θ, (Abar θ).IsSymm)
    {α : ℝ} {ψ : ℝ → ℝ} (hψ_c2 : ContDiff ℝ 2 ψ) (hψ_per : ∀ θ, ψ (θ + 2 * Real.pi) = ψ θ)
    (hQ : ∀ θ : ℝ,
      let rhat : Euc 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, Real.sin θ]
      let that : Euc 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-Real.sin θ, Real.cos θ]
      let a_rr : ℝ → ℝ := fun s =>
        let rh : Euc 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos s, Real.sin s]
        inner ℝ rh ((Matrix.toEuclideanLin (Abar s)) rh)
      let a_rθ : ℝ → ℝ := fun s =>
        let rh : Euc 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos s, Real.sin s]
        let th : Euc 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-Real.sin s, Real.cos s]
        inner ℝ rh ((Matrix.toEuclideanLin (Abar s)) th)
      let a_θθ : ℝ → ℝ := fun s =>
        let th : Euc 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-Real.sin s, Real.cos s]
        inner ℝ th ((Matrix.toEuclideanLin (Abar s)) th)
      let _ := (rhat, that)
      angularPencil a_rr a_rθ a_θθ α ψ θ = 0) :
    let w : Euc 2 → ℝ := fun y => ‖y‖ ^ α * ψ (Complex.arg ⟨y 0, y 1⟩)
    let Afield : Euc 2 → Mat 2 := fun y => Abar (Complex.arg ⟨y 0, y 1⟩)
    ContDiffOn ℝ 2 w {y : Euc 2 | y ≠ 0} ∧
    ∀ y : Euc 2, y ≠ 0 → divVec (fluxVec Afield w) y = 0 := by
  intro w Afield
  -- Polar matrix entries
  let a_rr : ℝ → ℝ := fun s =>
    let rh : Euc 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos s, Real.sin s]
    inner ℝ rh ((Matrix.toEuclideanLin (Abar s)) rh)
  let a_rθ : ℝ → ℝ := fun s =>
    let rh : Euc 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos s, Real.sin s]
    let th : Euc 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-Real.sin s, Real.cos s]
    inner ℝ rh ((Matrix.toEuclideanLin (Abar s)) th)
  let a_θθ : ℝ → ℝ := fun s =>
    let th : Euc 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-Real.sin s, Real.cos s]
    inner ℝ th ((Matrix.toEuclideanLin (Abar s)) th)
  have hsymm_entry : ∀ s : ℝ, Abar s 1 0 = Abar s 0 1 := fun s => by
    simpa [Matrix.transpose_apply] using (congrFun (congrFun (hAbar_symm s) 1) 0).symm
  have harr_formula : ∀ s : ℝ,
      a_rr s = Real.cos s ^ 2 * Abar s 0 0 +
        2 * Real.cos s * Real.sin s * Abar s 0 1 + Real.sin s ^ 2 * Abar s 1 1 := by
    intro s
    dsimp [a_rr]
    rw [inner_euc2, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord, hsymm_entry s]
    simp only [euc2_equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    ring
  have harθ_formula : ∀ s : ℝ,
      a_rθ s = -Real.cos s * Real.sin s * Abar s 0 0 +
        (Real.cos s ^ 2 - Real.sin s ^ 2) * Abar s 0 1 +
        Real.cos s * Real.sin s * Abar s 1 1 := by
    intro s
    dsimp [a_rθ]
    rw [inner_euc2, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord, hsymm_entry s]
    simp only [euc2_equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    ring
  have haθθ_formula : ∀ s : ℝ,
      a_θθ s = Real.sin s ^ 2 * Abar s 0 0 -
        2 * Real.cos s * Real.sin s * Abar s 0 1 + Real.cos s ^ 2 * Abar s 1 1 := by
    intro s
    dsimp [a_θθ]
    rw [inner_euc2, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord, hsymm_entry s]
    simp only [euc2_equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    ring
  have hψ_diff : Differentiable ℝ ψ := hψ_c2.differentiable (by simp)
  have hψ'_c1 : ContDiff ℝ 1 (deriv ψ) := by
    have hψ_c2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) ψ := by simpa [one_add_one_eq_two] using hψ_c2
    exact (contDiff_succ_iff_deriv.mp hψ_c2').2.2
  have hψ'_diff : Differentiable ℝ (deriv ψ) := hψ'_c1.differentiable (by simp)
  have hAbar_diff : ∀ i j : Fin 2, Differentiable ℝ (fun s => Abar s i j) :=
    fun i j => (hAbar_smooth i j).differentiable (by simp)
  have harr_diff : Differentiable ℝ a_rr := by
    have h1 := (((Real.differentiable_cos.pow 2).mul (hAbar_diff 0 0)).add
      (((Real.differentiable_cos.const_mul 2).mul Real.differentiable_sin).mul
        (hAbar_diff 0 1))).add ((Real.differentiable_sin.pow 2).mul (hAbar_diff 1 1))
    convert h1 using 1
    funext s
    simp [harr_formula]
  have harθ_diff : Differentiable ℝ a_rθ := by
    have h1 := ((((Real.differentiable_cos.neg).mul Real.differentiable_sin).mul (hAbar_diff 0 0)).add
      (((Real.differentiable_cos.pow 2).sub (Real.differentiable_sin.pow 2)).mul
        (hAbar_diff 0 1))).add
      ((Real.differentiable_cos.mul Real.differentiable_sin).mul (hAbar_diff 1 1))
    convert h1 using 1
    funext s
    simp [harθ_formula]
  have haθθ_diff : Differentiable ℝ a_θθ := by
    have h1 := (((Real.differentiable_sin.pow 2).mul (hAbar_diff 0 0)).sub
      (((Real.differentiable_cos.const_mul 2).mul Real.differentiable_sin).mul
        (hAbar_diff 0 1))).add ((Real.differentiable_cos.pow 2).mul (hAbar_diff 1 1))
    convert h1 using 1
    funext s
    simp [haθθ_formula]
  -- Local polar chart around any y₀ ≠ 0
  have hlocal : ∀ y₀ : Euc 2, y₀ ≠ 0 →
      ∃ (U : Set (Euc 2)) (φ : Euc 2 → ℝ),
        IsOpen U ∧ y₀ ∈ U ∧
        (∀ y ∈ U, y ≠ 0) ∧
        (∀ y ∈ U, y 0 = ‖y‖ * Real.cos (φ y) ∧ y 1 = ‖y‖ * Real.sin (φ y)) ∧
        (∀ y ∈ U, ψ (Complex.arg ⟨y 0, y 1⟩) = ψ (φ y) ∧
          Abar (Complex.arg ⟨y 0, y 1⟩) = Abar (φ y)) ∧
        ContDiffAt ℝ 2 φ y₀ ∧
        (∀ y ∈ U, HasFDerivAt φ
          ((-Real.sin (φ y) / ‖y‖) • coordCLM 0 + (Real.cos (φ y) / ‖y‖) • coordCLM 1) y) := by
    intro y₀ hy₀
    let θ₀ : ℝ := Complex.arg ⟨y₀ 0, y₀ 1⟩
    let u : Euc 2 → ℝ := fun y => Real.cos θ₀ * y 0 + Real.sin θ₀ * y 1
    let v : Euc 2 → ℝ := fun y => -Real.sin θ₀ * y 0 + Real.cos θ₀ * y 1
    let U : Set (Euc 2) := {y : Euc 2 | 0 < u y}
    let φ : Euc 2 → ℝ := fun y => θ₀ + Real.arctan (v y / u y)
    have hz₀_ne : (⟨y₀ 0, y₀ 1⟩ : ℂ) ≠ 0 := by
      intro h
      have h0 : y₀ 0 = 0 := congrArg Complex.re h
      have h1 : y₀ 1 = 0 := congrArg Complex.im h
      have hsq := euc2_norm_sq y₀
      rw [h0, h1] at hsq
      have : ‖y₀‖ = 0 := by nlinarith [norm_nonneg y₀]
      exact hy₀ (norm_eq_zero.mp this)
    have hnorm0 : ‖(⟨y₀ 0, y₀ 1⟩ : ℂ)‖ = ‖y₀‖ := complex_norm_eq_euc2_norm y₀
    have hy₀_cos : y₀ 0 = ‖y₀‖ * Real.cos θ₀ := by
      have hc := Complex.cos_arg hz₀_ne
      rw [hnorm0] at hc
      dsimp only at hc
      have hr : ‖y₀‖ ≠ 0 := norm_ne_zero_iff.mpr hy₀
      rw [eq_div_iff hr] at hc
      linarith
    have hy₀_sin : y₀ 1 = ‖y₀‖ * Real.sin θ₀ := by
      have hs := Complex.sin_arg (⟨y₀ 0, y₀ 1⟩ : ℂ)
      rw [hnorm0] at hs
      dsimp only at hs
      have hr : ‖y₀‖ ≠ 0 := norm_ne_zero_iff.mpr hy₀
      rw [eq_div_iff hr] at hs
      linarith
    have hu_cont : Continuous u :=
      (continuous_const.mul (coordCLM 0).continuous).add
        (continuous_const.mul (coordCLM 1).continuous)
    have hU_open : IsOpen U := isOpen_lt continuous_const hu_cont
    have hy₀_U : y₀ ∈ U := by
      show 0 < u y₀
      dsimp [u]
      rw [hy₀_cos, hy₀_sin]
      have h1 : Real.cos θ₀ * (‖y₀‖ * Real.cos θ₀) + Real.sin θ₀ * (‖y₀‖ * Real.sin θ₀) =
          ‖y₀‖ * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by ring
      rw [h1, Real.cos_sq_add_sin_sq, mul_one]
      exact norm_pos_iff.mpr hy₀
    have hU_ne : ∀ y ∈ U, y ≠ 0 := by
      intro y hy h0
      have : u y = 0 := by simp [u, h0]
      linarith [show 0 < u y from hy]
    have huv_sq : ∀ y : Euc 2, u y ^ 2 + v y ^ 2 = ‖y‖ ^ 2 := by
      intro y
      rw [euc2_norm_sq y]
      dsimp [u, v]
      calc (Real.cos θ₀ * y 0 + Real.sin θ₀ * y 1) ^ 2 +
            (-Real.sin θ₀ * y 0 + Real.cos θ₀ * y 1) ^ 2
          = (Real.sin θ₀ ^ 2 + Real.cos θ₀ ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by ring
        _ = y 0 ^ 2 + y 1 ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]
    have hpolar : ∀ y ∈ U, y 0 = ‖y‖ * Real.cos (φ y) ∧ y 1 = ‖y‖ * Real.sin (φ y) := by
      intro y hy
      have huy : 0 < u y := hy
      have hr_pos : 0 < ‖y‖ := norm_pos_iff.mpr (hU_ne y hy)
      let δ : ℝ := Real.arctan (v y / u y)
      have hcosδ_pos : 0 < Real.cos δ :=
        Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
      have htanδ : Real.sin δ / Real.cos δ = v y / u y := by
        rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
      have hu_eq : u y = ‖y‖ * Real.cos δ := by
        have h1 : u y ^ 2 * (1 + (Real.sin δ / Real.cos δ) ^ 2) = ‖y‖ ^ 2 := by
          rw [htanδ, ← huv_sq y, div_pow, mul_add, mul_one,
            mul_div_cancel₀ _ (pow_ne_zero 2 (ne_of_gt huy))]
        have h2 : 1 + (Real.sin δ / Real.cos δ) ^ 2 = 1 / Real.cos δ ^ 2 := by
          rw [div_pow, one_add_div (pow_ne_zero 2 (ne_of_gt hcosδ_pos)), Real.cos_sq_add_sin_sq]
        rw [h2, mul_one_div, div_eq_iff (pow_ne_zero 2 (ne_of_gt hcosδ_pos))] at h1
        have hsq : u y ^ 2 = (‖y‖ * Real.cos δ) ^ 2 := by rw [mul_pow]; linarith
        nlinarith [huy, mul_pos hr_pos hcosδ_pos]
      have hv_eq : v y = ‖y‖ * Real.sin δ := by
        have hne1 := ne_of_gt huy
        have hne2 := ne_of_gt hcosδ_pos
        have hcross : v y * Real.cos δ = u y * Real.sin δ := by
          rw [div_eq_div_iff hne2 hne1] at htanδ
          linarith
        rw [hu_eq] at hcross
        have : (v y - ‖y‖ * Real.sin δ) * Real.cos δ = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact absurd h hne2
      have hy0_inv : y 0 = Real.cos θ₀ * u y - Real.sin θ₀ * v y := by
        dsimp [u, v]
        calc y 0 = (Real.sin θ₀ ^ 2 + Real.cos θ₀ ^ 2) * y 0 := by
              rw [Real.sin_sq_add_cos_sq, one_mul]
          _ = Real.cos θ₀ * (Real.cos θ₀ * y 0 + Real.sin θ₀ * y 1) -
              Real.sin θ₀ * (-Real.sin θ₀ * y 0 + Real.cos θ₀ * y 1) := by ring
      have hy1_inv : y 1 = Real.sin θ₀ * u y + Real.cos θ₀ * v y := by
        dsimp [u, v]
        calc y 1 = (Real.sin θ₀ ^ 2 + Real.cos θ₀ ^ 2) * y 1 := by
              rw [Real.sin_sq_add_cos_sq, one_mul]
          _ = Real.sin θ₀ * (Real.cos θ₀ * y 0 + Real.sin θ₀ * y 1) +
              Real.cos θ₀ * (-Real.sin θ₀ * y 0 + Real.cos θ₀ * y 1) := by ring
      constructor
      · rw [hy0_inv, hu_eq, hv_eq]
        dsimp [φ, δ]
        rw [Real.cos_add]
        ring
      · rw [hy1_inv, hu_eq, hv_eq]
        dsimp [φ, δ]
        rw [Real.sin_add]
        ring
    have hper_eq : ∀ y ∈ U, ψ (Complex.arg ⟨y 0, y 1⟩) = ψ (φ y) ∧
        Abar (Complex.arg ⟨y 0, y 1⟩) = Abar (φ y) := by
      intro y hy
      have hy_ne := hU_ne y hy
      have hr_ne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy_ne
      have hz_ne : (⟨y 0, y 1⟩ : ℂ) ≠ 0 := by
        intro h
        have h0 : y 0 = 0 := congrArg Complex.re h
        have h1 : y 1 = 0 := congrArg Complex.im h
        have hsq := euc2_norm_sq y
        rw [h0, h1] at hsq
        exact hy_ne (norm_eq_zero.mp (by nlinarith [norm_nonneg y]))
      have hc : Real.cos (Complex.arg ⟨y 0, y 1⟩) = Real.cos (φ y) := by
        rw [Complex.cos_arg hz_ne, complex_norm_eq_euc2_norm y]
        dsimp only
        rw [(hpolar y hy).1, mul_div_cancel_left₀ _ hr_ne]
      have hs : Real.sin (Complex.arg ⟨y 0, y 1⟩) = Real.sin (φ y) := by
        rw [Complex.sin_arg, complex_norm_eq_euc2_norm y]
        dsimp only
        rw [(hpolar y hy).2, mul_div_cancel_left₀ _ hr_ne]
      obtain ⟨k, hk⟩ := exists_int_eq_of_cos_sin_eq hc hs
      rw [hk]
      exact ⟨periodic_add_int_mul hψ_per (φ y) k, periodic_add_int_mul hAbar_per (φ y) k⟩
    have hφ_c2 : ContDiffAt ℝ 2 φ y₀ := by
      have hu_s : ContDiffAt ℝ 2 u y₀ :=
        ((contDiff_const.mul (coordCLM 0).contDiff).add
          (contDiff_const.mul (coordCLM 1).contDiff)).contDiffAt.of_le le_top
      have hv_s : ContDiffAt ℝ 2 v y₀ :=
        ((contDiff_const.mul (coordCLM 0).contDiff).add
          (contDiff_const.mul (coordCLM 1).contDiff)).contDiffAt.of_le le_top
      have hdiv_s : ContDiffAt ℝ 2 (fun y => v y / u y) y₀ :=
        hv_s.div hu_s (ne_of_gt hy₀_U)
      exact contDiffAt_const.add (contDiff_two_arctan.contDiffAt.comp y₀ hdiv_s)
    have hφ_fderiv : ∀ y ∈ U, HasFDerivAt φ
        ((-Real.sin (φ y) / ‖y‖) • coordCLM 0 + (Real.cos (φ y) / ‖y‖) • coordCLM 1) y := by
      intro y hy
      have huy : 0 < u y := hy
      have hr_pos : 0 < ‖y‖ := norm_pos_iff.mpr (hU_ne y hy)
      have hu_fd : HasFDerivAt u (Real.cos θ₀ • coordCLM 0 + Real.sin θ₀ • coordCLM 1) y :=
        (((coordCLM 0).hasFDerivAt.const_mul (Real.cos θ₀)).add
          ((coordCLM 1).hasFDerivAt.const_mul (Real.sin θ₀))).congr_of_eventuallyEq
          (Eventually.of_forall fun z => by simp [u, coordCLM_apply])
      have hv_fd : HasFDerivAt v ((-Real.sin θ₀) • coordCLM 0 + Real.cos θ₀ • coordCLM 1) y :=
        (((coordCLM 0).hasFDerivAt.const_mul (-Real.sin θ₀)).add
          ((coordCLM 1).hasFDerivAt.const_mul (Real.cos θ₀))).congr_of_eventuallyEq
          (Eventually.of_forall fun z => by simp [v, coordCLM_apply])
      have hinv_fd : HasFDerivAt (fun z => (u z)⁻¹)
          ((-(u y ^ 2)⁻¹) • (Real.cos θ₀ • coordCLM 0 + Real.sin θ₀ • coordCLM 1)) y :=
        ((hasDerivAt_inv (ne_of_gt huy)).comp_hasFDerivAt y hu_fd).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl)
      have hdiv_fd : HasFDerivAt (fun z => v z / u z)
          ((u y)⁻¹ • ((-Real.sin θ₀) • coordCLM 0 + Real.cos θ₀ • coordCLM 1) +
            v y • ((-(u y ^ 2)⁻¹) • (Real.cos θ₀ • coordCLM 0 + Real.sin θ₀ • coordCLM 1))) y := by
        have hm : HasFDerivAt (fun z => v z / u z) _ y :=
          (hv_fd.mul hinv_fd).congr_of_eventuallyEq
            (Eventually.of_forall fun z => by simp [div_eq_mul_inv])
        convert hm using 1
        ext z
        simp [smul_eq_mul]
        ring
      have harctan_fd := (Real.hasDerivAt_arctan' (v y / u y)).comp_hasFDerivAt y hdiv_fd
      have hφ_fd : HasFDerivAt φ _ y :=
        (harctan_fd.const_add θ₀).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [φ])
      convert hφ_fd using 1
      ext z
      simp [smul_eq_mul, coordCLM_apply]
      have hdenom : 1 + (v y / u y) ^ 2 = ‖y‖ ^ 2 / u y ^ 2 := by
        rw [← huv_sq y, div_pow, one_add_div (pow_ne_zero 2 (ne_of_gt huy))]
      rw [hdenom]
      have hnum0 : (-Real.sin θ₀) * u y - v y * Real.cos θ₀ = -(y 1) := by
        dsimp [u, v]
        calc (-Real.sin θ₀) * (Real.cos θ₀ * y 0 + Real.sin θ₀ * y 1) -
              (-Real.sin θ₀ * y 0 + Real.cos θ₀ * y 1) * Real.cos θ₀
            = -((Real.sin θ₀ ^ 2 + Real.cos θ₀ ^ 2) * y 1) := by ring
          _ = -(y 1) := by rw [Real.sin_sq_add_cos_sq, one_mul]
      have hnum1 : Real.cos θ₀ * u y - v y * Real.sin θ₀ = y 0 := by
        dsimp [u, v]
        calc Real.cos θ₀ * (Real.cos θ₀ * y 0 + Real.sin θ₀ * y 1) -
              (-Real.sin θ₀ * y 0 + Real.cos θ₀ * y 1) * Real.sin θ₀
            = (Real.sin θ₀ ^ 2 + Real.cos θ₀ ^ 2) * y 0 := by ring
          _ = y 0 := by rw [Real.sin_sq_add_cos_sq, one_mul]
      have hne_u := ne_of_gt huy
      have hne_r := ne_of_gt hr_pos
      rw [(hpolar y hy).2] at hnum0
      rw [(hpolar y hy).1] at hnum1
      have hsimp : (‖y‖ ^ 2 / u y ^ 2)⁻¹ *
          ((u y)⁻¹ * (-Real.sin θ₀ * z 0 + Real.cos θ₀ * z 1) +
            v y * (-(u y ^ 2)⁻¹ * (Real.cos θ₀ * z 0 + Real.sin θ₀ * z 1))) =
          ((-Real.sin θ₀ * u y - v y * Real.cos θ₀) * z 0 +
           (Real.cos θ₀ * u y - v y * Real.sin θ₀) * z 1) / ‖y‖ ^ 2 := by
        field_simp
        ring
      have hgoal : -Real.sin (φ y) / ‖y‖ * z 0 + Real.cos (φ y) / ‖y‖ * z 1 =
          (‖y‖ ^ 2 / u y ^ 2)⁻¹ *
          ((u y)⁻¹ * (-Real.sin θ₀ * z 0 + Real.cos θ₀ * z 1) +
            v y * (-(u y ^ 2)⁻¹ * (Real.cos θ₀ * z 0 + Real.sin θ₀ * z 1))) := by
        rw [hsimp, hnum0, hnum1]
        field_simp
      rw [hgoal]
      ring
    exact ⟨U, φ, hU_open, hy₀_U, hU_ne, hpolar, hper_eq, hφ_c2, hφ_fderiv⟩
  -- Part A: ContDiffOn ℝ 2 w {y | y ≠ 0}
  refine ⟨?_, ?_⟩
  · intro y₀ hy₀
    obtain ⟨U, φ, hU_open, hy₀_U, _, _, hper_eq, hφ_c2, _⟩ := hlocal y₀ hy₀
    have hev : w =ᶠ[𝓝 y₀] (fun y => (y 0 ^ 2 + y 1 ^ 2) ^ (α / 2) * ψ (φ y)) := by
      filter_upwards [hU_open.mem_nhds hy₀_U] with y hy
      dsimp [w]
      rw [(hper_eq y hy).1]
      congr 1
      have hs : 0 ≤ y 0 ^ 2 + y 1 ^ 2 := by positivity
      have hnorm : ‖y‖ = Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := by
        rw [← euc2_norm_sq y, Real.sqrt_sq (norm_nonneg y)]
      rw [hnorm, Real.sqrt_eq_rpow, ← Real.rpow_mul hs]
      congr 1
      ring
    have hsq_pos : 0 < y₀ 0 ^ 2 + y₀ 1 ^ 2 := by
      rw [← euc2_norm_sq y₀]
      exact pow_pos (norm_pos_iff.mpr hy₀) 2
    have hsq_c2 : ContDiffAt ℝ 2 (fun y : Euc 2 => y 0 ^ 2 + y 1 ^ 2) y₀ :=
      (((coordCLM 0).contDiff.pow 2).add ((coordCLM 1).contDiff.pow 2)).contDiffAt.of_le le_top
    have hr_c2 : ContDiffAt ℝ 2 (fun y : Euc 2 => (y 0 ^ 2 + y 1 ^ 2) ^ (α / 2)) y₀ := by
      simpa [Function.comp_def] using (contDiffAt_rpow_of_pos (p := α / 2) hsq_pos).comp y₀ hsq_c2
    have hψφ_c2 : ContDiffAt ℝ 2 (fun y : Euc 2 => ψ (φ y)) y₀ :=
      hψ_c2.contDiffAt.comp y₀ hφ_c2
    exact (hr_c2.mul hψφ_c2).congr_of_eventuallyEq hev |>.contDiffWithinAt
  -- Part B: divVec (fluxVec Afield w) y₀ = 0 for all y₀ ≠ 0
  · intro y₀ hy₀
    obtain ⟨U, φ, hU_open, hy₀_U, hU_ne, hpolar, hper_eq, _, hφ_fderiv⟩ := hlocal y₀ hy₀
    -- Compute gradVec w y on U
    let F_r : ℝ → ℝ := fun s => α * a_rr s * ψ s + a_rθ s * deriv ψ s
    let F_t : ℝ → ℝ := fun s => α * a_rθ s * ψ s + a_θθ s * deriv ψ s
    have hflux_eq : ∀ y ∈ U,
        fluxVec Afield w y 0 =
          ‖y‖ ^ (α - 1) * (F_r (φ y) * Real.cos (φ y) - F_t (φ y) * Real.sin (φ y)) ∧
        fluxVec Afield w y 1 =
          ‖y‖ ^ (α - 1) * (F_r (φ y) * Real.sin (φ y) + F_t (φ y) * Real.cos (φ y)) := by
      intro y hy
      have hy_ne := hU_ne y hy
      have hr_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      have hr_fd := hasFDerivAt_euc2_norm_rpow hy_ne α
      have hψφ_fd := (hψ_diff (φ y)).hasDerivAt.comp_hasFDerivAt y (hφ_fderiv y hy)
      have hw_fd : HasFDerivAt w _ y := (hr_fd.mul hψφ_fd).congr_of_eventuallyEq (by
        filter_upwards [hU_open.mem_nhds hy] with z hz
        simp [w, (hper_eq z hz).1])
      have hrA : ‖y‖ ^ α = ‖y‖ ^ (α - 1) * ‖y‖ := by
        rw [← Real.rpow_add_one hr_pos.ne', sub_add_cancel]
      have hrB : ‖y‖ ^ (α - 2) = ‖y‖ ^ (α - 1) / ‖y‖ := by
        rw [← Real.rpow_sub_one hr_pos.ne']
        congr 1; ring
      have hr_ne : ‖y‖ ≠ 0 := ne_of_gt hr_pos
      have hgrad0 : gradVec w y 0 =
          ‖y‖ ^ (α - 1) * (α * ψ (φ y) * Real.cos (φ y) - deriv ψ (φ y) * Real.sin (φ y)) := by
        dsimp [gradVec]
        simp only [euc2_equiv_symm_apply, hw_fd.fderiv]
        simp [smul_eq_mul, coordCLM_single]
        rw [(hpolar y hy).1, hrA, hrB]
        field_simp
        ring
      have hgrad1 : gradVec w y 1 =
          ‖y‖ ^ (α - 1) * (α * ψ (φ y) * Real.sin (φ y) + deriv ψ (φ y) * Real.cos (φ y)) := by
        dsimp [gradVec]
        simp only [euc2_equiv_symm_apply, hw_fd.fderiv]
        simp [smul_eq_mul, coordCLM_single]
        rw [(hpolar y hy).2, hrA, hrB]
        field_simp
        ring
      change (Matrix.toEuclideanLin (Afield y) (gradVec w y)) 0 = _ ∧
        (Matrix.toEuclideanLin (Afield y) (gradVec w y)) 1 = _
      dsimp [Afield]
      rw [(hper_eq y hy).2]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hsymm_entry (φ y), hgrad0, hgrad1]
      dsimp [F_r, F_t]
      rw [harr_formula (φ y), harθ_formula (φ y), haθθ_formula (φ y)]
      constructor
      · trans (‖y‖ ^ (α - 1) * (Real.sin (φ y) ^ 2 + Real.cos (φ y) ^ 2) *
            (Abar (φ y) 0 0 * (α * ψ (φ y) * Real.cos (φ y) - deriv ψ (φ y) * Real.sin (φ y)) +
             Abar (φ y) 0 1 * (α * ψ (φ y) * Real.sin (φ y) + deriv ψ (φ y) * Real.cos (φ y))))
        · rw [Real.sin_sq_add_cos_sq, mul_one]; ring
        · ring
      · trans (‖y‖ ^ (α - 1) * (Real.sin (φ y) ^ 2 + Real.cos (φ y) ^ 2) *
            (Abar (φ y) 0 1 * (α * ψ (φ y) * Real.cos (φ y) - deriv ψ (φ y) * Real.sin (φ y)) +
             Abar (φ y) 1 1 * (α * ψ (φ y) * Real.sin (φ y) + deriv ψ (φ y) * Real.cos (φ y))))
        · rw [Real.sin_sq_add_cos_sq, mul_one]; ring
        · ring
    -- Differentiate the two flux components at y₀
    have hFr_diff : Differentiable ℝ F_r :=
      ((harr_diff.const_mul α).mul hψ_diff).add (harθ_diff.mul hψ'_diff)
    have hFt_diff : Differentiable ℝ F_t :=
      ((harθ_diff.const_mul α).mul hψ_diff).add (haθθ_diff.mul hψ'_diff)
    let G₀ : ℝ → ℝ := fun s => F_r s * Real.cos s - F_t s * Real.sin s
    let G₁ : ℝ → ℝ := fun s => F_r s * Real.sin s + F_t s * Real.cos s
    have hG₀_d : HasDerivAt G₀
        (deriv F_r (φ y₀) * Real.cos (φ y₀) - F_r (φ y₀) * Real.sin (φ y₀) -
          deriv F_t (φ y₀) * Real.sin (φ y₀) - F_t (φ y₀) * Real.cos (φ y₀)) (φ y₀) := by
      have h1 : HasDerivAt G₀ _ (φ y₀) :=
        (((hFr_diff (φ y₀)).hasDerivAt.mul (Real.hasDerivAt_cos (φ y₀))).sub
          ((hFt_diff (φ y₀)).hasDerivAt.mul (Real.hasDerivAt_sin (φ y₀)))).congr_of_eventuallyEq
          (Eventually.of_forall fun s => by simp [G₀])
      convert h1 using 1; ring
    have hG₁_d : HasDerivAt G₁
        (deriv F_r (φ y₀) * Real.sin (φ y₀) + F_r (φ y₀) * Real.cos (φ y₀) +
          deriv F_t (φ y₀) * Real.cos (φ y₀) - F_t (φ y₀) * Real.sin (φ y₀)) (φ y₀) := by
      have h1 : HasDerivAt G₁ _ (φ y₀) :=
        (((hFr_diff (φ y₀)).hasDerivAt.mul (Real.hasDerivAt_sin (φ y₀))).add
          ((hFt_diff (φ y₀)).hasDerivAt.mul (Real.hasDerivAt_cos (φ y₀)))).congr_of_eventuallyEq
          (Eventually.of_forall fun s => by simp [G₁])
      convert h1 using 1; ring
    have hrp_fd := hasFDerivAt_euc2_norm_rpow hy₀ (α - 1)
    have hφ0_fd := hφ_fderiv y₀ hy₀_U
    have hF0_fd : HasFDerivAt (fun z => fluxVec Afield w z 0) _ y₀ :=
      (hrp_fd.mul (hG₀_d.comp_hasFDerivAt y₀ hφ0_fd)).congr_of_eventuallyEq (by
        filter_upwards [hU_open.mem_nhds hy₀_U] with z hz
        simp [(hflux_eq z hz).1, G₀])
    have hF1_fd : HasFDerivAt (fun z => fluxVec Afield w z 1) _ y₀ :=
      (hrp_fd.mul (hG₁_d.comp_hasFDerivAt y₀ hφ0_fd)).congr_of_eventuallyEq (by
        filter_upwards [hU_open.mem_nhds hy₀_U] with z hz
        simp [(hflux_eq z hz).2, G₁])
    -- Show α * F_r (φ y₀) + deriv F_t (φ y₀) = - angularPencil a_rr a_rθ a_θθ α ψ (φ y₀) = 0
    have hFt_deriv : deriv F_t (φ y₀) =
        α * deriv (fun s => a_rθ s * ψ s) (φ y₀) + deriv (fun s => a_θθ s * deriv ψ s) (φ y₀) := by
      have hprod1 : DifferentiableAt ℝ (fun s => a_rθ s * ψ s) (φ y₀) :=
        (harθ_diff (φ y₀)).mul (hψ_diff (φ y₀))
      have hprod2 : DifferentiableAt ℝ (fun s => a_θθ s * deriv ψ s) (φ y₀) :=
        (haθθ_diff (φ y₀)).mul (hψ'_diff (φ y₀))
      have h1 : HasDerivAt (fun s => α * (a_rθ s * ψ s))
          (α * deriv (fun s => a_rθ s * ψ s) (φ y₀)) (φ y₀) :=
        (hprod1.hasDerivAt.const_mul α).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => by simp)
      have h2 : HasDerivAt (fun s => a_θθ s * deriv ψ s)
          (deriv (fun s => a_θθ s * deriv ψ s) (φ y₀)) (φ y₀) :=
        hprod2.hasDerivAt
      have hsum : HasDerivAt F_t
          (α * deriv (fun s => a_rθ s * ψ s) (φ y₀) + deriv (fun s => a_θθ s * deriv ψ s) (φ y₀))
          (φ y₀) :=
        (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun s => by
          dsimp [F_t]; ring)
      exact hsum.deriv
    have hQ0 := hQ (φ y₀)
    dsimp [angularPencil] at hQ0
    have hzero : α * F_r (φ y₀) + deriv F_t (φ y₀) = 0 := by
      rw [hFt_deriv]
      dsimp [F_r]
      linarith
    -- Evaluate divVec at y₀
    dsimp [divVec]
    rw [Fin.sum_univ_two, hF0_fd.fderiv, hF1_fd.fderiv]
    simp [smul_eq_mul, coordCLM_single]
    have hr_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
    have hrA : ‖y₀‖ ^ (α - 1) = ‖y₀‖ ^ (α - 2) * ‖y₀‖ := by
      rw [← Real.rpow_add_one hr_pos.ne']
      congr 1; ring
    have hrB : ‖y₀‖ ^ (α - 1 - 2) = ‖y₀‖ ^ (α - 2) / ‖y₀‖ := by
      rw [← Real.rpow_sub_one hr_pos.ne']
      congr 1; ring
    rw [(hpolar y₀ hy₀_U).1, (hpolar y₀ hy₀_U).2, hrA, hrB]
    dsimp [G₀, G₁]
    trans (‖y₀‖ ^ (α - 2) * (Real.sin (φ y₀) ^ 2 + Real.cos (φ y₀) ^ 2) *
        (α * F_r (φ y₀) + deriv F_t (φ y₀)))
    · have hr_ne : ‖y₀‖ ≠ 0 := ne_of_gt hr_pos
      field_simp
      ring
    · rw [Real.sin_sq_add_cos_sq, mul_one, hzero, mul_zero]

end AlmostPeriodicLipschitzFailure
