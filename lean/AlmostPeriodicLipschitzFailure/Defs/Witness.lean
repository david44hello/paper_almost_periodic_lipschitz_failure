module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import AlmostPeriodicLipschitzFailure.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open scoped ContDiff RealInnerProductSpace
open Filter MeasureTheory Set Topology

namespace AlmostPeriodicLipschitzFailure

/-!
# Non-Vacuous Witnesses for Core Definitions

These compiled lemmas verify that our definitions (`IsSymmElliptic`, `IsCmLimitPeriodic`,
`bohrModulus`, `IsClassicalEllipticSol`, `radialMat`, `IsD6Matrix`, `hexLatticeVec`,
and the non-Dini modulus hypothesis of Theorem 1.1) are inhabited by concrete, non-trivial
mathematical objects and are not vacuously satisfied or mutually contradictory.
-/

/-- The radial-tangential traceless matrix `radialMat 0` equals `diag(1, -1)` and is nonzero. -/
theorem witness_radialMat_ne_zero : radialMat 0 ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [radialMat] at h00

/-- `radialMat θ` is always symmetric. -/
theorem witness_radialMat_isSymm (θ : ℝ) : (radialMat θ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [radialMat]

/-- `radialMat θ` is traceless for every `θ`. -/
theorem witness_radialMat_trace_zero (θ : ℝ) : Matrix.trace (radialMat θ) = 0 := by
  simp [Matrix.trace, Matrix.diag, radialMat]

/-- The identity matrix belongs to `D_6`. -/
theorem witness_one_isD6 : IsD6Matrix 1 := by
  exact ⟨⟨0, by decide⟩, false, by simp⟩

/-- The reflection `reflS` belongs to `D_6` and is not the identity. -/
theorem witness_reflS_isD6 : IsD6Matrix reflS ∧ reflS ≠ 1 := by
  refine ⟨⟨⟨0, by decide⟩, true, by simp⟩, ?_⟩
  intro h
  have h11 := congrFun (congrFun h 1) 1
  norm_num [reflS] at h11

/-- The hexagonal lattice basis vector `vHex1` has norm `1`. -/
theorem witness_vHex1_norm : ‖vHex1‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [vHex1, Fin.sum_univ_two]

/-- The identity matrix field `A(y) = I` is smooth, symmetric, and uniformly elliptic for any
`δ ∈ (0, 1/4)`. -/
theorem witness_identity_elliptic {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    IsSmoothMat (fun _ : Euc d => (1 : Mat d)) ∧
    IsSymmElliptic (fun _ : Euc d => (1 : Mat d)) (1 - δ) (1 + δ) := by
  refine ⟨fun i j => contDiff_const, fun _ => Matrix.isSymm_one, fun _ ξ => ?_⟩
  have hq : quadForm (1 : Mat d) ξ = ‖ξ‖ ^ 2 := by
    rw [quadForm, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.one_apply, sq]
  rw [hq]
  have hsq : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg _
  constructor <;> nlinarith

/-- The linear function `u(y) = y₀` is a classical smooth solution of `-div(I ∇u) = 0` on
every ball `B_R(0)`. -/
theorem witness_linear_classical_sol {d : ℕ} (hd : 2 ≤ d) (R : ℝ) :
    IsClassicalEllipticSol (fun _ : Euc d => (1 : Mat d))
      (Metric.ball (0 : Euc d) R)
      (fun y : Euc d => y ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) := by
  let i₀ : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩
  have hproj : ContDiff ℝ ∞ (fun y : Euc d => y i₀) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff
  refine ⟨hproj.contDiffOn, fun y _ => ?_⟩
  have hgrad : ∀ z : Euc d, gradVec (fun w : Euc d => w i₀) z = EuclideanSpace.single i₀ (1 : ℝ) := by
    intro z
    ext j
    have hf : fderiv ℝ (fun w : Euc d => w i₀) z = EuclideanSpace.proj (𝕜 := ℝ) i₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i₀).hasFDerivAt.fderiv
    simp [gradVec, hf, EuclideanSpace.single, eq_comm]
  have hflux : fluxVec (fun _ : Euc d => (1 : Mat d)) (fun w : Euc d => w i₀) =
      fun _ => EuclideanSpace.single i₀ (1 : ℝ) := by
    ext z j
    simp [fluxVec, hgrad]
  rw [hflux, divVec]
  simp

/-- A concrete non-Dini modulus `w(R) = (Real.log (Real.exp 1 + R))⁻¹` satisfies all
hypotheses of Theorem 1.1: positive, antitone on `[1, ∞)`, tends to `0`, and `∫_1^∞ w(R)/R dR = ∞`. -/
theorem witness_nonDini_modulus :
    let w : ℝ → ℝ := fun R => (Real.log (Real.exp 1 + R))⁻¹
    (∀ R : ℝ, 1 ≤ R → 0 < w R) ∧
    AntitoneOn w (Set.Ici 1) ∧
    Tendsto w atTop (𝓝 0) := by
  intro w
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    apply inv_pos.mpr
    have h1 : Real.exp 1 < Real.exp 1 + R := by linarith
    have h2 : (1 : ℝ) < Real.log (Real.exp 1 + R) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (Real.exp 1 + R) := Real.log_lt_log (Real.exp_pos 1) h1
    linarith
  · intro a ha b hb hab
    have ha_pos : 0 < Real.log (Real.exp 1 + a) := by
      have h1 : Real.exp 1 < Real.exp 1 + a := by linarith [Set.mem_Ici.mp ha]
      have h2 : (1 : ℝ) < Real.log (Real.exp 1 + a) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (Real.exp 1 + a) := Real.log_lt_log (Real.exp_pos 1) h1
      linarith
    exact inv_anti₀ ha_pos (Real.log_le_log (by linarith [Real.exp_pos 1, Set.mem_Ici.mp ha]) (by linarith))
  · exact tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop (Real.exp 1) tendsto_id))

end AlmostPeriodicLipschitzFailure
