module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import AlmostPeriodicLipschitzFailure.Defs.Basic
public import AlmostPeriodicLipschitzFailure.Proofs.MainTheorem1
public import AlmostPeriodicLipschitzFailure.Proofs.Theorem12
public import AlmostPeriodicLipschitzFailure.Proofs.Corollary13

@[expose] public section

open scoped ContDiff RealInnerProductSpace
open Filter MeasureTheory Set Topology

namespace AlmostPeriodicLipschitzFailure

/-!
# Main Theorems and Corollary

This module states the three headline results of
*Armstrong and Shen's (2016) Question Answered: No, Uniform Lipschitz Estimates Can Fail
in Almost-Periodic Homogenization* (version 1):
- `theorem_1_1` (Theorem 1.1): Failure of uniform large-scale `L²` and interior Lipschitz
  regularity and necessity of the Dini integrability condition in all dimensions `d ≥ 2`.
- `theorem_1_2` (Theorem 1.2): Fixed linear Dirichlet datum (`v_n(x) = x₁`) gradient blow-up
  on the unit disk in `d = 2` (and large-scale/interior blow-up in all `d ≥ 2`) for a smooth
  limit-periodic matrix field.
- `corollary_1_3` (Corollary 1.3): Continuous `C⁰(𝕋²_hex × 𝕋²_hex)` Liouville quasiperiodic
  counterexample with smooth physical-space restriction failing large-scale/interior Lipschitz
  estimates in all `d ≥ 2` and fixed linear Dirichlet datum Lipschitz estimates in `d = 2`.

Every theorem takes `hPDE : ClassicalEllipticPDE` explicitly as a typed `Prop` hypothesis
collecting standard textbook elliptic PDE existence and regularity results (zero custom axioms).
-/

/-- **Theorem 1.1 (Failure of uniform Lipschitz regularity and necessity of the Dini condition).**
For every dimension `d ≥ 2`, ellipticity contrast `δ ∈ (0, 1/4)`, and non-increasing positive
modulus `ω : [1, ∞) → (0, ∞)` with `ω(R) → 0` and `∫_1^∞ ω(R)/R dR = +∞`, given
`hPDE : ClassicalEllipticPDE`, there exists a smooth symmetric matrix field `A : ℝ^d → Sym(d)`
satisfying:
1. `(1 - δ) I ≤ A(y) ≤ (1 + δ) I` for all `y ∈ ℝ^d`;
2. `A` is `C^∞` limit-periodic (approximated in every `C^m(ℝ^d)` norm by lattice-periodic
   smooth symmetric fields `A_J`);
3. `ρ_A(R) ≤ ω(R)` for every `R ≥ 1`;
4. There exist `1 ≤ r_n < R_n → ∞` (`r_n / R_n → 0`) and smooth solutions `u_n` of
   `-div(A ∇u_n) = 0` on `B_{R_n}(0)` whose `L²` gradient averages blow up as
   `(⨍_{B_{r_n}} |∇u_n|²)^{1/2} / (⨍_{B_{R_n}} |∇u_n|²)^{1/2} → +∞`, and whose
   mean-subtracted rescalings `v_n(x) = R_n⁻¹ (u_n(R_n x) - ⨍_{B_{R_n}} u_n)` solve
   `-div(A(R_n ·) ∇v_n) = 0` on `B_1(0)` with
   `‖∇v_n‖_{L^∞(B_{1/2})} / ‖v_n‖_{L²(B_1)} → +∞`. -/
theorem theorem_1_1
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
          ballLinfGrad (1 / 2) v / ballL2Norm 1 v) atTop atTop :=
  theorem_1_1_proof hPDE hd hδ0 hδ1 hw_pos hw_anti hw_zero hw_nonDini

/-- **Theorem 1.2 (Fixed linear Dirichlet datum blow-up for smooth limit-periodic media).**
For every dimension `d ≥ 2` and ellipticity contrast `δ ∈ (0, 1/4)`, given
`hPDE : ClassicalEllipticPDE`, there exists a smooth symmetric `C^∞` limit-periodic matrix
field `A : ℝ^d → Sym(d)` with `(1 - δ) I ≤ A ≤ (1 + δ) I` such that:
1. Both the large-scale `L²` gradient blow-up (1.5) and the interior Lipschitz blow-up (1.6)
   hold in `ℝ^d`;
2. When `d = 2`, there exist `ε_n → 0⁺` and smooth solutions `v_n ∈ C^∞(closedBall 0 1)`
   of `-div(A(x/ε_n) ∇v_n) = 0` on `B_1(0)` with `v_n(x) = x₁` on `∂B_1(0)`,
   `|v_n(x)| ≤ 1` on `B_1(0)`, `‖∇v_n‖_{L²(B_1)} ≤ 2√π`, and
   `‖∇v_n‖_{L^∞(B_{1/2})} → +∞`. -/
theorem theorem_1_2
    (hPDE : ClassicalEllipticPDE)
    {d : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    ∃ A : Euc d → Mat d,
      IsSmoothMat A ∧
      IsSymmElliptic A (1 - δ) (1 + δ) ∧
      IsCmLimitPeriodic A ∧
      (∃ (r R : ℕ → ℝ) (u : ℕ → Euc d → ℝ),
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
          ballLinfGrad (1 / 2) v / ballL2Norm 1 v) atTop atTop) ∧
      (d = 2 →
        ∃ (ε : ℕ → ℝ) (v : ℕ → Euc d → ℝ),
          (∀ n : ℕ, 0 < ε n) ∧
          Tendsto ε atTop (𝓝 0) ∧
          (∀ n : ℕ, ContDiffOn ℝ ∞ (v n) (Metric.closedBall (0 : Euc d) 1)) ∧
          (∀ n : ℕ, IsClassicalEllipticSol (fun x => A ((ε n)⁻¹ • x))
            (Metric.ball (0 : Euc d) 1) (v n)) ∧
          (∀ n : ℕ, ∀ x ∈ Metric.sphere (0 : Euc d) 1,
            v n x = x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) ∧
          (∀ n : ℕ, ∀ x ∈ Metric.ball (0 : Euc d) 1, |v n x| ≤ 1) ∧
          (∀ n : ℕ, ballL2GradNorm 1 (v n) ≤ 2 * Real.sqrt Real.pi) ∧
          (∀ n : ℕ, BddAbove (Set.range fun x : Metric.ball (0 : Euc d) (1 / 2) =>
            ‖gradVec (v n) x.1‖)) ∧
          Tendsto (fun n => ballLinfGrad (1 / 2) (v n)) atTop atTop) :=
  theorem_1_2_proof hPDE hd hδ0 hδ1

/-- **Corollary 1.3 (Continuous Liouville quasiperiodic counterexample).**
For every dimension `d ≥ 2` and ellipticity contrast `δ ∈ (0, 1/4)`, given
`hPDE : ClassicalEllipticPDE`, there exist an irrational Liouville number `α ∈ (0, 1)` and
a continuous bi-`Λ_hex`-periodic symmetric matrix field `A_tilde : ℝ² × ℝ² → Sym(2)` with
`(1 - δ) I ≤ A_tilde ≤ (1 + δ) I` such that the quasiperiodic field
`A(y'', y') := A_tilde(y'', α y'') ⊕ I_{d-2}` is `C^∞` on physical space `ℝ^d` and satisfies:
1. Both the large-scale `L²` gradient blow-up (1.5) and the interior Lipschitz blow-up (1.6)
   in `ℝ^d` (for smooth, hence also weak `H¹`, solutions `u_n`);
2. When `d = 2`, fixed linear Dirichlet datum blow-up (1.7)–(1.8) on the unit disk with
   `v_n|_{\partial B_1} = x₁`, `|v_n| ≤ 1` on `B_1(0)`, `‖∇v_n‖_{L²(B_1)} ≤ 2√π`, and
   `‖∇v_n‖_{L^∞(B_{1/2})} → +∞`. -/
theorem corollary_1_3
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
          Tendsto (fun n => ballLinfGrad (1 / 2) (v n)) atTop atTop) :=
  corollary_1_3_proof hPDE hd hδ0 hδ1

end AlmostPeriodicLipschitzFailure
