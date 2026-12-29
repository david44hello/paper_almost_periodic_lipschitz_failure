module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic

@[expose] public section

open scoped ContDiff RealInnerProductSpace Topology
open Filter MeasureTheory Set

namespace AlmostPeriodicLipschitzFailure

/-!
# Core Definitions and Classical Elliptic PDE Interface

All mathematical definitions appearing in the statements of Theorem 1.1, Theorem 1.2,
and Corollary 1.3 live in this single trust-surface module. Every object is defined
directly on Mathlib's concrete Euclidean spaces, matrices, Bochner integrals, and
smooth differentiability predicates (`ContDiff ℝ ∞`).
-/

/-- Concrete `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Real `d × d` matrices. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- Quadratic form `ξ · M ξ` on `ℝ^d`. -/
def quadForm {d : ℕ} (M : Mat d) (ξ : Euc d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, M i j * ξ i * ξ j

/-- Uniformly elliptic symmetric matrix field: `M(y)ᵀ = M(y)` and `lam |ξ|² ≤ ξ · M(y) ξ ≤ Lam |ξ|²`. -/
def IsSymmElliptic {d : ℕ} (A : Euc d → Mat d) (lam Lam : ℝ) : Prop :=
  (∀ y : Euc d, (A y).IsSymm) ∧
  (∀ y ξ : Euc d, lam * ‖ξ‖ ^ 2 ≤ quadForm (A y) ξ ∧ quadForm (A y) ξ ≤ Lam * ‖ξ‖ ^ 2)

/-- Euclidean operator norm of a real `d × d` matrix. -/
noncomputable def matOpNorm {d : ℕ} (M : Mat d) : ℝ :=
  ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖

/-- Supremum operator norm `‖F‖_{L^∞(ℝ^d)} := sup_y ‖F(y)‖_{op}`. -/
noncomputable def matLinfNorm {d : ℕ} (F : Euc d → Mat d) : ℝ :=
  sSup (Set.range fun y : Euc d => matOpNorm (F y))

/-- Periodicity with respect to a full-rank lattice spanned by a basis `B : Fin d → Euc d`. -/
def IsLatticePeriodic {d : ℕ} (B : Fin d → Euc d) (f : Euc d → Mat d) : Prop :=
  LinearIndependent ℝ B ∧
  ∀ (y : Euc d) (k : Fin d → ℤ), f (y + ∑ i : Fin d, (k i : ℝ) • B i) = f y

/-- Entrywise `C^∞` smoothness of a matrix field `A : ℝ^d → Mat(d)`. -/
def IsSmoothMat {d : ℕ} (A : Euc d → Mat d) : Prop :=
  ∀ i j : Fin d, ContDiff ℝ ∞ (fun y : Euc d => A y i j)

/-- Entrywise `C^∞` smoothness of a matrix field `A : ℝ^m → Mat(d)`. -/
def IsSmoothParamMat {m d : ℕ} (N : Euc m → Mat d) : Prop :=
  ∀ i j : Fin d, ContDiff ℝ ∞ (fun p : Euc m => N p i j)

/-- `C^∞` limit-periodicity: `A ∈ C^∞(ℝ^d; Sym(d))` is approximated in every `C^m(ℝ^d)` norm
by a sequence of lattice-periodic smooth symmetric matrix fields `A_J`. -/
def IsCmLimitPeriodic {d : ℕ} (A : Euc d → Mat d) : Prop :=
  IsSmoothMat A ∧
  ∃ (A_J : ℕ → Euc d → Mat d) (B_J : ℕ → Fin d → Euc d),
    (∀ J : ℕ, IsSmoothMat (A_J J) ∧ (∀ y : Euc d, (A_J J y).IsSymm) ∧
      IsLatticePeriodic (B_J J) (A_J J)) ∧
    (∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ (y : Euc d) (i j : Fin d),
      ‖iteratedFDeriv ℝ m (fun z : Euc d => A z i j - A_J J z i j) y‖ ≤ ε)

/-- Bohr almost-periodicity modulus
`ρ_A(R) := sup_{y ∈ ℝ^d} inf_{|z| ≤ R} ‖A(· + y) - A(· + z)‖_{L^∞(ℝ^d)}`. -/
noncomputable def bohrModulus {d : ℕ} (A : Euc d → Mat d) (R : ℝ) : ℝ :=
  sSup (Set.range fun y : Euc d =>
    sInf {t : ℝ | ∃ z : Euc d, ‖z‖ ≤ R ∧ t = matLinfNorm (fun x : Euc d => A (x + y) - A (x + z))})

/-! ### Hexagonal lattice, `D_6` symmetry, and direct-sum extension -/

/-- First hexagonal lattice basis vector `v₁ = (1, 0)`. -/
noncomputable def vHex1 : Euc 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]

/-- Second hexagonal lattice basis vector `v₂ = (1/2, √3/2)`. -/
noncomputable def vHex2 : Euc 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, Real.sqrt 3 / 2]

/-- Vector `n₁ v₁ + n₂ v₂` in the hexagonal lattice `Λ_hex`. -/
noncomputable def hexLatticeVec (n₁ n₂ : ℤ) : Euc 2 :=
  (n₁ : ℝ) • vHex1 + (n₂ : ℝ) • vHex2

/-- Periodicity with respect to the scaled hexagonal lattice `L Λ_hex`. -/
def IsHexPeriodic {α : Type*} (L : ℝ) (f : Euc 2 → α) : Prop :=
  ∀ (y : Euc 2) (n₁ n₂ : ℤ), f (y + L • hexLatticeVec n₁ n₂) = f y

/-- Fundamental parallelogram `Y_L = {s₁ L v₁ + s₂ L v₂ : s₁, s₂ ∈ [0, 1)}`. -/
def hexCell (L : ℝ) : Set (Euc 2) :=
  {y : Euc 2 | ∃ s₁ ∈ Set.Ico (0 : ℝ) 1, ∃ s₂ ∈ Set.Ico (0 : ℝ) 1,
    y = (L * s₁) • vHex1 + (L * s₂) • vHex2}

/-- Bi-`Λ_hex`-periodicity on `ℝ² × ℝ²`, identifying functions on `𝕋²_hex × 𝕋²_hex`. -/
def IsBiHexPeriodic {α : Type*} (F : Euc 2 × Euc 2 → α) : Prop :=
  ∀ (z₁ z₂ : Euc 2) (n₁ n₂ m₁ m₂ : ℤ),
    F (z₁ + hexLatticeVec n₁ n₂, z₂ + hexLatticeVec m₁ m₂) = F (z₁, z₂)

/-- Rotation by `π/3` in `ℝ²`. -/
noncomputable def rotPi3 : Mat 2 :=
  !![1 / 2, -(Real.sqrt 3 / 2); Real.sqrt 3 / 2, 1 / 2]

/-- Reflection `S = diag(1, -1)` across the `x₁`-axis in `ℝ²`. -/
def reflS : Mat 2 :=
  !![1, 0; 0, -1]

/-- The 12-element dihedral group `D_6 ⊂ O(2)` generated by `rotPi3` and `reflS`. -/
def IsD6Matrix (Q : Mat 2) : Prop :=
  ∃ (k : Fin 6) (r : Bool), Q = (rotPi3 ^ k.val) * (if r then reflS else 1)

/-- `D_6`-invariance of a 2D matrix field: `Q A(Qᵀ y) Qᵀ = A(y)` for all `Q ∈ D_6`. -/
def IsD6Invariant (A : Euc 2 → Mat 2) : Prop :=
  ∀ (Q : Mat 2), IsD6Matrix Q → ∀ y : Euc 2,
    Q * A ((Matrix.toEuclideanLin Q.transpose) y) * Q.transpose = A y

/-- Radial-tangential traceless symmetric matrix
`M(θ) = [[cos 2θ, sin 2θ], [sin 2θ, -cos 2θ]]`. -/
noncomputable def radialMat (θ : ℝ) : Mat 2 :=
  !![Real.cos (2 * θ), Real.sin (2 * θ); Real.sin (2 * θ), -Real.cos (2 * θ)]

/-- Projection from `ℝ^d` (`d ≥ 2`) to the first two coordinates `ℝ²`. -/
noncomputable def projTwo {d : ℕ} (hd : 2 ≤ d) (y : Euc d) : Euc 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![y ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩,
    y ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩]

/-- Direct-sum extension `A(y'', y') = A₂(y'') ⊕ I_{d-2}` for `d ≥ 2`. -/
noncomputable def directSumId {d : ℕ} (hd : 2 ≤ d) (A₂ : Euc 2 → Mat 2) (y : Euc d) : Mat d :=
  Matrix.of fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then A₂ (projTwo hd y) ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if i = j then 1 else 0

/-! ### Differential operators, annuli, and `L²`/`L^∞` norms -/

/-- Gradient vector `∇u(y) ∈ ℝ^d` computed from the Fréchet derivative `fderiv ℝ u y`. -/
noncomputable def gradVec {d : ℕ} (u : Euc d → ℝ) (y : Euc d) : Euc d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i : Fin d =>
    fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ))

/-- Skew-gradient `∇^⊥ ψ = (-∂₂ ψ, ∂₁ ψ)` in `ℝ²`. -/
noncomputable def perpGrad (ψ : Euc 2 → ℝ) (y : Euc 2) : Euc 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![-(fderiv ℝ ψ y (EuclideanSpace.single 1 (1 : ℝ))),
      fderiv ℝ ψ y (EuclideanSpace.single 0 (1 : ℝ))]

/-- Divergence `div F(y) = ∑_i ∂_i F_i(y)`. -/
noncomputable def divVec {d : ℕ} (F : Euc d → Euc d) (y : Euc d) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun z : Euc d => F z i) y (EuclideanSpace.single i (1 : ℝ))

/-- Flux vector field `A(y) ∇u(y)`. -/
noncomputable def fluxVec {d : ℕ} (A : Euc d → Mat d) (u : Euc d → ℝ) (y : Euc d) : Euc d :=
  (Matrix.toEuclideanLin (A y)) (gradVec u y)

/-- Classical smooth solution of `-div(A ∇u) = 0` on an open set `U ⊆ ℝ^d`. -/
def IsClassicalEllipticSol {d : ℕ} (A : Euc d → Mat d) (U : Set (Euc d)) (u : Euc d → ℝ) : Prop :=
  ContDiffOn ℝ ∞ u U ∧ ∀ y ∈ U, divVec (fluxVec A u) y = 0

/-- Weak solution of `-div(A ∇u) = 0` on `U ⊆ ℝ^d` against all `C^∞_c(U)` test functions. -/
def IsWeakEllipticSol {d : ℕ} (A : Euc d → Mat d) (U : Set (Euc d)) (u : Euc d → ℝ) : Prop :=
  IntegrableOn (fun y : Euc d => (u y) ^ 2 + ‖gradVec u y‖ ^ 2) U volume ∧
  ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ y in U, inner ℝ (fluxVec A u y) (gradVec φ y)) = 0

/-- Open annulus `{y ∈ ℝ² : r₁ < ‖y‖ < r₂}`. -/
def openAnnulus (r₁ r₂ : ℝ) : Set (Euc 2) :=
  {y : Euc 2 | r₁ < ‖y‖ ∧ ‖y‖ < r₂}

/-- Closed annulus `{y ∈ ℝ² : r₁ ≤ ‖y‖ ≤ r₂}`. -/
def closedAnnulus (r₁ r₂ : ℝ) : Set (Euc 2) :=
  {y : Euc 2 | r₁ ≤ ‖y‖ ∧ ‖y‖ ≤ r₂}

/-- `L²` ball average `(⨍_{B_R(0)} |∇u|² dy)^{1/2}`. -/
noncomputable def ballL2GradAvg {d : ℕ} (R : ℝ) (u : Euc d → ℝ) : ℝ :=
  Real.sqrt ((volume (Metric.ball (0 : Euc d) R)).toReal⁻¹ *
    (∫ y in Metric.ball (0 : Euc d) R, ‖gradVec u y‖ ^ 2))

/-- Unnormalized `L²` norm `(∫_{B_R(0)} |u|² dy)^{1/2}`. -/
noncomputable def ballL2Norm {d : ℕ} (R : ℝ) (u : Euc d → ℝ) : ℝ :=
  Real.sqrt (∫ y in Metric.ball (0 : Euc d) R, (u y) ^ 2)

/-- Unnormalized `L²` gradient norm `(∫_{B_R(0)} |∇u|² dy)^{1/2}`. -/
noncomputable def ballL2GradNorm {d : ℕ} (R : ℝ) (u : Euc d → ℝ) : ℝ :=
  Real.sqrt (∫ y in Metric.ball (0 : Euc d) R, ‖gradVec u y‖ ^ 2)

/-- Supremum gradient norm `sup_{x ∈ B_R(0)} |∇u(x)|`. -/
noncomputable def ballLinfGrad {d : ℕ} (R : ℝ) (u : Euc d → ℝ) : ℝ :=
  sSup (Set.range fun x : Metric.ball (0 : Euc d) R => ‖gradVec u x.1‖)

/-- Mean-subtracted rescaled function `v(x) = R⁻¹ (u(R x) - ⨍_{B_R(0)} u)`. -/
noncomputable def meanSubtractedRescaled {d : ℕ} (R : ℝ) (u : Euc d → ℝ) (x : Euc d) : ℝ :=
  R⁻¹ * (u (R • x) - (volume (Metric.ball (0 : Euc d) R)).toReal⁻¹ *
    (∫ y in Metric.ball (0 : Euc d) R, u y))

/-- Weak `H¹₀(B_R)` gradient predicate: `G ∈ L²(B_R; ℝ²)` (measurable and square-integrable)
is the `L²(B_R)` limit of gradients of smooth compactly supported functions `v_k ∈ C^∞_c(B_R)`. -/
def IsH10Grad (R : ℝ) (G : Euc 2 → Euc 2) : Prop :=
  AEStronglyMeasurable G (volume.restrict (Metric.ball (0 : Euc 2) R)) ∧
  IntegrableOn (fun y : Euc 2 => ‖G y‖ ^ 2) (Metric.ball (0 : Euc 2) R) volume ∧
  ∃ v : ℕ → Euc 2 → ℝ,
    (∀ k : ℕ, ContDiff ℝ ∞ (v k) ∧ HasCompactSupport (v k) ∧
      tsupport (v k) ⊆ Metric.ball (0 : Euc 2) R) ∧
    Tendsto (fun k : ℕ => ∫ y in Metric.ball (0 : Euc 2) R, ‖gradVec (v k) y - G y‖ ^ 2)
      atTop (𝓝 0)

/-! ### Classical Textbook Elliptic PDE Inputs

The structure `ClassicalEllipticPDE` collects strictly standard textbook elliptic PDE
existence and regularity theorems (Evans, *Partial Differential Equations*, Ch. 6;
Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, Ch. 6 & 8;
Jikov–Kozlov–Oleinik, *Homogenization of Differential Operators*, §1.1).
None of these fields contains any argument introduced in this paper; in particular,
all paper-specific steps (Lemmas 2.1–4.3, Proposition 6.1, Theorems 1.1–1.2, Corollary 1.3),
the elliptic maximum principle, integration by parts, and Poincaré inequalities are proved
directly from Lean's standard axioms.
-/

structure ClassicalEllipticPDE : Prop where
  /-- **Periodic cell problem existence** (Evans §6.2–6.3; Jikov–Kozlov–Oleinik §1.1):
  for any smooth `L Λ_hex`-periodic symmetric matrix field `B` with `(1/2) I ≤ B ≤ 2 I`
  and any direction `ξ ∈ ℝ²`, there exists a smooth `L Λ_hex`-periodic zero-mean corrector
  `φ` solving `-div(B (ξ + ∇φ)) = 0` on `ℝ²`. -/
  periodic_cell_exists :
    ∀ (L : ℝ), 0 < L →
    ∀ (B : Euc 2 → Mat 2), IsSmoothMat B → IsHexPeriodic L B → IsSymmElliptic B (1 / 2) 2 →
    ∀ (ξ : Euc 2),
      ∃ φ : Euc 2 → ℝ,
        ContDiff ℝ ∞ φ ∧ IsHexPeriodic L φ ∧ (∫ z in hexCell L, φ z) = 0 ∧
        ∀ z : Euc 2, divVec (fun w => (Matrix.toEuclideanLin (B w)) (ξ + gradVec φ w)) z = 0

  /-- **Smooth parameter dependence of periodic cell correctors** (Gilbarg–Trudinger Ch. 6):
  for a smooth `L Λ_hex`-periodic base `A₀` with `‖A₀ - I‖_∞ ≤ 1/8` and a smooth symmetric
  perturbation `N : ℝ^m → Sym(2)` with `‖N(p)‖_op ≤ 1`, the unique zero-mean cell corrector
  `φ(s, p, z)` for `A₀(z) + s N(p)` depends `C^∞`-smoothly on `(s, p, z) ∈ (-1/4, 1/4) × ℝ^m × ℝ²`. -/
  periodic_cell_param_smooth :
    ∀ (L : ℝ), 0 < L →
    ∀ (A₀ : Euc 2 → Mat 2), IsSmoothMat A₀ → IsHexPeriodic L A₀ →
      (∀ z, (A₀ z).IsSymm) → (∀ z, matOpNorm (A₀ z - 1) ≤ 1 / 8) →
    ∀ (m : ℕ) (N : Euc m → Mat 2), IsSmoothParamMat N →
      (∀ p, (N p).IsSymm) → (∀ p, matOpNorm (N p) ≤ 1) →
    ∀ (ξ : Euc 2),
      ∃ φ : (ℝ × Euc m × Euc 2) → ℝ,
        ContDiffOn ℝ ∞ φ (Set.Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ Set.univ ×ˢ Set.univ) ∧
        (∀ s ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4), ∀ p : Euc m,
          IsHexPeriodic L (fun z => φ (s, p, z)) ∧
          (∫ z in hexCell L, φ (s, p, z)) = 0 ∧
          ∀ z : Euc 2,
            divVec (fun w => (Matrix.toEuclideanLin (A₀ w + s • N p))
              (ξ + gradVec (fun u => φ (s, p, u)) w)) z = 0)

  /-- **2D flat-torus stream function with smooth parameter dependence**
  (Jikov–Kozlov–Oleinik §1.1): every smooth parameter-dependent `L Λ_hex`-periodic
  divergence-free zero-mean vector field `q(p, z)` on `ℝ²` admits a jointly smooth
  `L Λ_hex`-periodic zero-mean scalar stream function `ψ(p, z)` with `∇^⊥_z ψ = q`. -/
  torus_stream_exists :
    ∀ (L : ℝ), 0 < L →
    ∀ (m : ℕ) (q : Euc m × Euc 2 → Euc 2), ContDiff ℝ ∞ q →
      (∀ p : Euc m, IsHexPeriodic L (fun z => q (p, z))) →
      (∀ p : Euc m, ∀ z : Euc 2, divVec (fun w => q (p, w)) z = 0) →
      (∀ p : Euc m, (∫ z in hexCell L, q (p, z)) = 0) →
      ∃ ψ : Euc m × Euc 2 → ℝ,
        ContDiff ℝ ∞ ψ ∧
        (∀ p : Euc m, IsHexPeriodic L (fun z => ψ (p, z))) ∧
        (∀ p : Euc m, (∫ z in hexCell L, ψ (p, z)) = 0) ∧
        (∀ p : Euc m, ∀ z : Euc 2, perpGrad (fun w => ψ (p, w)) z = q (p, z))

  /-- **Smooth Dirichlet problem on a 2D disk** (Evans §6.2–6.3; Gilbarg–Trudinger Ch. 6):
  for any `R > 0`, smooth symmetric `A` with `(1/2) I ≤ A ≤ 2 I`, and linear boundary
  slope `c ∈ ℝ`, there exists `u ∈ C^∞(closedBall 0 R)` solving `-div(A ∇u) = 0` on
  `ball 0 R` with `u(y) = c y₁` on `sphere 0 R`. -/
  dirichlet_ball_exists :
    ∀ (R : ℝ), 0 < R →
    ∀ (A : Euc 2 → Mat 2), IsSmoothMat A → IsSymmElliptic A (1 / 2) 2 →
    ∀ (c : ℝ),
      ∃ u : Euc 2 → ℝ,
        ContDiffOn ℝ ∞ u (Metric.closedBall (0 : Euc 2) R) ∧
        IsClassicalEllipticSol A (Metric.ball (0 : Euc 2) R) u ∧
        ∀ y ∈ Metric.sphere (0 : Euc 2) R, u y = c * y 0

  /-- **Lax–Milgram weak `H¹₀(B_R)` existence for divergence-form forcing** (Evans §6.2):
  for any `R > 0`, smooth symmetric matrix field `A` with `0 < lam ≤ Lam` and
  `IsSymmElliptic A lam Lam`, and any `F ∈ L²(B_R; ℝ²)`, there exists a weak `H¹₀(B_R)`
  gradient `G` (`IsH10Grad R G`) solving `∫_{B_R} ⟨A G, ∇φ⟩ = -∫_{B_R} ⟨F, ∇φ⟩` for all
  `φ ∈ C^∞_c(B_R)`. -/
  dirichlet_weak_div_forcing :
    ∀ (R : ℝ), 0 < R →
    ∀ (A : Euc 2 → Mat 2) (lam Lam : ℝ), 0 < lam → lam ≤ Lam →
      IsSmoothMat A → IsSymmElliptic A lam Lam →
    ∀ (F : Euc 2 → Euc 2),
      AEStronglyMeasurable F (volume.restrict (Metric.ball (0 : Euc 2) R)) →
      IntegrableOn (fun y => ‖F y‖ ^ 2) (Metric.ball (0 : Euc 2) R) volume →
      ∃ G : Euc 2 → Euc 2,
        IsH10Grad R G ∧
        ∀ φ : Euc 2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Metric.ball (0 : Euc 2) R →
          (∫ y in Metric.ball (0 : Euc 2) R,
            inner ℝ ((Matrix.toEuclideanLin (A y)) (G y)) (gradVec φ y)) =
            -(∫ y in Metric.ball (0 : Euc 2) R, inner ℝ (F y) (gradVec φ y))

  /-- **Interior elliptic regularity (Weyl's lemma)** (Evans §6.3 Theorem 1; Gilbarg–Trudinger Ch. 8):
  if `G` is a weak `H¹₀(B_R)` gradient solving `∫_{B_ρ} ⟨A G, ∇φ⟩ = 0` for all `φ ∈ C^∞_c(B_ρ)`
  on a concentric ball `B_ρ(0) ⊆ B_R(0)` (`0 < ρ ≤ R`), where `A` is smooth symmetric uniformly
  elliptic, then `G` agrees a.e. on `B_ρ(0)` with `gradVec u` for a smooth classical
  `A`-harmonic solution `u` on `B_ρ(0)`. -/
  elliptic_interior_reg :
    ∀ (R ρ : ℝ), 0 < ρ → ρ ≤ R →
    ∀ (A : Euc 2 → Mat 2) (lam Lam : ℝ), 0 < lam → lam ≤ Lam →
      IsSmoothMat A → IsSymmElliptic A lam Lam →
    ∀ (G : Euc 2 → Euc 2), IsH10Grad R G →
      (∀ φ : Euc 2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball (0 : Euc 2) ρ →
        (∫ y in Metric.ball (0 : Euc 2) ρ,
          inner ℝ ((Matrix.toEuclideanLin (A y)) (G y)) (gradVec φ y)) = 0) →
      ∃ u : Euc 2 → ℝ, IsClassicalEllipticSol A (Metric.ball (0 : Euc 2) ρ) u ∧
        ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : Euc 2) ρ)), gradVec u y = G y

  /-- **Smooth Neumann problem for the Laplacian on the fixed unit annulus `{1 ≤ |z| ≤ 2}`**
  (Evans §6.2–6.3): for every smooth zero-mean function `h` on `closedAnnulus 1 2`, there
  exists a smooth zero-mean weak Neumann solution `Φ ∈ C^∞(closedAnnulus 1 2)` satisfying
  `∫_{A_{1,2}} ⟨∇Φ, ∇φ⟩ = ∫_{A_{1,2}} h φ` for every globally smooth test function `φ`. -/
  neumann_unit_annulus_exists :
    ∀ (h : Euc 2 → ℝ), ContDiffOn ℝ ∞ h (closedAnnulus 1 2) →
      (∫ z in closedAnnulus 1 2, h z) = 0 →
      ∃ Φ : Euc 2 → ℝ,
        ContDiffOn ℝ ∞ Φ (closedAnnulus 1 2) ∧
        (∫ z in closedAnnulus 1 2, Φ z) = 0 ∧
        ∀ φ : Euc 2 → ℝ, ContDiff ℝ ∞ φ →
          (∫ z in closedAnnulus 1 2, inner ℝ (gradVec Φ z) (gradVec φ z)) =
            ∫ z in closedAnnulus 1 2, h z * φ z

-- Challenge statements (kept identical in type to Paper/Statements.lean)

/-- **Theorem 1.1** (conditional on `hPDE : ClassicalEllipticPDE`, `hd : 2 ≤ d`,
`hδ0 : 0 < δ`, `hδ1 : δ < 1 / 4`, and positive antitone non-Dini `w` tending to `0`). -/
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
          ballLinfGrad (1 / 2) v / ballL2Norm 1 v) atTop atTop := by
  sorry

/-- **Theorem 1.2** (conditional on `hPDE : ClassicalEllipticPDE`, `hd : 2 ≤ d`,
`hδ0 : 0 < δ`, `hδ1 : δ < 1 / 4`). -/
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
          Tendsto (fun n => ballLinfGrad (1 / 2) (v n)) atTop atTop) := by
  sorry

/-- **Corollary 1.3** (conditional on `hPDE : ClassicalEllipticPDE`, `hd : 2 ≤ d`,
`hδ0 : 0 < δ`, `hδ1 : δ < 1 / 4`). -/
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
          Tendsto (fun n => ballLinfGrad (1 / 2) (v n)) atTop atTop) := by
  sorry

end AlmostPeriodicLipschitzFailure
