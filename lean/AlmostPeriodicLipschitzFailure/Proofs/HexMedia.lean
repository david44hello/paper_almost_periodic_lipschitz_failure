module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import AlmostPeriodicLipschitzFailure.Defs.Basic
public import AlmostPeriodicLipschitzFailure.Proofs.Dyadic
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib

@[expose] public section

open scoped ContDiff RealInnerProductSpace
open Filter MeasureTheory Set Topology

namespace AlmostPeriodicLipschitzFailure

set_option maxHeartbeats 1200000

/-! ### Hexagonal lattice and `D_6` geometry -/

private lemma sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt_three_pos : 0 < Real.sqrt 3 := by
  positivity

private lemma euc_two_sq (x : Euc 2) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma hex_coord_zero (a b : ℤ) :
    hexLatticeVec a b 0 = (a : ℝ) + (b : ℝ) / 2 := by
  change (a : ℝ) * 1 + (b : ℝ) * (1 / 2) = _
  ring

private lemma hex_coord_one (a b : ℤ) :
    hexLatticeVec a b 1 = (b : ℝ) * (Real.sqrt 3 / 2) := by
  change (a : ℝ) * 0 + (b : ℝ) * (Real.sqrt 3 / 2) = _
  ring

private lemma hex_zero : hexLatticeVec 0 0 = 0 := by
  simp [hexLatticeVec]

private lemma hex_add (a b c d : ℤ) :
    hexLatticeVec (a + c) (b + d) =
      hexLatticeVec a b + hexLatticeVec c d := by
  simp only [hexLatticeVec, Int.cast_add, add_smul]
  abel

private lemma hex_sub (a b c d : ℤ) :
    hexLatticeVec (a - c) (b - d) =
      hexLatticeVec a b - hexLatticeVec c d := by
  simp only [hexLatticeVec, Int.cast_sub, sub_smul]
  abel

private lemma hex_sq (a b : ℤ) :
    ‖hexLatticeVec a b‖ ^ 2 =
      (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
  rw [euc_two_sq, hex_coord_zero, hex_coord_one, mul_pow, div_pow,
    sqrt_three_sq]
  ring

/-- Every nonzero vector in `Λ_hex` has Euclidean norm at least `1`. -/
theorem hexLattice_min_norm (n₁ n₂ : ℤ) (hne : n₁ ≠ 0 ∨ n₂ ≠ 0) :
    1 ≤ ‖hexLatticeVec n₁ n₂‖ := by
  have hpos : 0 < n₁ ^ 2 + n₁ * n₂ + n₂ ^ 2 := by
    rcases hne with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (n₁ + 2 * n₂)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (2 * n₁ + n₂)]
  have hi : 1 ≤ n₁ ^ 2 + n₁ * n₂ + n₂ ^ 2 := by omega
  have hr : (1 : ℝ) ≤ (n₁ : ℝ) ^ 2 + (n₁ : ℝ) * (n₂ : ℝ) +
      (n₂ : ℝ) ^ 2 := by
    exact_mod_cast hi
  rw [← hex_sq] at hr
  nlinarith [norm_nonneg (hexLatticeVec n₁ n₂)]

private def hexQuad (x y : ℝ) : ℝ := x ^ 2 + x * y + y ^ 2

private lemma hex_triangle (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : x + y ≤ 1) :
    hexQuad x y ≤ 1 / 3 ∨
    hexQuad (x - 1) y ≤ 1 / 3 ∨
    hexQuad x (y - 1) ≤ 1 / 3 := by
  by_contra! h
  obtain ⟨h₀, h₁, h₂⟩ := h
  have h₃ : 0 ≤ 1 - x - y := by linarith
  have havg :
      1 / 3 <
        (1 - x - y) * hexQuad x y +
          x * hexQuad (x - 1) y + y * hexQuad x (y - 1) := by
    by_cases hx' : 0 < x
    · nlinarith only [mul_le_mul_of_nonneg_left h₀.le h₃,
        mul_lt_mul_of_pos_left h₁ hx',
        mul_le_mul_of_nonneg_left h₂.le hy]
    by_cases hy' : 0 < y
    · nlinarith only [mul_le_mul_of_nonneg_left h₀.le h₃,
        mul_le_mul_of_nonneg_left h₁.le hx,
        mul_lt_mul_of_pos_left h₂ hy']
    have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst x
    subst y
    simpa using h₀
  unfold hexQuad at havg
  nlinarith only [havg, sq_nonneg (x - 1 / 3),
    sq_nonneg (y - 1 / 3), sq_nonneg (x + y - 2 / 3)]

private lemma hex_square (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 1) (hy' : y ≤ 1) :
    ∃ a b : ℤ, hexQuad (x - a) (y - b) ≤ 1 / 3 := by
  by_cases hs : x + y ≤ 1
  · rcases hex_triangle x y hx hy hs with h | h | h
    · exact ⟨0, 0, by simpa using h⟩
    · exact ⟨1, 0, by simpa using h⟩
    · exact ⟨0, 1, by simpa using h⟩
  · rcases hex_triangle (1 - x) (1 - y) (by linarith) (by linarith)
        (by linarith) with h | h | h
    · refine ⟨1, 1, ?_⟩
      norm_num
      unfold hexQuad at *
      nlinarith
    · refine ⟨0, 1, ?_⟩
      norm_num
      unfold hexQuad at *
      nlinarith
    · refine ⟨1, 0, ?_⟩
      norm_num
      unfold hexQuad at *
      nlinarith

private lemma hex_distance_sq (y : Euc 2) (s t : ℝ)
    (hs : y 0 = s + t / 2) (ht : y 1 = t * (Real.sqrt 3 / 2))
    (a b : ℤ) :
    ‖y - hexLatticeVec a b‖ ^ 2 = hexQuad (s - a) (t - b) := by
  rw [euc_two_sq]
  simp only [PiLp.sub_apply, hex_coord_zero, hex_coord_one, hs, ht]
  rw [← sub_mul, mul_pow, div_pow, sqrt_three_sq]
  unfold hexQuad
  ring

/-- Every point in `ℝ²` lies within distance `1/√3` of `Λ_hex`. -/
theorem hexLattice_covering (y : Euc 2) :
    ∃ n₁ n₂ : ℤ, ‖y - hexLatticeVec n₁ n₂‖ ≤ 1 / Real.sqrt 3 := by
  let t : ℝ := 2 * y 1 / Real.sqrt 3
  let s : ℝ := y 0 - t / 2
  have hs : y 0 = s + t / 2 := by unfold s; ring
  have ht : y 1 = t * (Real.sqrt 3 / 2) := by
    unfold t
    field_simp [sqrt_three_pos.ne']
  have hs₀ : 0 ≤ s - ⌊s⌋ := sub_nonneg.mpr (Int.floor_le s)
  have ht₀ : 0 ≤ t - ⌊t⌋ := sub_nonneg.mpr (Int.floor_le t)
  have hs₁ : s - ⌊s⌋ ≤ 1 := by linarith [Int.lt_floor_add_one s]
  have ht₁ : t - ⌊t⌋ ≤ 1 := by linarith [Int.lt_floor_add_one t]
  obtain ⟨a, b, hab⟩ := hex_square _ _ hs₀ ht₀ hs₁ ht₁
  refine ⟨⌊s⌋ + a, ⌊t⌋ + b, ?_⟩
  have hsq : ‖y - hexLatticeVec (⌊s⌋ + a) (⌊t⌋ + b)‖ ^ 2 ≤
      (1 / Real.sqrt 3) ^ 2 := by
    rw [hex_distance_sq y s t hs ht, div_pow, sqrt_three_sq]
    push_cast
    rw [← sub_sub, ← sub_sub]
    simpa using hab
  nlinarith [show 0 < 1 / Real.sqrt 3 by positivity]

private lemma mv_coord (M : Mat 2) (x : Euc 2) (i : Fin 2) :
    Matrix.toEuclideanLin M x i = M i 0 * x 0 + M i 1 * x 1 := by
  change (∑ j : Fin 2, M i j * x j) = _
  rw [Fin.sum_univ_two]

private lemma mv_mul (M N : Mat 2) (x : Euc 2) :
    Matrix.toEuclideanLin (M * N) x =
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin N x) := by
  ext i
  simp only [mv_coord, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma mv_one (x : Euc 2) :
    Matrix.toEuclideanLin (1 : Mat 2) x = x := by
  ext i
  fin_cases i <;> simp [mv_coord, Matrix.one_apply]

private lemma mv_norm_of_transpose_mul (M : Mat 2)
    (h : M.transpose * M = 1) (x : Euc 2) :
    ‖Matrix.toEuclideanLin M x‖ = ‖x‖ := by
  have he : Matrix.toEuclideanLin M.transpose (Matrix.toEuclideanLin M x) = x := by
    rw [← mv_mul, h, mv_one]
  have h₀ := congrArg (fun u : Euc 2 => u 0) he
  have h₁ := congrArg (fun u : Euc 2 => u 1) he
  simp only [mv_coord, Matrix.transpose_apply] at h₀ h₁
  have hsq : ‖Matrix.toEuclideanLin M x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [euc_two_sq, euc_two_sq]
    simp only [mv_coord]
    linear_combination x 0 * h₀ + x 1 * h₁
  nlinarith [norm_nonneg (Matrix.toEuclideanLin M x), norm_nonneg x]

private def PreservesHex (M : Mat 2) : Prop :=
  ∀ a b : ℤ, ∃ c d : ℤ,
    Matrix.toEuclideanLin M (hexLatticeVec a b) = hexLatticeVec c d

private def GoodHexMatrix (M : Mat 2) : Prop :=
  M.transpose * M = 1 ∧ M * M.transpose = 1 ∧
  PreservesHex M ∧ PreservesHex M.transpose

private lemma preservesHex_mul {M N : Mat 2}
    (hM : PreservesHex M) (hN : PreservesHex N) :
    PreservesHex (M * N) := by
  intro a b
  obtain ⟨c, d, hcd⟩ := hN a b
  obtain ⟨e, f, hef⟩ := hM c d
  exact ⟨e, f, by rw [mv_mul, hcd, hef]⟩

private lemma goodHex_mul {M N : Mat 2}
    (hM : GoodHexMatrix M) (hN : GoodHexMatrix N) :
    GoodHexMatrix (M * N) := by
  rcases hM with ⟨h₁, h₂, h₃, h₄⟩
  rcases hN with ⟨g₁, g₂, g₃, g₄⟩
  unfold GoodHexMatrix
  rw [Matrix.transpose_mul]
  refine ⟨?_, ?_, preservesHex_mul h₃ g₃, preservesHex_mul g₄ h₄⟩
  · rw [mul_assoc, ← mul_assoc M.transpose, h₁, one_mul, g₁]
  · rw [mul_assoc, ← mul_assoc N, g₂, one_mul, h₂]

private lemma goodHex_one : GoodHexMatrix 1 := by
  have h : PreservesHex 1 := fun a b => ⟨a, b, mv_one _⟩
  simp [GoodHexMatrix, h]

private lemma goodHex_rot : GoodHexMatrix rotPi3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rotPi3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      nlinarith [sqrt_three_sq]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rotPi3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      nlinarith [sqrt_three_sq]
  · intro a b
    refine ⟨-b, a + b, ?_⟩
    ext i
    fin_cases i <;>
      simp [mv_coord, rotPi3, hex_coord_zero, hex_coord_one]
    · linear_combination -(b : ℝ) / 4 * sqrt_three_sq
    · ring
  · intro a b
    refine ⟨a + b, -a, ?_⟩
    ext i
    fin_cases i <;>
      simp [mv_coord, rotPi3, hex_coord_zero, hex_coord_one]
    · linear_combination (b : ℝ) / 4 * sqrt_three_sq
    · ring

private lemma goodHex_refl : GoodHexMatrix reflS := by
  have ht : reflS.transpose = reflS := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reflS]
  have hm : reflS * reflS = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [reflS, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hp : PreservesHex reflS := by
    intro a b
    refine ⟨a + b, -b, ?_⟩
    ext i
    fin_cases i <;>
      simp [mv_coord, reflS, hex_coord_zero, hex_coord_one] <;> ring
  simp [GoodHexMatrix, ht, hm, hp]

private lemma goodHex_pow (k : ℕ) : GoodHexMatrix (rotPi3 ^ k) := by
  induction k with
  | zero => simpa using goodHex_one
  | succ k ih =>
    rw [pow_succ]
    exact goodHex_mul ih goodHex_rot

private lemma goodHex_of_D6 {Q : Mat 2} (hQ : IsD6Matrix Q) :
    GoodHexMatrix Q := by
  obtain ⟨k, r, rfl⟩ := hQ
  apply goodHex_mul (goodHex_pow k.val)
  cases r
  · exact goodHex_one
  · exact goodHex_refl

/-- Every `Q ∈ D_6` is orthogonal (`Qᵀ Q = 1` and `‖Qᵀ y‖ = ‖y‖`). -/
theorem isD6Matrix_orthogonal {Q : Mat 2} (hQ : IsD6Matrix Q) :
    Q.transpose * Q = 1 ∧ Q * Q.transpose = 1 ∧
    ∀ y : Euc 2, ‖(Matrix.toEuclideanLin Q.transpose) y‖ = ‖y‖ := by
  obtain ⟨h₁, h₂, _, _⟩ := goodHex_of_D6 hQ
  exact ⟨h₁, h₂, mv_norm_of_transpose_mul _ (by simpa using h₂)⟩

/-- `Λ_hex` is invariant under every `Qᵀ` for `Q ∈ D_6`. -/
theorem hexLattice_D6_invariant {Q : Mat 2} (hQ : IsD6Matrix Q) (n₁ n₂ : ℤ) :
    ∃ m₁ m₂ : ℤ, (Matrix.toEuclideanLin Q.transpose) (hexLatticeVec n₁ n₂) = hexLatticeVec m₁ m₂ := by
  exact (goodHex_of_D6 hQ).2.2.2 n₁ n₂

/-- Smooth Cartesian form of the radial-tangential tensor `M(z) = 2 (z/|z|)⊗(z/|z|) - I`
(defined to be `0` at `z = 0`). -/
noncomputable def radialMatVec (z : Euc 2) : Mat 2 :=
  if z = 0 then 0
  else
    let r2 : ℝ := ‖z‖ ^ 2
    !![(z 0 ^ 2 - z 1 ^ 2) / r2, (2 * z 0 * z 1) / r2;
       (2 * z 0 * z 1) / r2, (z 1 ^ 2 - z 0 ^ 2) / r2]

private lemma radial_zero : radialMatVec 0 = 0 := by
  simp [radialMatVec]

private lemma radial_entry {z : Euc 2} (hz : z ≠ 0) (i j : Fin 2) :
    radialMatVec z i j =
      2 * z i * z j / ‖z‖ ^ 2 - (1 : Mat 2) i j := by
  have hn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  fin_cases i <;> fin_cases j <;>
    simp [radialMatVec, hz, Matrix.one_apply] <;>
    field_simp <;> nlinarith [euc_two_sq z]

private lemma radial_scale (a : ℝ) (ha : a ≠ 0) (z : Euc 2) :
    radialMatVec (a • z) = radialMatVec z := by
  by_cases hz : z = 0
  · simp [hz]
  have haz : a • z ≠ 0 := smul_ne_zero ha hz
  ext i j
  rw [radial_entry haz, radial_entry hz, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  simp only [PiLp.smul_apply, smul_eq_mul]
  have hn := norm_ne_zero_iff.mpr hz
  field_simp
  <;> ring

/-- On `z = r (cos θ, sin θ)` with `r > 0`, `radialMatVec z = radialMat θ`. -/
theorem radialMatVec_polar (r θ : ℝ) (hr : 0 < r) :
    radialMatVec ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![r * Real.cos θ, r * Real.sin θ]) =
      radialMat θ := by
  let z : Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![r * Real.cos θ, r * Real.sin θ]
  have h₀ : z 0 = r * Real.cos θ := rfl
  have h₁ : z 1 = r * Real.sin θ := rfl
  have hn : ‖z‖ ^ 2 = r ^ 2 := by
    rw [euc_two_sq, h₀, h₁]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  have hz : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    nlinarith
  change radialMatVec z = radialMat θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [radialMatVec, hz, h₀, h₁, hn, radialMat,
      Real.cos_two_mul, Real.sin_two_mul] <;>
    field_simp <;> ring_nf <;>
    nlinarith only [Real.sin_sq_add_cos_sq θ]

private lemma radial_symm (z : Euc 2) : (radialMatVec z).IsSymm := by
  unfold Matrix.IsSymm
  by_cases hz : z = 0
  · simp [hz, radial_zero]
  ext i j
  rw [Matrix.transpose_apply, radial_entry hz, radial_entry hz]
  have h₁ : (1 : Mat 2) j i = (1 : Mat 2) i j := by
    simp [Matrix.one_apply, eq_comm]
  rw [h₁]
  ring

private lemma radial_trace (z : Euc 2) : Matrix.trace (radialMatVec z) = 0 := by
  by_cases hz : z = 0
  · simp [hz, radial_zero]
  simp [Matrix.trace, Fin.sum_univ_two, radialMatVec, hz]
  <;> ring

private lemma radial_mv_norm {z : Euc 2} (hz : z ≠ 0) (x : Euc 2) :
    ‖Matrix.toEuclideanLin (radialMatVec z) x‖ = ‖x‖ := by
  have hn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  have hs : ‖Matrix.toEuclideanLin (radialMatVec z) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [euc_two_sq, euc_two_sq]
    simp [mv_coord, radialMatVec, hz]
    field_simp
    rw [show ‖z‖ ^ 4 = (z 0 ^ 2 + z 1 ^ 2) ^ 2 by
      rw [← euc_two_sq]
      ring]
    <;> ring
  nlinarith [norm_nonneg x, norm_nonneg (Matrix.toEuclideanLin (radialMatVec z) x)]

private lemma radial_op (z : Euc 2) : matOpNorm (radialMatVec z) ≤ 1 := by
  unfold matOpNorm
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  change ‖Matrix.toEuclideanLin (radialMatVec z) x‖ ≤ 1 * ‖x‖
  by_cases hz : z = 0
  · simp [hz, radial_zero]
  · rw [radial_mv_norm hz, one_mul]

private lemma radial_conj_entry (Q : Mat 2) (z : Euc 2) (hz : z ≠ 0)
    (i j : Fin 2) :
    (Q * (radialMatVec z + 1) * Q.transpose) i j =
      2 * (Matrix.toEuclideanLin Q z) i * (Matrix.toEuclideanLin Q z) j / ‖z‖ ^ 2 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.add_apply, radial_entry hz, sub_add_cancel, mv_coord]
  ring

private lemma radial_covariant (z : Euc 2) (Q : Mat 2) (hQ : IsD6Matrix Q) :
    Q * radialMatVec (Matrix.toEuclideanLin Q.transpose z) * Q.transpose =
      radialMatVec z := by
  obtain ⟨_, hQQ, hn⟩ := isD6Matrix_orthogonal hQ
  by_cases hz : z = 0
  · simp [hz, radial_zero]
  let u := Matrix.toEuclideanLin Q.transpose z
  have hu : u ≠ 0 := by
    have h : ‖u‖ = ‖z‖ := hn z
    exact norm_ne_zero_iff.mp (h.symm ▸ norm_ne_zero_iff.mpr hz)
  have he : Matrix.toEuclideanLin Q u = z := by
    unfold u
    rw [← mv_mul, hQQ, mv_one]
  have h : Q * (radialMatVec u + 1) * Q.transpose = radialMatVec z + 1 := by
    ext i j
    rw [radial_conj_entry Q u hu, he, show ‖u‖ = ‖z‖ from hn z,
      Matrix.add_apply, radial_entry hz, sub_add_cancel]
  rw [mul_add, add_mul, mul_one, hQQ] at h
  exact add_right_cancel h

/-- `radialMatVec z` is symmetric, traceless, has operator norm `≤ 1`, and is `D_6`-covariant. -/
theorem radialMatVec_props (z : Euc 2) :
    (radialMatVec z).IsSymm ∧
    Matrix.trace (radialMatVec z) = 0 ∧
    matOpNorm (radialMatVec z) ≤ 1 ∧
    ∀ Q : Mat 2, IsD6Matrix Q →
      Q * radialMatVec ((Matrix.toEuclideanLin Q.transpose) z) * Q.transpose = radialMatVec z := by
  exact ⟨radial_symm z, radial_trace z, radial_op z, radial_covariant z⟩

/-! ### Smooth radial cutoff and hexagonal-periodic bumps -/

/-- Standard smooth ramp `ζ₀ ∈ C^∞(ℝ)` with `0 ≤ ζ₀ ≤ 1`, `ζ₀(t) = 0` for `t ≤ 1`,
and `ζ₀(t) = 1` for `t ≥ 2` (built from Mathlib's `ContDiffBump`). -/
noncomputable def zeta0 (t : ℝ) : ℝ :=
  if t ≤ 1 then 0
  else if 2 ≤ t then 1
  else
    let s := t - 1
    Real.exp (-1 / s) / (Real.exp (-1 / s) + Real.exp (-1 / (1 - s)))

private lemma zeta0_left (t : ℝ) (ht : t ≤ 1) : zeta0 t = 0 := by
  simp [zeta0, ht]

private lemma zeta0_right (t : ℝ) (ht : 2 ≤ t) : zeta0 t = 1 := by
  simp [zeta0, ht, show ¬t ≤ 1 by linarith]

private lemma zeta0_range (t : ℝ) : 0 ≤ zeta0 t ∧ zeta0 t ≤ 1 := by
  by_cases h₁ : t ≤ 1
  · simp [zeta0_left t h₁]
  by_cases h₂ : 2 ≤ t
  · simp [zeta0_right t h₂]
  simp only [zeta0, if_neg h₁, if_neg h₂]
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact le_add_of_nonneg_right (Real.exp_pos _).le

private lemma contDiff_zeta0 : ContDiff ℝ ∞ zeta0 := by
  have he : zeta0 = fun t : ℝ => Real.smoothTransition (t - 1) := by
    funext t
    by_cases h₁ : t ≤ 1
    · rw [zeta0_left t h₁]
      exact (Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0)).symm
    by_cases h₂ : 2 ≤ t
    · rw [zeta0_right t h₂]
      exact (Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - 1)).symm
    have h₃ : ¬t - 1 ≤ 0 := by linarith
    have h₄ : ¬1 - (t - 1) ≤ 0 := by linarith
    simp [zeta0, h₁, h₂, Real.smoothTransition, expNegInvGlue, h₃, h₄,
      div_eq_mul_inv]
  rw [he]
  exact Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem zeta0_props :
    ContDiff ℝ ∞ zeta0 ∧
    (∀ t : ℝ, 0 ≤ zeta0 t ∧ zeta0 t ≤ 1) ∧
    (∀ t : ℝ, t ≤ 1 → zeta0 t = 0) ∧
    (∀ t : ℝ, 2 ≤ t → zeta0 t = 1) := by
  exact ⟨contDiff_zeta0, zeta0_range, zeta0_left, zeta0_right⟩

/-- Annular cutoff `ζ_r(t) = ζ₀(t/r) * (1 - ζ₀(8 t))`. -/
noncomputable def zetaBump (r t : ℝ) : ℝ :=
  zeta0 (t / r) * (1 - zeta0 (8 * t))

theorem zetaBump_props {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 16) :
    ContDiff ℝ ∞ (zetaBump r) ∧
    (∀ t : ℝ, 0 ≤ zetaBump r t ∧ zetaBump r t ≤ 1) ∧
    (∀ t : ℝ, t ≤ r → zetaBump r t = 0) ∧
    (∀ t : ℝ, 1 / 4 ≤ t → zetaBump r t = 0) ∧
    (∀ t : ℝ, 2 * r ≤ t → t ≤ 1 / 8 → zetaBump r t = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold zetaBump
    exact (contDiff_zeta0.comp (contDiff_id.div_const r)).mul
      (contDiff_const.sub (contDiff_zeta0.comp (contDiff_const.mul contDiff_id)))
  · intro t
    obtain ⟨ha, hb⟩ := zeta0_range (t / r)
    obtain ⟨hc, hd⟩ := zeta0_range (8 * t)
    unfold zetaBump
    constructor
    · exact mul_nonneg ha (sub_nonneg.mpr hd)
    · exact (mul_le_mul_of_nonneg_left (sub_le_self 1 hc) ha).trans
        (by simpa using hb)
  · intro t ht
    have h : t / r ≤ 1 := (div_le_iff₀ hr0).mpr (by simpa)
    simp [zetaBump, zeta0_left _ h]
  · intro t ht
    have h : 2 ≤ 8 * t := by linarith
    simp [zetaBump, zeta0_right _ h]
  · intro t ht ht'
    have h : 2 ≤ t / r := (le_div_iff₀ hr0).mpr ht
    have h' : 8 * t ≤ 1 := by linarith
    simp [zetaBump, zeta0_right _ h, zeta0_left _ h']

/-- `Λ_hex`-periodic `D_6`-invariant matrix bump `B_r(z)` (eq. 2.6).
Because the disks `closedBall v (1/4)` (`v ∈ Λ_hex`) are pairwise disjoint, at every point `z`
at most one lattice vector `v` contributes. -/
noncomputable def hexBump (r : ℝ) (z : Euc 2) : Mat 2 :=
  ∑' p : ℤ × ℤ, zetaBump r ‖z - hexLatticeVec p.1 p.2‖ • radialMatVec (z - hexLatticeVec p.1 p.2)

private noncomputable def latticePoint (p : ℤ × ℤ) : Euc 2 :=
  hexLatticeVec p.1 p.2

private noncomputable def bumpPiece (r : ℝ) (z : Euc 2) : Mat 2 :=
  zetaBump r ‖z‖ • radialMatVec z

private noncomputable def rampPiece (z : Euc 2) : Mat 2 :=
  zeta0 ‖z‖ • radialMatVec z

private lemma latticePoint_zero : latticePoint (0, 0) = 0 :=
  hex_zero

private lemma latticePoint_sep {p q : ℤ × ℤ} (hpq : p ≠ q) :
    1 ≤ ‖latticePoint p - latticePoint q‖ := by
  unfold latticePoint
  rw [← hex_sub]
  apply hexLattice_min_norm
  by_contra! h
  exact hpq (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))

private lemma latticePoint_add (p q : ℤ × ℤ) :
    latticePoint (p + q) = latticePoint p + latticePoint q :=
  hex_add _ _ _ _

private lemma latticePoint_sub (p q : ℤ × ℤ) :
    latticePoint (p - q) = latticePoint p - latticePoint q :=
  hex_sub _ _ _ _

private lemma latticePoint_far {z : Euc 2} {p q : ℤ × ℤ}
    (hp : ‖z - latticePoint p‖ ≤ 1 / 2) (hq : q ≠ p) :
    1 / 2 ≤ ‖z - latticePoint q‖ := by
  have ht := dist_triangle (latticePoint q) z (latticePoint p)
  rw [dist_comm (latticePoint q) z, dist_eq_norm, dist_eq_norm,
    dist_eq_norm] at ht
  linarith [latticePoint_sep hq]

private lemma bumpPiece_outside {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 16)
    {z : Euc 2} (hz : 1 / 4 ≤ ‖z‖) :
    bumpPiece r z = 0 := by
  simp [bumpPiece, (zetaBump_props hr0 hr1).2.2.2.1 _ hz]

private lemma bumpPiece_inside {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 16)
    {z : Euc 2} (hz : ‖z‖ ≤ r) :
    bumpPiece r z = 0 := by
  simp [bumpPiece, (zetaBump_props hr0 hr1).2.2.1 _ hz]

private lemma hexBump_eq_piece_of_far {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 16)
    (z : Euc 2) (p : ℤ × ℤ)
    (h : ∀ q : ℤ × ℤ, q ≠ p → 1 / 4 ≤ ‖z - latticePoint q‖) :
    hexBump r z = bumpPiece r (z - latticePoint p) := by
  change (∑' q : ℤ × ℤ, bumpPiece r (z - latticePoint q)) = _
  exact tsum_eq_single p (fun q hq => bumpPiece_outside hr0 hr1 (h q hq))

private lemma hexBump_eq_piece {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 16)
    {z : Euc 2} {p : ℤ × ℤ} (hp : ‖z - latticePoint p‖ ≤ 1 / 2) :
    hexBump r z = bumpPiece r (z - latticePoint p) := by
  apply hexBump_eq_piece_of_far hr0 hr1
  intro q hq
  linarith [latticePoint_far hp hq]

private lemma hexBump_eq_zero_far {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 16)
    (z : Euc 2) (h : ∀ p : ℤ × ℤ, 1 / 2 < ‖z - latticePoint p‖) :
    hexBump r z = 0 := by
  change (∑' p : ℤ × ℤ, bumpPiece r (z - latticePoint p)) = 0
  have he : (fun p : ℤ × ℤ => bumpPiece r (z - latticePoint p)) =
      fun _ => 0 := by
    funext p
    exact bumpPiece_outside hr0 hr1 (by linarith [h p])
  rw [he]
  simp

private lemma hexBump_local {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 16)
    (z : Euc 2) :
    ∃ v : Euc 2, hexBump r =ᶠ[𝓝 z] fun u => bumpPiece r (u - v) := by
  have hcenter : ∃ p : ℤ × ℤ, ∀ q : ℤ × ℤ, q ≠ p →
      1 / 2 ≤ ‖z - latticePoint q‖ := by
    by_cases h : ∃ p : ℤ × ℤ, ‖z - latticePoint p‖ ≤ 1 / 2
    · obtain ⟨p, hp⟩ := h
      exact ⟨p, fun _ hq => latticePoint_far hp hq⟩
    · push_neg at h
      exact ⟨(0, 0), fun q _ => (h q).le⟩
  obtain ⟨p, hp⟩ := hcenter
  refine ⟨latticePoint p, ?_⟩
  filter_upwards [Metric.ball_mem_nhds z (show (0 : ℝ) < 1 / 4 by norm_num)]
    with u hu
  apply hexBump_eq_piece_of_far hr0 hr1
  intro q hq
  have ht := dist_triangle z u (latticePoint q)
  rw [dist_comm z u] at ht
  have hu' : dist u z < 1 / 4 := hu
  rw [dist_eq_norm z (latticePoint q), dist_eq_norm u (latticePoint q)] at ht
  linarith [hp q hq]

private lemma hexBump_at_origin {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 16)
    (z : Euc 2) (hz : ‖z‖ ≤ 1 / 2) :
    hexBump r z = bumpPiece r z := by
  have h : ‖z - latticePoint (0, 0)‖ ≤ 1 / 2 := by
    simpa [latticePoint_zero] using hz
  simpa [latticePoint_zero] using hexBump_eq_piece hr0 hr1 h

private lemma hexBump_periodic {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 16) :
    IsHexPeriodic 1 (hexBump r) := by
  intro z a b
  rw [one_smul]
  let q : ℤ × ℤ := (a, b)
  change hexBump r (z + latticePoint q) = hexBump r z
  by_cases h : ∃ p : ℤ × ℤ, ‖z - latticePoint p‖ ≤ 1 / 2
  · obtain ⟨p, hp⟩ := h
    have he : z + latticePoint q - latticePoint (p + q) = z - latticePoint p := by
      rw [latticePoint_add]
      abel
    have hp' : ‖z + latticePoint q - latticePoint (p + q)‖ ≤ 1 / 2 := by
      rw [he]
      exact hp
    rw [hexBump_eq_piece hr0 hr1 hp', hexBump_eq_piece hr0 hr1 hp, he]
  · push_neg at h
    rw [hexBump_eq_zero_far hr0 hr1 z h]
    apply hexBump_eq_zero_far hr0 hr1
    intro p
    have he : z + latticePoint q - latticePoint p = z - latticePoint (p - q) := by
      rw [latticePoint_sub]
      abel
    rw [he]
    exact h _

private lemma bumpPiece_D6 (r : ℝ) (Q : Mat 2) (hQ : IsD6Matrix Q)
    (z : Euc 2) :
    Q * bumpPiece r (Matrix.toEuclideanLin Q.transpose z) * Q.transpose =
      bumpPiece r z := by
  unfold bumpPiece
  rw [(isD6Matrix_orthogonal hQ).2.2, Matrix.mul_smul, Matrix.smul_mul,
    radial_covariant z Q hQ]

private lemma hexBump_D6 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 16) :
    IsD6Invariant (hexBump r) := by
  intro Q hQ z
  obtain ⟨h₁, h₂, hn⟩ := isD6Matrix_orthogonal hQ
  by_cases h : ∃ p : ℤ × ℤ, ‖z - latticePoint p‖ ≤ 1 / 2
  · obtain ⟨p, hp⟩ := h
    obtain ⟨a, b, hab⟩ := hexLattice_D6_invariant hQ p.1 p.2
    let q : ℤ × ℤ := (a, b)
    have hq : Matrix.toEuclideanLin Q.transpose (latticePoint p) =
        latticePoint q := hab
    have he : Matrix.toEuclideanLin Q.transpose z - latticePoint q =
        Matrix.toEuclideanLin Q.transpose (z - latticePoint p) := by
      rw [map_sub, hq]
    have hp' : ‖Matrix.toEuclideanLin Q.transpose z - latticePoint q‖ ≤ 1 / 2 := by
      rw [he, hn]
      exact hp
    rw [hexBump_eq_piece hr0 hr1 hp', he, bumpPiece_D6 r Q hQ,
      hexBump_eq_piece hr0 hr1 hp]
  · push_neg at h
    have hfar : ∀ p : ℤ × ℤ,
        1 / 2 < ‖Matrix.toEuclideanLin Q.transpose z - latticePoint p‖ := by
      intro p
      obtain ⟨a, b, hab⟩ := (goodHex_of_D6 hQ).2.2.1 p.1 p.2
      have he : Matrix.toEuclideanLin Q (latticePoint p) = latticePoint (a, b) := hab
      rw [← mv_norm_of_transpose_mul Q h₁, map_sub, he, ← mv_mul, h₂, mv_one]
      exact h _
    rw [hexBump_eq_zero_far hr0 hr1 _ hfar, hexBump_eq_zero_far hr0 hr1 _ h]
    simp

private lemma matOpNorm_smul (a : ℝ) (M : Mat 2) :
    matOpNorm (a • M) = |a| * matOpNorm M := by
  unfold matOpNorm
  rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs]

private lemma matOpNorm_zero : matOpNorm (0 : Mat 2) = 0 := by
  simp [matOpNorm]

private lemma bumpPiece_op {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 16)
    (z : Euc 2) : matOpNorm (bumpPiece r z) ≤ 1 := by
  obtain ⟨ha, hb⟩ := (zetaBump_props hr0 hr1).2.1 ‖z‖
  rw [bumpPiece, matOpNorm_smul, abs_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left (radial_op z) ha).trans (by simpa)

private lemma bumpPiece_symm (r : ℝ) (z : Euc 2) : (bumpPiece r z).IsSymm := by
  unfold Matrix.IsSymm bumpPiece
  rw [Matrix.transpose_smul, show (radialMatVec z).transpose = radialMatVec z
    from radial_symm z]

private lemma contDiffAt_euc2_norm {z : Euc 2} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : Euc 2 => ‖x‖) z := by
  exact contDiffAt_id.norm ℝ hz

private lemma contDiff_coord (i : Fin 2) :
    ContDiff ℝ ∞ (fun z : Euc 2 => z i) := by
  exact (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ).contDiff

private lemma radial_contDiffAt {z : Euc 2} (hz : z ≠ 0) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun u : Euc 2 => radialMatVec u i j) z := by
  have he : (fun u : Euc 2 => radialMatVec u i j) =ᶠ[𝓝 z]
      fun u => 2 * u i * u j / ‖u‖ ^ 2 - (1 : Mat 2) i j := by
    filter_upwards [eventually_ne_nhds hz] with u hu
    exact radial_entry hu i j
  have h₁ : ContDiffAt ℝ ∞ (fun u : Euc 2 => 2 * u i * u j) z :=
    (contDiffAt_const.mul (contDiff_coord i).contDiffAt).mul
      (contDiff_coord j).contDiffAt
  have h₂ : ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2) z :=
    (contDiffAt_euc2_norm hz).pow 2
  exact ((h₁.div h₂ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))).sub
    contDiffAt_const).congr_of_eventuallyEq he

private lemma rampPiece_smooth : IsSmoothMat rampPiece := by
  intro i j
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    have he : (fun u : Euc 2 => rampPiece u i j) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : Euc 2) (show (0 : ℝ) < 1 by norm_num)]
        with u hu
      have hu' : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
      simp [rampPiece, zeta0_left _ hu'.le]
    have hc : ContDiffAt ℝ ∞ (fun _ : Euc 2 => (0 : ℝ)) 0 := contDiffAt_const
    exact hc.congr_of_eventuallyEq he
  · change ContDiffAt ℝ ∞ (fun u : Euc 2 => zeta0 ‖u‖ * radialMatVec u i j) z
    exact (contDiff_zeta0.contDiffAt.comp z (contDiffAt_euc2_norm hz)).mul
      (radial_contDiffAt hz i j)

private lemma bumpPiece_eq_ramps {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 16)
    (z : Euc 2) :
    bumpPiece r z = rampPiece (r⁻¹ • z) - rampPiece ((8 : ℝ) • z) := by
  have he : zetaBump r ‖z‖ = zeta0 (‖z‖ / r) - zeta0 (8 * ‖z‖) := by
    unfold zetaBump
    by_cases h : ‖z‖ ≤ 1 / 8
    · rw [zeta0_left _ (by linarith : 8 * ‖z‖ ≤ 1)]
      ring
    · have h' : 2 ≤ ‖z‖ / r := (le_div_iff₀ hr0).mpr (by linarith)
      rw [zeta0_right _ h']
      ring
  unfold bumpPiece rampPiece
  rw [he, radial_scale _ (inv_ne_zero hr0.ne'), radial_scale _ (by norm_num),
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr0), abs_of_pos (by norm_num : (0 : ℝ) < 8),
    show r⁻¹ * ‖z‖ = ‖z‖ / r by ring, sub_smul]

private lemma contDiff_euc_scale (a : ℝ) :
    ContDiff ℝ ∞ (fun x : Euc 2 => a • x) := by
  exact (a • ContinuousLinearMap.id ℝ (Euc 2)).contDiff

private lemma bumpPiece_smooth {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 16) :
    IsSmoothMat (bumpPiece r) := by
  intro i j
  have he : (fun z : Euc 2 => bumpPiece r z i j) =
      fun z => rampPiece (r⁻¹ • z) i j - rampPiece ((8 : ℝ) • z) i j := by
    funext z
    rw [bumpPiece_eq_ramps hr0 hr1, Matrix.sub_apply]
  rw [he]
  exact ((rampPiece_smooth i j).comp (contDiff_euc_scale r⁻¹)).sub
    ((rampPiece_smooth i j).comp (contDiff_euc_scale 8))

private lemma hexBump_smooth {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 16) :
    IsSmoothMat (hexBump r) := by
  intro i j
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨v, hv⟩ := hexBump_local hr0 hr1 z
  have he : (fun u : Euc 2 => hexBump r u i j) =ᶠ[𝓝 z]
      fun u => bumpPiece r (u - v) i j := by
    filter_upwards [hv] with u hu
    rw [hu]
  exact (((bumpPiece_smooth hr0 hr1 i j).comp
    (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq he

/-- Complete properties of `hexBump r`: smooth, symmetric, `Λ_hex`-periodic, `D_6`-invariant,
operator norm `≤ 1`, local formula on `closedBall 0 (1/2)`, and `C^m` scaling bound `C_m r^{-m}`. -/
theorem hexBump_props {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 16) :
    IsSmoothMat (hexBump r) ∧
    (∀ z : Euc 2, (hexBump r z).IsSymm) ∧
    IsHexPeriodic 1 (hexBump r) ∧
    IsD6Invariant (hexBump r) ∧
    (∀ z : Euc 2, matOpNorm (hexBump r z) ≤ 1) ∧
    (∀ z : Euc 2, ‖z‖ ≤ 1 / 2 → hexBump r z = zetaBump r ‖z‖ • radialMatVec z) ∧
    (∀ z : Euc 2, ‖z‖ < r → hexBump r z = 0) := by
  refine ⟨hexBump_smooth hr0 hr1, ?_, hexBump_periodic hr0 hr1,
    hexBump_D6 hr0 hr1, ?_, hexBump_at_origin hr0 hr1, ?_⟩
  · intro z
    obtain ⟨v, hv⟩ := hexBump_local hr0 hr1 z
    rw [hv.eq_of_nhds]
    exact bumpPiece_symm _ _
  · intro z
    obtain ⟨v, hv⟩ := hexBump_local hr0 hr1 z
    rw [hv.eq_of_nhds]
    exact bumpPiece_op hr0 hr1 _
  · intro z hz
    rw [hexBump_at_origin hr0 hr1 z (by linarith)]
    exact bumpPiece_inside hr0 hr1 hz.le

private lemma deriv_affine (f : Euc 2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (a b : ℝ) (v : Euc 2) (m : ℕ) :
    iteratedFDeriv ℝ m (fun x : Euc 2 => b * f (a • (x - v))) =
      fun x => (b * a ^ m) • iteratedFDeriv ℝ m f (a • (x - v)) := by
  induction m with
  | zero =>
    funext x
    ext u
    simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    let g : Euc 2 → Euc 2 := fun x => a • (x - v)
    have hg (x : Euc 2) :
        HasFDerivAt g (a • ContinuousLinearMap.id ℝ (Euc 2)) x := by
      exact ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const v).const_smul a
    have hd : Differentiable ℝ (iteratedFDeriv ℝ m f) := by
      apply hf.differentiable_iteratedFDeriv
      simp
    funext x
    have hh := ((hd (g x)).hasFDerivAt.comp x (hg x)).const_smul (b * a ^ m)
    have hh' :
        fderiv ℝ (fun y => (b * a ^ m) • iteratedFDeriv ℝ m f (a • (y - v))) x =
          (b * a ^ m) •
            (fderiv ℝ (iteratedFDeriv ℝ m f) (a • (x - v))).comp
              (a • ContinuousLinearMap.id ℝ (Euc 2)) := hh.fderiv
    ext u
    rw [iteratedFDeriv_succ_apply_left, ih, hh']
    let D := fderiv ℝ (iteratedFDeriv ℝ m f) (a • (x - v))
    change (b * a ^ m) * D (a • u 0) (Fin.tail u) =
      (b * a ^ (m + 1)) * iteratedFDeriv ℝ (m + 1) f (a • (x - v)) u
    rw [map_smul, iteratedFDeriv_succ_apply_left, pow_succ]
    change (b * a ^ m) * (a * D (u 0) (Fin.tail u)) =
      (b * (a ^ m * a)) * D (u 0) (Fin.tail u)
    ring

private lemma norm_deriv_affine (f : Euc 2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (a b : ℝ) (v x : Euc 2) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y : Euc 2 => b * f (a • (y - v))) x‖ =
      |b| * |a| ^ m * ‖iteratedFDeriv ℝ m f (a • (x - v))‖ := by
  rw [deriv_affine f hf, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]

private lemma norm_deriv_scale (f : Euc 2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (a : ℝ) (x : Euc 2) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y : Euc 2 => f (a • y)) x‖ =
      |a| ^ m * ‖iteratedFDeriv ℝ m f (a • x)‖ := by
  simpa using norm_deriv_affine f hf a 1 0 x m

private lemma norm_deriv_translate (f : Euc 2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (v x : Euc 2) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y : Euc 2 => f (y - v)) x‖ =
      ‖iteratedFDeriv ℝ m f (x - v)‖ := by
  simpa using norm_deriv_affine f hf 1 1 v x m

private lemma deriv_difference (f g : Euc 2 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    iteratedFDeriv ℝ m (fun x => f x - g x) =
      fun x => iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m g x := by
  induction m with
  | zero =>
    funext x
    ext u
    simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    have hdf : Differentiable ℝ (iteratedFDeriv ℝ m f) := by
      apply hf.differentiable_iteratedFDeriv
      simp
    have hdg : Differentiable ℝ (iteratedFDeriv ℝ m g) := by
      apply hg.differentiable_iteratedFDeriv
      simp
    funext x
    have hd :
        fderiv ℝ (fun y => iteratedFDeriv ℝ m f y - iteratedFDeriv ℝ m g y) x =
          fderiv ℝ (iteratedFDeriv ℝ m f) x -
            fderiv ℝ (iteratedFDeriv ℝ m g) x :=
      ((hdf x).hasFDerivAt.sub (hdg x).hasFDerivAt).fderiv
    ext u
    rw [iteratedFDeriv_succ_apply_left, ih, hd]
    change (fderiv ℝ (iteratedFDeriv ℝ m f) x) (u 0) (Fin.tail u) -
        (fderiv ℝ (iteratedFDeriv ℝ m g) x) (u 0) (Fin.tail u) =
      iteratedFDeriv ℝ (m + 1) f x u - iteratedFDeriv ℝ (m + 1) g x u
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]

private lemma deriv_local_eq {f g : Euc 2 → ℝ} {z : Euc 2}
    (h : f =ᶠ[𝓝 z] g) (m : ℕ) :
    iteratedFDeriv ℝ m f z = iteratedFDeriv ℝ m g z := by
  induction m generalizing z with
  | zero =>
    ext u
    simp [iteratedFDeriv_zero_apply, h.eq_of_nhds]
  | succ m ih =>
    have he : iteratedFDeriv ℝ m f =ᶠ[𝓝 z] iteratedFDeriv ℝ m g := by
      filter_upwards [eventually_eventually_nhds.mpr h] with y hy
      exact ih hy
    ext u
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left,
      he.fderiv_eq]

private lemma rampPiece_compact_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i j : Fin 2) (z : Euc 2), ‖z‖ ≤ 3 →
      ‖iteratedFDeriv ℝ m (fun u : Euc 2 => rampPiece u i j) z‖ ≤ C := by
  have h (p : Fin 2 × Fin 2) :
      ∃ C : ℝ, ∀ z ∈ Metric.closedBall (0 : Euc 2) 3,
        ‖iteratedFDeriv ℝ m (fun u : Euc 2 => rampPiece u p.1 p.2) z‖ ≤ C := by
    apply (isCompact_closedBall (0 : Euc 2) 3).exists_bound_of_continuousOn
    apply Continuous.continuousOn
    apply (rampPiece_smooth p.1 p.2).continuous_iteratedFDeriv
    simp
  choose C hC using h
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro i j z hz
  have hz' : z ∈ Metric.closedBall (0 : Euc 2) 3 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  exact (hC (i, j) z hz').trans
    ((hB (Set.mem_range_self (i, j))).trans (le_max_right _ _))

private lemma rampPiece_global_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i j : Fin 2) (z : Euc 2),
      ‖iteratedFDeriv ℝ m (fun u : Euc 2 => rampPiece u i j) z‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := rampPiece_compact_bound m
  refine ⟨C, hC, ?_⟩
  intro i j z
  by_cases hz : ‖z‖ ≤ 3
  · exact hb i j z hz
  have hn : 3 < ‖z‖ := lt_of_not_ge hz
  have hn₀ : 0 < ‖z‖ := by linarith
  let a : ℝ := 3 / ‖z‖
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_iff₀ hn₀).mpr (by linarith)
  have he : ‖a • z‖ = 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact div_mul_cancel₀ _ hn₀.ne'
  have hloc : (fun u : Euc 2 => rampPiece u i j) =ᶠ[𝓝 z]
      fun u => rampPiece (a • u) i j := by
    have h₁ : ∀ᶠ u : Euc 2 in 𝓝 z, 2 < ‖u‖ :=
      (continuous_norm.tendsto z).eventually
        (lt_mem_nhds (show 2 < ‖z‖ by linarith))
    have hc : Continuous (fun u : Euc 2 => ‖a • u‖) :=
      (contDiff_euc_scale a).continuous.norm
    have h₂ : ∀ᶠ u : Euc 2 in 𝓝 z, 2 < ‖a • u‖ :=
      (hc.tendsto z).eventually
        (lt_mem_nhds (show 2 < ‖a • z‖ by rw [he]; norm_num))
    filter_upwards [h₁, h₂] with u hu hu'
    simp [rampPiece, zeta0_right _ hu.le, zeta0_right _ hu'.le,
      radial_scale a ha.ne']
  rw [deriv_local_eq hloc m, norm_deriv_scale _ (rampPiece_smooth i j),
    abs_of_pos ha]
  have hap : a ^ m ≤ 1 := pow_le_one₀ ha.le ha'
  exact (mul_le_of_le_one_left (norm_nonneg _) hap).trans (hb i j _ he.le)

private lemma bumpPiece_deriv_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r < 1 / 16 →
      ∀ (z : Euc 2) (i j : Fin 2),
      ‖iteratedFDeriv ℝ m (fun u : Euc 2 => bumpPiece r u i j) z‖ ≤
        C * r ^ (-(m : ℤ)) := by
  obtain ⟨C, hC, hb⟩ := rampPiece_global_bound m
  refine ⟨2 * C, by positivity, ?_⟩
  intro r hr0 hr1 z i j
  let f : Euc 2 → ℝ := fun u => rampPiece u i j
  have hf : ContDiff ℝ ∞ f := rampPiece_smooth i j
  have h₁ : ContDiff ℝ ∞ (fun u : Euc 2 => f (r⁻¹ • u)) :=
    hf.comp (contDiff_euc_scale r⁻¹)
  have h₂ : ContDiff ℝ ∞ (fun u : Euc 2 => f ((8 : ℝ) • u)) :=
    hf.comp (contDiff_euc_scale 8)
  have he : (fun u : Euc 2 => bumpPiece r u i j) =
      fun u => f (r⁻¹ • u) - f ((8 : ℝ) • u) := by
    funext u
    rw [bumpPiece_eq_ramps hr0 hr1]
    rfl
  have hi : (8 : ℝ) ≤ r⁻¹ := by
    rw [← one_div, le_div_iff₀ hr0]
    linarith
  have hp : (8 : ℝ) ^ m ≤ (r⁻¹) ^ m :=
    pow_le_pow_left₀ (by norm_num) hi m
  rw [he, deriv_difference _ _ h₁ h₂]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_deriv_scale f hf, norm_deriv_scale f hf,
    abs_of_pos (inv_pos.mpr hr0), abs_of_pos (by norm_num : (0 : ℝ) < 8),
    zpow_neg, zpow_natCast, ← inv_pow]
  have h₃ : ‖iteratedFDeriv ℝ m f (r⁻¹ • z)‖ ≤ C := hb i j _
  have h₄ : ‖iteratedFDeriv ℝ m f ((8 : ℝ) • z)‖ ≤ C := hb i j _
  calc
    _ ≤ (r⁻¹) ^ m * C + (r⁻¹) ^ m * C :=
      add_le_add (mul_le_mul_of_nonneg_left h₃ (by positivity))
        (mul_le_mul hp h₄ (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- Uniform `C^m` derivative scaling bound for `hexBump r`. -/
theorem hexBump_iteratedFDeriv_bound (m : ℕ) :
    ∃ C_m : ℝ, 0 < C_m ∧
    ∀ r : ℝ, 0 < r → r < 1 / 16 →
    ∀ (z : Euc 2) (i j : Fin 2),
      ‖iteratedFDeriv ℝ m (fun u : Euc 2 => hexBump r u i j) z‖ ≤ C_m * r ^ (-(m : ℤ)) := by
  obtain ⟨C, hC, hb⟩ := bumpPiece_deriv_bound m
  refine ⟨C, hC, ?_⟩
  intro r hr0 hr1 z i j
  obtain ⟨v, hv⟩ := hexBump_local hr0 hr1 z
  have he : (fun u : Euc 2 => hexBump r u i j) =ᶠ[𝓝 z]
      fun u => bumpPiece r (u - v) i j := by
    filter_upwards [hv] with u hu
    rw [hu]
  rw [deriv_local_eq he m, norm_deriv_translate _ (bumpPiece_smooth hr0 hr1 i j)]
  exact hb r hr0 hr1 _ i j

/-! ### General limit-periodic series and Lemma 2.2 -/

/-- `J`-th periodic truncation `A_J(y) = I + ∑_{j=1}^J η_j B_{r_j}(y / L_j)` (`A_0 ≡ I`). -/
noncomputable def limitPeriodicTrunc (η r L : ℕ → ℝ) (J : ℕ) (y : Euc 2) : Mat 2 :=
  1 + ∑ j ∈ Finset.Icc 1 J, η j • hexBump (r j) ((L j)⁻¹ • y)

/-- Full limit-periodic series `A(y) = I + ∑_{j=1}^∞ η_j B_{r_j}(y / L_j)`. -/
noncomputable def limitPeriodicField (η r L : ℕ → ℝ) (y : Euc 2) : Mat 2 :=
  1 + ∑' j : ℕ, if 1 ≤ j then η j • hexBump (r j) ((L j)⁻¹ • y) else 0

private noncomputable def mediaTerm (η r L : ℕ → ℝ) (j : ℕ) (y : Euc 2) : Mat 2 :=
  if 1 ≤ j then η j • hexBump (r j) ((L j)⁻¹ • y) else 0

private noncomputable def mediaWeight (η : ℕ → ℝ) (j : ℕ) : ℝ :=
  if 1 ≤ j then η j else 0

private lemma trunc_range (η r L : ℕ → ℝ) (J : ℕ) (y : Euc 2) :
    limitPeriodicTrunc η r L J y =
      1 + ∑ j ∈ Finset.range (J + 1), mediaTerm η r L j y := by
  have he : Finset.Icc 1 J =
      (Finset.range (J + 1)).filter (fun j => 1 ≤ j) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    omega
  unfold limitPeriodicTrunc mediaTerm
  rw [he, Finset.sum_filter]

private lemma field_series (η r L : ℕ → ℝ) (y : Euc 2) :
    limitPeriodicField η r L y = 1 + ∑' j : ℕ, mediaTerm η r L j y := rfl

private lemma mediaTerm_smooth {η r L : ℕ → ℝ}
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < 1 / 16) (j : ℕ) :
    IsSmoothMat (mediaTerm η r L j) := by
  intro i k
  by_cases hj : 1 ≤ j
  · have hf := (hexBump_props (hr j hj).1 (hr j hj).2).1 i k
    simp only [mediaTerm, if_pos hj, Matrix.smul_apply, smul_eq_mul]
    have hc : ContDiff ℝ ∞ (fun _ : Euc 2 => η j) := contDiff_const
    exact hc.mul (hf.comp (contDiff_euc_scale (L j)⁻¹))
  · simp only [mediaTerm, if_neg hj, Matrix.zero_apply]
    exact contDiff_const

private lemma mediaTerm_symm {η r L : ℕ → ℝ}
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < 1 / 16) (j : ℕ) (y : Euc 2) :
    (mediaTerm η r L j y).IsSymm := by
  unfold Matrix.IsSymm mediaTerm
  split_ifs with hj
  · rw [Matrix.transpose_smul]
    exact congrArg (fun M : Mat 2 => η j • M)
      ((hexBump_props (hr j hj).1 (hr j hj).2).2.1 _)
  · simp

private lemma mediaTerm_D6 {η r L : ℕ → ℝ}
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < 1 / 16) (j : ℕ) :
    IsD6Invariant (mediaTerm η r L j) := by
  intro Q hQ y
  unfold mediaTerm
  split_ifs with hj
  · rw [← map_smul, Matrix.mul_smul, Matrix.smul_mul,
      (hexBump_props (hr j hj).1 (hr j hj).2).2.2.2.1 Q hQ]
  · simp

private lemma mediaTerm_op {η r L : ℕ → ℝ}
    (hη : ∀ j : ℕ, 1 ≤ j → 0 < η j)
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < 1 / 16)
    (j : ℕ) (y : Euc 2) :
    matOpNorm (mediaTerm η r L j y) ≤ mediaWeight η j := by
  unfold mediaTerm mediaWeight
  split_ifs with hj
  · rw [matOpNorm_smul, abs_of_pos (hη j hj)]
    exact (mul_le_mul_of_nonneg_left
      ((hexBump_props (hr j hj).1 (hr j hj).2).2.2.2.2.1 _)
      (hη j hj).le).trans (by simp)
  · simp [matOpNorm_zero]

private lemma period_dvd {L : ℕ → ℕ}
    (hd : ∀ j : ℕ, 1 ≤ j → L (j - 1) ∣ L j)
    {j J : ℕ} (hj : j ≤ J) : L j ∣ L J := by
  induction J, hj using Nat.le_induction with
  | base => exact dvd_refl _
  | succ J h ih =>
    exact dvd_trans ih (by simpa using hd (J + 1) (by omega))

private lemma hex_nat_mul (a b : ℤ) (n : ℕ) :
    (n : ℝ) • hexLatticeVec a b =
      hexLatticeVec ((n : ℤ) * a) ((n : ℤ) * b) := by
  simp [hexLatticeVec, smul_add, smul_smul]

private lemma mediaTerm_periodic {η r : ℕ → ℝ} {L : ℕ → ℕ}
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < 1 / 16)
    (hL : ∀ j : ℕ, 0 < L j)
    (hd : ∀ j : ℕ, 1 ≤ j → L (j - 1) ∣ L j)
    {j J : ℕ} (hjJ : j ≤ J) :
    IsHexPeriodic (L J : ℝ) (mediaTerm η r (fun i => (L i : ℝ)) j) := by
  intro y a b
  by_cases hj : 1 ≤ j
  · obtain ⟨n, hn⟩ := period_dvd hd hjJ
    have hLp : (0 : ℝ) < L j := by exact_mod_cast hL j
    have he : (L j : ℝ)⁻¹ * (L J : ℝ) = (n : ℝ) := by
      rw [hn, Nat.cast_mul]
      field_simp
    have hp := (hexBump_props (hr j hj).1 (hr j hj).2).2.2.1
      ((L j : ℝ)⁻¹ • y) ((n : ℤ) * a) ((n : ℤ) * b)
    rw [one_smul] at hp
    simp only [mediaTerm, if_pos hj]
    rw [smul_add, smul_smul, he, hex_nat_mul, hp]
  · simp [mediaTerm, hj]

private lemma trunc_periodic {η r : ℕ → ℝ} {L : ℕ → ℕ}
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < 1 / 16)
    (hL : ∀ j : ℕ, 0 < L j)
    (hd : ∀ j : ℕ, 1 ≤ j → L (j - 1) ∣ L j) (J : ℕ) :
    IsHexPeriodic (L J : ℝ)
      (limitPeriodicTrunc η r (fun i => (L i : ℝ)) J) := by
  intro y a b
  rw [trunc_range, trunc_range]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjJ : j ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact mediaTerm_periodic hr hL hd hjJ y a b

private lemma hex_basis_independent {L : ℝ} (hL : 0 < L) :
    LinearIndependent ℝ ![L • vHex1, L • vHex2] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have h₀ := congrArg (fun x : Euc 2 => x 0) hg
  have h₁ := congrArg (fun x : Euc 2 => x 1) hg
  change g 0 * (L * 1) + g 1 * (L * (1 / 2)) = 0 at h₀
  change g 0 * (L * 0) + g 1 * (L * (Real.sqrt 3 / 2)) = 0 at h₁
  have hg₁ : g 1 = 0 := by
    have h : g 1 * (L * (Real.sqrt 3 / 2)) = 0 := by linarith
    exact (mul_eq_zero.mp h).resolve_right (by positivity)
  have hg₀ : g 0 = 0 := by
    rw [hg₁] at h₀
    exact (mul_eq_zero.mp (show g 0 * L = 0 by linarith)).resolve_right hL.ne'
  intro i
  fin_cases i
  · exact hg₀
  · exact hg₁

private lemma hexPeriodic_lattice {L : ℝ} (hL : 0 < L)
    {f : Euc 2 → Mat 2} (hf : IsHexPeriodic L f) :
    IsLatticePeriodic ![L • vHex1, L • vHex2] f := by
  refine ⟨hex_basis_independent hL, ?_⟩
  intro y k
  rw [Fin.sum_univ_two]
  have he : (k 0 : ℝ) • (L • vHex1) + (k 1 : ℝ) • (L • vHex2) =
      L • hexLatticeVec (k 0) (k 1) := by
    rw [hexLatticeVec, smul_add, smul_comm (k 0 : ℝ) L,
      smul_comm (k 1 : ℝ) L]
  change f (y + ((k 0 : ℝ) • (L • vHex1) + (k 1 : ℝ) • (L • vHex2))) = _
  rw [he, hf]

private lemma trunc_smooth {η r L : ℕ → ℝ}
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < 1 / 16) (J : ℕ) :
    IsSmoothMat (limitPeriodicTrunc η r L J) := by
  intro i k
  have he : (fun y => limitPeriodicTrunc η r L J y i k) =
      fun y => (1 : Mat 2) i k +
        ∑ j ∈ Finset.range (J + 1), mediaTerm η r L j y i k := by
    funext y
    rw [trunc_range, Matrix.add_apply, Matrix.sum_apply]
  rw [he]
  apply ContDiff.add contDiff_const
  apply ContDiff.sum
  intro j hj
  exact mediaTerm_smooth hr j i k

private lemma trunc_symm {η r L : ℕ → ℝ}
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < 1 / 16) (J : ℕ) (y : Euc 2) :
    (limitPeriodicTrunc η r L J y).IsSymm := by
  unfold Matrix.IsSymm
  rw [trunc_range, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact mediaTerm_symm hr j y

private lemma trunc_D6 {η r L : ℕ → ℝ}
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < 1 / 16) (J : ℕ) :
    IsD6Invariant (limitPeriodicTrunc η r L J) := by
  intro Q hQ y
  rw [trunc_range, trunc_range, mul_add, add_mul, mul_one,
    (isD6Matrix_orthogonal hQ).2.1, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact mediaTerm_D6 hr j Q hQ y

private lemma matOpNorm_nonneg (M : Mat 2) : 0 ≤ matOpNorm M :=
  norm_nonneg _

private lemma matOpNorm_sub_le (M N : Mat 2) :
    matOpNorm (M - N) ≤ matOpNorm M + matOpNorm N := by
  unfold matOpNorm
  rw [map_sub, map_sub]
  exact norm_sub_le _ _

private lemma matOpNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Mat 2) :
    matOpNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, matOpNorm (f i) := by
  unfold matOpNorm
  rw [map_sum, map_sum]
  exact norm_sum_le _ _

private lemma trunc_op {δ : ℝ} {η r L : ℕ → ℝ}
    (hη : ∀ j : ℕ, 1 ≤ j → 0 < η j)
    (hs : Summable (mediaWeight η))
    (hsmall : (∑' j, mediaWeight η j) ≤ δ / 8)
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < 1 / 16)
    (J : ℕ) (y : Euc 2) :
    matOpNorm (limitPeriodicTrunc η r L J y - 1) ≤ δ / 8 := by
  rw [trunc_range, add_sub_cancel_left]
  refine (matOpNorm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun j _ => mediaTerm_op hη hr j y)).trans ?_
  refine (hs.sum_le_tsum _ ?_).trans hsmall
  intro j hj
  unfold mediaWeight
  split_ifs with h
  · exact (hη j h).le
  · exact le_rfl

private lemma quadForm_sub_identity (M : Mat 2) (x : Euc 2) :
    quadForm M x - ‖x‖ ^ 2 =
      inner ℝ (Matrix.toEuclideanLin (M - 1) x) x := by
  rw [euc_two_sq]
  simp [quadForm, Fin.sum_univ_two, PiLp.inner_apply, Real.inner_apply,
    mv_coord, Matrix.sub_apply, Matrix.one_apply]
  <;> ring

private lemma elliptic_of_op {A : Euc 2 → Mat 2} {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ y, (A y).IsSymm)
    (hb : ∀ y, matOpNorm (A y - 1) ≤ δ / 8) :
    IsSymmElliptic A (1 - δ) (1 + δ) := by
  refine ⟨hs, ?_⟩
  intro y x
  have hop : ‖Matrix.toEuclideanLin (A y - 1) x‖ ≤ δ * ‖x‖ := by
    have h := (Matrix.toEuclideanLin (A y - 1)).toContinuousLinearMap.le_opNorm x
    exact h.trans (mul_le_mul_of_nonneg_right
      (show matOpNorm (A y - 1) ≤ δ by linarith [hb y]) (norm_nonneg _))
  have hq : |quadForm (A y) x - ‖x‖ ^ 2| ≤ δ * ‖x‖ ^ 2 := by
    rw [quadForm_sub_identity]
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul_of_nonneg_right hop (norm_nonneg _)).trans (by ring_nf; exact le_rfl)
  obtain ⟨h₁, h₂⟩ := abs_le.mp hq
  constructor <;> nlinarith

open scoped Matrix.Norms.Elementwise

private noncomputable def matrixOpEquiv :
    Mat 2 ≃L[ℝ] (Euc 2 →L[ℝ] Euc 2) :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

private lemma matrixOpEquiv_norm (M : Mat 2) :
    ‖matrixOpEquiv M‖ = matOpNorm M := rfl

private lemma clm_hasSum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) {f : ℕ → E} (h : Summable f) :
    HasSum (fun j => T (f j)) (T (∑' j, f j)) := by
  have ht : Tendsto (fun s : Finset ℕ => ∑ j ∈ s, f j) atTop (𝓝 (∑' j, f j)) :=
    h.hasSum
  have hc := (T.continuous.tendsto _).comp ht
  change Tendsto (fun s : Finset ℕ => ∑ j ∈ s, T (f j)) atTop
    (𝓝 (T (∑' j, f j)))
  simpa only [Function.comp_def, map_sum] using hc

private lemma summable_endomorphisms {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℕ → (E →L[ℝ] E)} {b : ℕ → ℝ}
    (hb : Summable b) (hf : ∀ j, ‖f j‖ ≤ b j) :
    Summable f :=
  Summable.of_norm_bounded hb hf

set_option synthInstance.maxHeartbeats 400000 in
private lemma matrix_series_summable {f : ℕ → Mat 2} {b : ℕ → ℝ}
    (hb : Summable b) (hf : ∀ j, matOpNorm (f j) ≤ b j) :
    Summable f := by
  have hs : Summable (fun j => matrixOpEquiv (f j)) :=
    summable_endomorphisms hb (fun j => by rw [matrixOpEquiv_norm]; exact hf j)
  have h := (clm_hasSum matrixOpEquiv.symm.toContinuousLinearMap hs).summable
  have he : (fun j => matrixOpEquiv.symm.toContinuousLinearMap
      (matrixOpEquiv (f j))) = f := by
    funext j
    exact matrixOpEquiv.symm_apply_apply (f j)
  rw [← he]
  exact h

private lemma matOpNorm_tsum_le {f : ℕ → Mat 2} {b : ℕ → ℝ}
    (hb : Summable b) (hf : ∀ j, matOpNorm (f j) ≤ b j) :
    matOpNorm (∑' j, f j) ≤ ∑' j, b j := by
  have hs := matrix_series_summable hb hf
  have he : (∑' j, matrixOpEquiv (f j)) = matrixOpEquiv (∑' j, f j) :=
    (clm_hasSum matrixOpEquiv.toContinuousLinearMap hs).tsum_eq
  have hn : Summable (fun j => ‖matrixOpEquiv (f j)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by rw [matrixOpEquiv_norm]; exact hf j) hb
  rw [← matrixOpEquiv_norm, ← he]
  exact (norm_tsum_le_tsum_norm hn).trans
    (hn.tsum_le_tsum (fun j => by rw [matrixOpEquiv_norm]; exact hf j) hb)

private noncomputable def entryCLM (i j : Fin 2) : Mat 2 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j
      map_add' := by intro M N; rfl
      map_smul' := by intro c M; rfl }

private noncomputable def conjugateCLM (Q : Mat 2) : Mat 2 →L[ℝ] Mat 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => Q * M * Q.transpose
      map_add' := by intro M N; rw [mul_add, add_mul]
      map_smul' := by
        intro c M
        simp [Matrix.mul_smul, Matrix.smul_mul] }

private lemma matrix_tsum_apply {f : ℕ → Mat 2} (hf : Summable f) (i j : Fin 2) :
    (∑' n, f n) i j = ∑' n, f n i j :=
  (clm_hasSum (entryCLM i j) hf).tsum_eq.symm

private lemma matrix_tsum_conj {f : ℕ → Mat 2} (hf : Summable f) (Q : Mat 2) :
    Q * (∑' n, f n) * Q.transpose = ∑' n, Q * f n * Q.transpose :=
  (clm_hasSum (conjugateCLM Q) hf).tsum_eq.symm

private lemma media_summable {η r L : ℕ → ℝ}
    (hη : ∀ j : ℕ, 1 ≤ j → 0 < η j)
    (hs : Summable (mediaWeight η))
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < 1 / 16)
    (y : Euc 2) :
    Summable (fun j => mediaTerm η r L j y) :=
  matrix_series_summable hs (fun j => mediaTerm_op hη hr j y)

private lemma field_op {δ : ℝ} {η r L : ℕ → ℝ}
    (hη : ∀ j : ℕ, 1 ≤ j → 0 < η j)
    (hs : Summable (mediaWeight η))
    (hsmall : (∑' j, mediaWeight η j) ≤ δ / 8)
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < 1 / 16)
    (y : Euc 2) :
    matOpNorm (limitPeriodicField η r L y - 1) ≤ δ / 8 := by
  rw [field_series, add_sub_cancel_left]
  exact (matOpNorm_tsum_le hs (fun j => mediaTerm_op hη hr j y)).trans hsmall

private lemma field_symm {η r L : ℕ → ℝ}
    (hη : ∀ j : ℕ, 1 ≤ j → 0 < η j)
    (hs : Summable (mediaWeight η))
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < 1 / 16)
    (y : Euc 2) :
    (limitPeriodicField η r L y).IsSymm := by
  have ht : Summable (fun j => mediaTerm η r L j y) := media_summable hη hs hr y
  unfold Matrix.IsSymm
  ext i j
  rw [Matrix.transpose_apply, field_series, Matrix.add_apply, Matrix.add_apply,
    matrix_tsum_apply ht, matrix_tsum_apply ht]
  have h₁ : (1 : Mat 2) j i = (1 : Mat 2) i j := by
    simp [Matrix.one_apply, eq_comm]
  rw [h₁]
  congr 1
  apply tsum_congr
  intro n
  exact congrArg (fun M : Mat 2 => M i j)
    (show (mediaTerm η r L n y).transpose = mediaTerm η r L n y
      from mediaTerm_symm hr n y)

private lemma field_D6 {η r L : ℕ → ℝ}
    (hη : ∀ j : ℕ, 1 ≤ j → 0 < η j)
    (hs : Summable (mediaWeight η))
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < 1 / 16) :
    IsD6Invariant (limitPeriodicField η r L) := by
  intro Q hQ y
  have ht : Summable (fun j =>
      mediaTerm η r L j (Matrix.toEuclideanLin Q.transpose y)) :=
    media_summable hη hs hr _
  rw [field_series, field_series, mul_add, add_mul, mul_one,
    (isD6Matrix_orthogonal hQ).2.1, matrix_tsum_conj ht]
  congr 1
  apply tsum_congr
  intro j
  exact mediaTerm_D6 hr j Q hQ y

private lemma field_tail {η r L : ℕ → ℝ}
    (hη : ∀ j : ℕ, 1 ≤ j → 0 < η j)
    (hs : Summable (mediaWeight η))
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < 1 / 16)
    (J : ℕ) (y : Euc 2) :
    limitPeriodicField η r L y - limitPeriodicTrunc η r L J y =
      ∑' n : ℕ, mediaTerm η r L (n + (J + 1)) y := by
  have ht : Summable (fun j => mediaTerm η r L j y) := media_summable hη hs hr y
  rw [field_series, trunc_range, ← ht.sum_add_tsum_nat_add (J + 1)]
  abel

private lemma field_tail_op {η r L : ℕ → ℝ}
    (hη : ∀ j : ℕ, 1 ≤ j → 0 < η j)
    (hs : Summable (mediaWeight η))
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < 1 / 16)
    (J : ℕ) (y : Euc 2) :
    matOpNorm (limitPeriodicField η r L y - limitPeriodicTrunc η r L J y) ≤
      ∑' n : ℕ, mediaWeight η (n + (J + 1)) := by
  rw [field_tail hη hs hr J y]
  exact matOpNorm_tsum_le ((summable_nat_add_iff (J + 1)).mpr hs)
    (fun n => mediaTerm_op hη hr _ y)

private noncomputable def derivativeWeight (η r L : ℕ → ℝ) (m j : ℕ) : ℝ :=
  if 1 ≤ j then η j * (r j * L j) ^ (-(m : ℤ)) else 0

private lemma derivativeWeight_summable {η r L : ℕ → ℝ}
    (hs : Summable (mediaWeight η))
    (hg : ∀ m : ℕ, 1 ≤ m → Summable (derivativeWeight η r L m))
    (m : ℕ) : Summable (derivativeWeight η r L m) := by
  cases m with
  | zero =>
    have he : derivativeWeight η r L 0 = mediaWeight η := by
      funext j
      simp [derivativeWeight, mediaWeight]
    rw [he]
    exact hs
  | succ m =>
    exact hg _ (by omega)

private lemma mediaTerm_deriv_bound {η r L : ℕ → ℝ}
    (hη : ∀ j : ℕ, 1 ≤ j → 0 < η j)
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < 1 / 16)
    (hL : ∀ j : ℕ, 0 < L j)
    (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (y : Euc 2) (i k : Fin 2),
      ‖iteratedFDeriv ℝ m (fun u => mediaTerm η r L j u i k) y‖ ≤
        C * derivativeWeight η r L m j := by
  obtain ⟨C, hC, hb⟩ := hexBump_iteratedFDeriv_bound m
  refine ⟨C, hC, ?_⟩
  intro j y i k
  by_cases hj : 1 ≤ j
  · have hf := (hexBump_props (hr j hj).1 (hr j hj).2).1 i k
    have he : (fun u => mediaTerm η r L j u i k) =
        fun u : Euc 2 => η j * hexBump (r j) ((L j)⁻¹ • (u - 0)) i k := by
      funext u
      simp [mediaTerm, hj]
    rw [he, norm_deriv_affine _ hf, abs_of_pos (hη j hj),
      abs_of_pos (inv_pos.mpr (hL j)), sub_zero]
    refine (mul_le_mul_of_nonneg_left
      (hb _ (hr j hj).1 (hr j hj).2 _ i k)
      (mul_nonneg (hη j hj).le (pow_nonneg (inv_nonneg.mpr (hL j).le) _))).trans ?_
    rw [derivativeWeight, if_pos hj, mul_zpow, zpow_neg, zpow_natCast,
      zpow_neg, zpow_natCast, inv_pow]
    ring_nf
    <;> exact le_rfl
  · have he : (fun u => mediaTerm η r L j u i k) =
        fun _ : Euc 2 => (0 : ℝ) := by
      funext u
      simp [mediaTerm, hj]
    have hz := norm_deriv_affine (fun _ : Euc 2 => (0 : ℝ)) contDiff_const
      1 0 0 y m
    rw [he, derivativeWeight, if_neg hj, mul_zero]
    simpa using hz.le

private lemma contDiff_and_iteratedFDeriv_tsum_bound
    (f : ℕ → Euc 2 → ℝ) (b : ℕ → ℕ → ℝ)
    (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hs : ∀ m, Summable (b m))
    (hb : ∀ m j x, ‖iteratedFDeriv ℝ m (f j) x‖ ≤ b m j) :
    ContDiff ℝ ∞ (fun x => ∑' j, f j x) ∧
      ∀ (m : ℕ) (x : Euc 2),
        ‖iteratedFDeriv ℝ m (fun y => ∑' j, f j y) x‖ ≤ ∑' j, b m j := by
  have hs' : ∀ m : ℕ, (m : ENat) ≤ ⊤ → Summable (b m) :=
    fun m _ => hs m
  refine ⟨contDiff_tsum hf hs' (by intros; apply hb), ?_⟩
  intro m x
  have he : iteratedFDeriv ℝ m (fun y => ∑' j, f j y) x =
      ∑' j, iteratedFDeriv ℝ m (f j) x := by
    first
    | apply iteratedFDeriv_tsum_apply hf hs' (by intros; apply hb) <;> simp
    | apply iteratedFDeriv_tsum hf hs' (by intros; apply hb) <;> simp
    | rw [iteratedFDeriv_tsum hf hs' (by intros; apply hb)] <;> simp
  rw [he]
  have hn : Summable (fun j => ‖iteratedFDeriv ℝ m (f j) x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => hb m j x) (hs m)
  exact (norm_tsum_le_tsum_norm hn).trans
    (hn.tsum_le_tsum (fun j => hb m j x) (hs m))

private lemma field_smooth_and_approx {η r L : ℕ → ℝ}
    (hη : ∀ j : ℕ, 1 ≤ j → 0 < η j)
    (hs : Summable (mediaWeight η))
    (hr : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < 1 / 16)
    (hL : ∀ j : ℕ, 0 < L j)
    (hg : ∀ m : ℕ, 1 ≤ m → Summable (derivativeWeight η r L m)) :
    IsSmoothMat (limitPeriodicField η r L) ∧
    ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
      ∀ (y : Euc 2) (i k : Fin 2),
      ‖iteratedFDeriv ℝ m (fun z =>
        limitPeriodicField η r L z i k - limitPeriodicTrunc η r L J z i k) y‖ ≤ ε := by
  choose C hC hb using mediaTerm_deriv_bound hη hr hL
  let b : ℕ → ℕ → ℝ := fun m j => C m * derivativeWeight η r L m j
  have hbs (m : ℕ) : Summable (b m) :=
    (derivativeWeight_summable hs hg m).mul_left (C m)
  have hbd (m j : ℕ) (x : Euc 2) (i k : Fin 2) :
      ‖iteratedFDeriv ℝ m (fun y => mediaTerm η r L j y i k) x‖ ≤ b m j :=
    hb m j x i k
  constructor
  · intro i k
    have he : (fun y => limitPeriodicField η r L y i k) =
        fun y => (1 : Mat 2) i k + ∑' j, mediaTerm η r L j y i k := by
      funext y
      rw [field_series, Matrix.add_apply, matrix_tsum_apply (media_summable hη hs hr y)]
    rw [he]
    apply ContDiff.add contDiff_const
    exact (contDiff_and_iteratedFDeriv_tsum_bound
      (fun j y => mediaTerm η r L j y i k) b
      (fun j => mediaTerm_smooth hr j i k) hbs
      (fun m j x => hbd m j x i k)).1
  · intro m ε hε
    have ht : Tendsto (fun J : ℕ => ∑' n : ℕ, b m (n + (J + 1)))
        atTop (𝓝 0) := by
      have hp := (hbs m).hasSum.tendsto_sum_nat
      have hp' := hp.comp (tendsto_add_atTop_nat 1)
      have he : (fun J : ℕ => ∑' n : ℕ, b m (n + (J + 1))) =
          fun J => (∑' n, b m n) - ∑ n ∈ Finset.range (J + 1), b m n := by
        funext J
        exact eq_sub_of_add_eq' ((hbs m).sum_add_tsum_nat_add (J + 1))
      rw [he]
      simpa only [Function.comp_def, sub_self] using
        (tendsto_const_nhds (x := ∑' n, b m n)).sub hp'
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
    refine ⟨J₀, ?_⟩
    intro J hJ y i k
    have he : (fun z => limitPeriodicField η r L z i k -
        limitPeriodicTrunc η r L J z i k) =
        fun z => ∑' n, mediaTerm η r L (n + (J + 1)) z i k := by
      funext z
      have hts : Summable (fun n => mediaTerm η r L (n + (J + 1)) z) :=
        (summable_nat_add_iff (J + 1)).mpr (media_summable hη hs hr z)
      rw [← Matrix.sub_apply, field_tail hη hs hr J z, matrix_tsum_apply hts]
    rw [he]
    have h := contDiff_and_iteratedFDeriv_tsum_bound
      (fun n z => mediaTerm η r L (n + (J + 1)) z i k)
      (fun l n => b l (n + (J + 1)))
      (fun n => mediaTerm_smooth hr _ i k)
      (fun l => (summable_nat_add_iff (J + 1)).mpr (hbs l))
      (fun l n x => hbd l _ x i k)
    exact (h.2 m y).trans (hJ₀ J hJ).le

/-- General regularity, symmetry, ellipticity, and `C^m` limit-periodicity of
`limitPeriodicField η r L` (shared by Theorem 1.1 and Theorem 1.2). -/
theorem limitPeriodicField_general_props
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {η r : ℕ → ℝ} {L : ℕ → ℕ}
    (hη_pos : ∀ j : ℕ, 1 ≤ j → 0 < η j)
    (hη_sum : Summable (fun j : ℕ => if 1 ≤ j then η j else 0))
    (hη_small : (∑' j : ℕ, if 1 ≤ j then η j else 0) ≤ δ / 8)
    (hr_range : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < 1 / 16)
    (hL0 : L 0 = 1)
    (hL_pos : ∀ j : ℕ, 0 < L j)
    (hL_dvd : ∀ j : ℕ, 1 ≤ j → L (j - 1) ∣ L j)
    (hrL_grow : ∀ m : ℕ, 1 ≤ m →
      Summable (fun j : ℕ => if 1 ≤ j then η j * (r j * (L j : ℝ)) ^ (-(m : ℤ)) else 0)) :
    let Lr : ℕ → ℝ := fun j => (L j : ℝ)
    let A_J := limitPeriodicTrunc η r Lr
    let A := limitPeriodicField η r Lr
    (∀ J : ℕ, IsSmoothMat (A_J J) ∧ (∀ y, (A_J J y).IsSymm) ∧
      IsHexPeriodic (Lr J) (A_J J) ∧ IsD6Invariant (A_J J) ∧
      (∀ y, matOpNorm (A_J J y - 1) ≤ δ / 8) ∧ IsSymmElliptic (A_J J) (1 - δ) (1 + δ)) ∧
    IsSmoothMat A ∧ IsCmLimitPeriodic A ∧ IsD6Invariant A ∧
    (∀ y, matOpNorm (A y - 1) ≤ δ / 8) ∧ IsSymmElliptic A (1 - δ) (1 + δ) := by
  let Lr : ℕ → ℝ := fun j => (L j : ℝ)
  let A_J := limitPeriodicTrunc η r Lr
  let A := limitPeriodicField η r Lr
  have hLp (j : ℕ) : 0 < Lr j := by
    unfold Lr
    exact_mod_cast hL_pos j
  have hs : Summable (mediaWeight η) := hη_sum
  have hsmall : (∑' j, mediaWeight η j) ≤ δ / 8 := hη_small
  have hg : ∀ m : ℕ, 1 ≤ m → Summable (derivativeWeight η r Lr m) :=
    hrL_grow
  obtain ⟨hsm, happ⟩ := field_smooth_and_approx hη_pos hs hr_range hLp hg
  have ht (J : ℕ) : IsSmoothMat (A_J J) :=
    trunc_smooth hr_range J
  have hsym (J : ℕ) (y : Euc 2) : (A_J J y).IsSymm :=
    trunc_symm hr_range J y
  have hper (J : ℕ) : IsHexPeriodic (Lr J) (A_J J) :=
    trunc_periodic hr_range hL_pos hL_dvd J
  have hop (J : ℕ) (y : Euc 2) : matOpNorm (A_J J y - 1) ≤ δ / 8 :=
    trunc_op hη_pos hs hsmall hr_range J y
  have hopA (y : Euc 2) : matOpNorm (A y - 1) ≤ δ / 8 :=
    field_op hη_pos hs hsmall hr_range y
  have hsymA (y : Euc 2) : (A y).IsSymm :=
    field_symm hη_pos hs hr_range y
  refine ⟨?_, hsm, ?_, field_D6 hη_pos hs hr_range, hopA,
    elliptic_of_op hδ0 hsymA hopA⟩
  · intro J
    exact ⟨ht J, hsym J, hper J, trunc_D6 hr_range J, hop J,
      elliptic_of_op hδ0 (hsym J) (hop J)⟩
  · refine ⟨hsm, A_J, fun J => ![Lr J • vHex1, Lr J • vHex2], ?_, happ⟩
    intro J
    exact ⟨ht J, hsym J, hexPeriodic_lattice (hLp J) (hper J)⟩

/-! ### Dyadic estimates and support localization -/

private lemma dyadic_r_range {w : ℝ → ℝ} {K₀ : ℕ} (S : DyadicScales w K₀)
    (j : ℕ) (hj : 1 ≤ j) :
    0 < S.r_j j ∧ S.r_j j < 1 / 16 := by
  obtain ⟨h₀, h₁⟩ := S.r_j_bounds j hj
  exact ⟨h₀, h₁.trans (by norm_num)⟩

private lemma dyadic_L_pos {w : ℝ → ℝ} {K₀ : ℕ} (S : DyadicScales w K₀)
    (j : ℕ) : (0 : ℝ) < S.L j := by
  exact_mod_cast S.hL_pos j

private lemma dyadic_L_strict {w : ℝ → ℝ} {K₀ : ℕ} (S : DyadicScales w K₀) :
    StrictMono S.L := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h := (S.nesting (j + 1) (by omega)).1
  rw [Nat.add_sub_cancel] at h
  have hr := (dyadic_r_range S (j + 1) (by omega)).2
  have hp := dyadic_L_pos S (j + 1)
  have h' : (S.L j : ℝ) < S.L (j + 1) := by
    nlinarith [mul_lt_mul_of_pos_right hr hp, dyadic_L_pos S j]
  exact_mod_cast h'

private lemma dyadic_rL_lower {w : ℝ → ℝ} {K₀ : ℕ} (S : DyadicScales w K₀)
    (j : ℕ) (hj : 1 ≤ j) :
    1 ≤ S.r_j j * (S.L j : ℝ) := by
  have h := (S.nesting j hj).1
  have hp : (1 : ℝ) ≤ S.L (j - 1) := by
    exact_mod_cast S.hL_pos (j - 1)
  linarith

private lemma dyadic_rL_mono {w : ℝ → ℝ} {K₀ : ℕ} (S : DyadicScales w K₀)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    S.r_j j * (S.L j : ℝ) ≤ S.r_j k * (S.L k : ℝ) := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hk' : 1 ≤ k := by omega
    have hr := (dyadic_r_range S k hk').2
    have hp := dyadic_L_pos S k
    have hn := (S.nesting (k + 1) (by omega)).1
    rw [Nat.add_sub_cancel] at hn
    exact ih.trans (by nlinarith [mul_lt_mul_of_pos_right hr hp])

private lemma dyadic_k_growth {w : ℝ → ℝ} {K₀ : ℕ} (S : DyadicScales w K₀)
    (j : ℕ) (hj : 1 ≤ j) (n : ℕ) :
    S.k j + n ≤ S.k (n + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add]
    exact (Nat.succ_le_succ ih).trans (S.hk_mono (n + j) (by omega))

private lemma dyadic_pow_bound {w : ℝ → ℝ} {K₀ : ℕ} (S : DyadicScales w K₀)
    (j : ℕ) (hj : 1 ≤ j) (n : ℕ) :
    (2 : ℝ) ^ (-(S.k (n + j) : ℤ)) ≤
      (2 : ℝ) ^ (-(S.k j : ℤ)) * (1 / 2 : ℝ) ^ n := by
  have h := dyadic_k_growth S j hj n
  have hp : (2 : ℝ) ^ (S.k j + n) ≤ (2 : ℝ) ^ S.k (n + j) :=
    pow_le_pow_right₀ (by norm_num) h
  rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
    one_div, inv_pow, ← mul_inv, ← pow_add]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hp

private lemma dyadic_tail_bound {w : ℝ → ℝ} {K₀ : ℕ} (S : DyadicScales w K₀)
    {c : ℝ} (hc : 0 < c) (J : ℕ) :
    (∑' n : ℕ, mediaWeight (fun j => c * (2 : ℝ) ^ (-(S.k j : ℤ)))
      (n + (J + 1))) ≤ 2 * c * (2 : ℝ) ^ (-(S.k (J + 1) : ℤ)) := by
  let b := c * (2 : ℝ) ^ (-(S.k (J + 1) : ℤ))
  let f := fun n : ℕ => mediaWeight (fun j => c * (2 : ℝ) ^ (-(S.k j : ℤ)))
    (n + (J + 1))
  have hg := hasSum_geometric_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  have hg' : Summable (fun n : ℕ => b * (1 / 2 : ℝ) ^ n) :=
    hg.summable.mul_left b
  have hle (n : ℕ) : f n ≤ b * (1 / 2 : ℝ) ^ n := by
    unfold f mediaWeight b
    rw [if_pos (show 1 ≤ n + (J + 1) by omega), mul_assoc]
    exact mul_le_mul_of_nonneg_left (dyadic_pow_bound S (J + 1) (by omega) n) hc.le
  have hf : Summable f := by
    apply Summable.of_nonneg_of_le _ hle hg'
    intro n
    unfold f mediaWeight
    split_ifs <;> positivity
  refine (hf.tsum_le_tsum hle hg').trans ?_
  rw [tsum_mul_left, hg.tsum_eq]
  unfold b
  ring_nf
  <;> exact le_rfl

private lemma dyadic_weight_summable {w : ℝ → ℝ} {K₀ : ℕ}
    (S : DyadicScales w K₀) (c : ℝ) :
    Summable (mediaWeight (fun j => c * (2 : ℝ) ^ (-(S.k j : ℤ)))) := by
  change Summable (fun j : ℕ => if 1 ≤ j then
    c * (2 : ℝ) ^ (-(S.k j : ℤ)) else 0)
  simpa only [mul_ite, mul_zero] using S.summable_two_pow_neg_k.mul_left c

private lemma dyadic_weight_small {w : ℝ → ℝ} {K₀ : ℕ}
    (S : DyadicScales w K₀) {δ c : ℝ} (hc : 0 < c) (hc' : c ≤ δ / 4) :
    (∑' j, mediaWeight (fun j => c * (2 : ℝ) ^ (-(S.k j : ℤ))) j) ≤ δ / 8 := by
  let η := fun j => c * (2 : ℝ) ^ (-(S.k j : ℤ))
  have hs : Summable (mediaWeight η) := dyadic_weight_summable S c
  have ht := dyadic_tail_bound S hc 0
  have hk : 2 ≤ S.k 1 := by
    have h₁ := S.hk_gt 1 le_rfl
    have h₂ := (le_max_left 20 K₀).trans S.hk_init_ge
    omega
  have hp : (2 : ℝ) ^ (-(S.k 1 : ℤ)) ≤ 1 / 4 := by
    rw [zpow_neg, zpow_natCast]
    have hpow : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ S.k 1 :=
      pow_le_pow_right₀ (by norm_num) hk
    exact (inv_le_inv₀ (by positivity) (by norm_num : (0 : ℝ) < 2 ^ 2)).mpr hpow
      |>.trans (by norm_num)
  change (∑' j, mediaWeight η j) ≤ δ / 8
  rw [← hs.sum_add_tsum_nat_add 1]
  have hz : mediaWeight η 0 = 0 := by simp [mediaWeight]
  rw [Finset.sum_range_one, hz, zero_add]
  refine ht.trans ?_
  change 2 * c * (2 : ℝ) ^ (-(S.k 1 : ℤ)) ≤ δ / 8
  nlinarith [mul_le_mul_of_nonneg_left hp hc.le]

private lemma dyadic_growth_summable {w : ℝ → ℝ} {K₀ : ℕ}
    (S : DyadicScales w K₀) {c : ℝ} (hc : 0 < c)
    (m : ℕ) :
    Summable (fun j : ℕ => if 1 ≤ j then
      (c * (2 : ℝ) ^ (-(S.k j : ℤ))) *
        (S.r_j j * (S.L j : ℝ)) ^ (-(m : ℤ)) else 0) := by
  apply Summable.of_nonneg_of_le _ _ (dyadic_weight_summable S c)
  · intro j
    split_ifs with hj
    · have hr := (dyadic_r_range S j hj).1
      have hL := dyadic_L_pos S j
      positivity
    · exact le_rfl
  · intro j
    unfold mediaWeight
    split_ifs with hj
    · have h := dyadic_rL_lower S j hj
      have hp : 1 ≤ (S.r_j j * (S.L j : ℝ)) ^ m :=
        one_le_pow₀ h
      have hi : (S.r_j j * (S.L j : ℝ)) ^ (-(m : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ hp
      exact mul_le_of_le_one_right (by positivity) hi
    · exact le_rfl

private lemma dyadic_localization {w : ℝ → ℝ} {K₀ : ℕ}
    (S : DyadicScales w K₀) (η : ℕ → ℝ) (J : ℕ) (y : Euc 2)
    (hy : ‖y‖ < S.r_j (J + 1) * (S.L (J + 1) : ℝ)) :
    limitPeriodicField η S.r_j (fun j => (S.L j : ℝ)) y =
      limitPeriodicTrunc η S.r_j (fun j => (S.L j : ℝ)) J y := by
  let Lr := fun j => (S.L j : ℝ)
  rw [field_series, trunc_range]
  congr 1
  apply tsum_eq_sum
  intro j hj
  have hj' : J + 1 ≤ j := by
    have := Finset.mem_range.not.mp hj
    omega
  have hj₁ : 1 ≤ j := by omega
  have hr := dyadic_r_range S j hj₁
  have hL := dyadic_L_pos S j
  have hy' : ‖y‖ < S.r_j j * (S.L j : ℝ) :=
    hy.trans_le (dyadic_rL_mono S (by omega) hj')
  have hn : ‖(S.L j : ℝ)⁻¹ • y‖ < S.r_j j := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL),
      ← div_eq_inv_mul, div_lt_iff₀ hL]
    exact hy'
  simp [mediaTerm, hj₁, (hexBump_props hr.1 hr.2).2.2.2.2.2.2 _ hn]

private lemma trunc_succ (η r L : ℕ → ℝ) (J : ℕ) (y : Euc 2) :
    limitPeriodicTrunc η r L (J + 1) y =
      limitPeriodicTrunc η r L J y +
        η (J + 1) • hexBump (r (J + 1)) ((L (J + 1))⁻¹ • y) := by
  rw [trunc_range, trunc_range, Finset.sum_range_succ, ← add_assoc]
  simp [mediaTerm]

private lemma dyadic_annulus {w : ℝ → ℝ} {K₀ : ℕ}
    (S : DyadicScales w K₀) (η : ℕ → ℝ) (j : ℕ) (hj : 1 ≤ j)
    (y : Euc 2) (hy : y ∈ closedAnnulus (S.R_minus j) (S.R_plus j)) :
    limitPeriodicField η S.r_j (fun j => (S.L j : ℝ)) y =
      limitPeriodicTrunc η S.r_j (fun j => (S.L j : ℝ)) (j - 1) y +
        η j • radialMatVec y := by
  obtain ⟨hy₁, hy₂⟩ := hy
  have hn := (S.nesting (j + 1) (by omega)).1
  rw [Nat.add_sub_cancel] at hn
  have hL := dyadic_L_pos S j
  have hr := dyadic_r_range S j hj
  unfold DyadicScales.R_plus at hy₂
  unfold DyadicScales.R_minus at hy₁
  have hloc : ‖y‖ < S.r_j (j + 1) * (S.L (j + 1) : ℝ) := by
    linarith
  have hnorm : ‖(S.L j : ℝ)⁻¹ • y‖ = ‖y‖ / (S.L j : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), div_eq_inv_mul]
  have h₁ : 2 * S.r_j j ≤ ‖(S.L j : ℝ)⁻¹ • y‖ := by
    rw [hnorm, le_div_iff₀ hL]
    exact hy₁
  have h₂ : ‖(S.L j : ℝ)⁻¹ • y‖ ≤ 1 / 8 := by
    rw [hnorm, div_le_iff₀ hL]
    linarith
  have hb : hexBump (S.r_j j) ((S.L j : ℝ)⁻¹ • y) = radialMatVec y := by
    rw [(hexBump_props hr.1 hr.2).2.2.2.2.2.1 _ (by linarith),
      (zetaBump_props hr.1 hr.2).2.2.2.2 _ h₁ h₂, one_smul,
      radial_scale _ (inv_ne_zero hL.ne')]
  rw [dyadic_localization S η j y hloc]
  have he := trunc_succ η S.r_j (fun j => (S.L j : ℝ)) (j - 1) y
  rw [Nat.sub_add_cancel hj] at he
  rw [he, hb]

private lemma scaled_hex_covering {L : ℝ} (hL : 0 < L) (y : Euc 2) :
    ∃ a b : ℤ, ‖y - L • hexLatticeVec a b‖ ≤ L := by
  obtain ⟨a, b, hab⟩ := hexLattice_covering (L⁻¹ • y)
  have hs : 1 ≤ Real.sqrt 3 := by
    nlinarith [sqrt_three_sq, sqrt_three_pos]
  have hbound : ‖L⁻¹ • y - hexLatticeVec a b‖ ≤ 1 :=
    hab.trans ((div_le_iff₀ sqrt_three_pos).mpr (by simpa))
  refine ⟨a, b, ?_⟩
  have he : y - L • hexLatticeVec a b = L • (L⁻¹ • y - hexLatticeVec a b) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hL]
  exact mul_le_of_le_one_right hL.le hbound

private lemma matLinf_nonneg (F : Euc 2 → Mat 2) : 0 ≤ matLinfNorm F := by
  unfold matLinfNorm
  apply Real.sSup_nonneg
  rintro t ⟨y, rfl⟩
  exact matOpNorm_nonneg _

private lemma bohr_of_approx {A P : Euc 2 → Mat 2} {L R e : ℝ}
    (hL : 0 < L) (hLR : L ≤ R)
    (hp : IsHexPeriodic L P)
    (he : ∀ y, matOpNorm (A y - P y) ≤ e) :
    bohrModulus A R ≤ 2 * e := by
  unfold bohrModulus
  apply csSup_le (Set.range_nonempty _)
  rintro t ⟨y, rfl⟩
  obtain ⟨a, b, hab⟩ := scaled_hex_covering hL y
  let z := y - L • hexLatticeVec a b
  have hz : ‖z‖ ≤ R := hab.trans hLR
  have hperiod (x : Euc 2) : P (x + y) = P (x + z) := by
    have heq : x + y = x + z + L • hexLatticeVec a b := by
      unfold z
      abel
    rw [heq, hp]
  have hdiff (x : Euc 2) : matOpNorm (A (x + y) - A (x + z)) ≤ 2 * e := by
    have heq : A (x + y) - A (x + z) =
        (A (x + y) - P (x + y)) - (A (x + z) - P (x + z)) := by
      rw [hperiod]
      abel
    rw [heq]
    exact (matOpNorm_sub_le _ _).trans (by linarith [he (x + y), he (x + z)])
  have hlinf : matLinfNorm (fun x => A (x + y) - A (x + z)) ≤ 2 * e := by
    apply csSup_le (Set.range_nonempty _)
    rintro t ⟨x, rfl⟩
    exact hdiff x
  let s : Set ℝ := {t : ℝ | ∃ u : Euc 2, ‖u‖ ≤ R ∧
    t = matLinfNorm (fun x => A (x + y) - A (x + u))}
  have hb : BddBelow s := by
    refine ⟨0, ?_⟩
    rintro t ⟨u, hu, rfl⟩
    exact matLinf_nonneg _
  have hz' : matLinfNorm (fun x => A (x + y) - A (x + z)) ∈ s :=
    ⟨z, hz, rfl⟩
  exact (csInf_le hb hz').trans hlinf

private lemma dyadic_find_period {w : ℝ → ℝ} {K₀ : ℕ} (S : DyadicScales w K₀)
    (R : ℝ) (hR : 1 ≤ R) :
    ∃ J : ℕ, (S.L J : ℝ) ≤ R ∧ R < (S.L (J + 1) : ℝ) := by
  have hex : ∃ j : ℕ, R < (S.L j : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt R
    have h : (n : ℝ) ≤ (S.L n : ℝ) := by
      exact_mod_cast (dyadic_L_strict S).id_le n
    exact ⟨n, hn.trans_le h⟩
  let n := Nat.find hex
  have hn : R < (S.L n : ℝ) := Nat.find_spec hex
  have hn₀ : n ≠ 0 := by
    intro h
    rw [h, S.hL0, Nat.cast_one] at hn
    linarith
  refine ⟨n - 1, ?_, ?_⟩
  · apply le_of_not_gt
    exact Nat.find_min hex (show n - 1 < n by omega)
  · rw [Nat.sub_add_cancel (show 1 ≤ n by omega)]
    exact hn

private lemma dyadic_bohr {w : ℝ → ℝ} (hw : AntitoneOn w (Set.Ici 1))
    {K₀ : ℕ} (S : DyadicScales w K₀) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4)
    (R : ℝ) (hR : 1 ≤ R) :
    bohrModulus
      (limitPeriodicField (fun j => c * (2 : ℝ) ^ (-(S.k j : ℤ)))
        S.r_j (fun j => (S.L j : ℝ))) R ≤ w R := by
  let η := fun j => c * (2 : ℝ) ^ (-(S.k j : ℤ))
  let Lr := fun j => (S.L j : ℝ)
  have hη (j : ℕ) (_ : 1 ≤ j) : 0 < η j := by
    unfold η
    positivity
  have hs : Summable (mediaWeight η) := dyadic_weight_summable S c
  obtain ⟨J, hJ, hJ'⟩ := dyadic_find_period S R hR
  have hp : IsHexPeriodic (Lr J) (limitPeriodicTrunc η S.r_j Lr J) :=
    trunc_periodic (dyadic_r_range S) S.hL_pos S.hL_dvd J
  have htail (y : Euc 2) :
      matOpNorm (limitPeriodicField η S.r_j Lr y -
        limitPeriodicTrunc η S.r_j Lr J y) ≤
        2 * c * (2 : ℝ) ^ (-(S.k (J + 1) : ℤ)) :=
    (field_tail_op hη hs (dyadic_r_range S) J y).trans (dyadic_tail_bound S hc J)
  refine (bohr_of_approx (dyadic_L_pos S J) hJ hp htail).trans ?_
  have hw' := hw (show R ∈ Set.Ici 1 from hR)
    (show (S.L (J + 1) : ℝ) ∈ Set.Ici 1 from hR.trans hJ'.le) hJ'.le
  refine le_trans ?_ ((S.hL_w (J + 1) (by omega)).trans hw')
  have hpos : 0 < (2 : ℝ) ^ (-(S.k (J + 1) : ℤ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hc' hpos.le]

/-- **Lemma 2.2 (`lem:A-props`)** specialized to `DyadicScales w K₀`: includes Bohr modulus
bound `ρ_A(R) ≤ w(R)` for all `R ≥ 1` and exact support localization on `B_{r_{J+1} L_{J+1}}`
and on every annulus `A_j = {R_j^- ≤ |y| ≤ R_j^+}`. -/
theorem dyadic_limitPeriodic_props
    {w : ℝ → ℝ} (hw_anti : AntitoneOn w (Set.Ici 1))
    {K₀ : ℕ} (S : DyadicScales w K₀)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    let c₀ : ℝ := min (1 / 4 : ℝ) (δ / 4)
    let η : ℕ → ℝ := fun j => c₀ * (2 : ℝ) ^ (-(S.k j : ℤ))
    let Lr : ℕ → ℝ := fun j => (S.L j : ℝ)
    let A_J := limitPeriodicTrunc η S.r_j Lr
    let A := limitPeriodicField η S.r_j Lr
    (∀ J : ℕ, IsSmoothMat (A_J J) ∧ (∀ y, (A_J J y).IsSymm) ∧
      IsHexPeriodic (Lr J) (A_J J) ∧ IsD6Invariant (A_J J) ∧
      (∀ y, matOpNorm (A_J J y - 1) ≤ δ / 8) ∧ IsSymmElliptic (A_J J) (1 - δ) (1 + δ)) ∧
    IsSmoothMat A ∧ IsCmLimitPeriodic A ∧ IsD6Invariant A ∧
    (∀ y, matOpNorm (A y - 1) ≤ δ / 8) ∧ IsSymmElliptic A (1 - δ) (1 + δ) ∧
    (∀ R : ℝ, 1 ≤ R → bohrModulus A R ≤ w R) ∧
    (∀ J : ℕ, ∀ y : Euc 2, ‖y‖ < S.r_j (J + 1) * Lr (J + 1) → A y = A_J J y) ∧
    (∀ j : ℕ, 1 ≤ j → ∀ y : Euc 2, y ∈ closedAnnulus (S.R_minus j) (S.R_plus j) →
      A y = A_J (j - 1) y + η j • radialMatVec y) := by
  let c₀ : ℝ := min (1 / 4 : ℝ) (δ / 4)
  let η : ℕ → ℝ := fun j => c₀ * (2 : ℝ) ^ (-(S.k j : ℤ))
  have hc : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hc₁ : c₀ ≤ 1 / 4 := min_le_left _ _
  have hc₂ : c₀ ≤ δ / 4 := min_le_right _ _
  have hη (j : ℕ) (_ : 1 ≤ j) : 0 < η j := by
    unfold η
    positivity
  have hs : Summable (fun j : ℕ => if 1 ≤ j then η j else 0) :=
    dyadic_weight_summable S c₀
  have hsmall : (∑' j : ℕ, if 1 ≤ j then η j else 0) ≤ δ / 8 :=
    dyadic_weight_small S hc hc₂
  have hg : ∀ m : ℕ, 1 ≤ m →
      Summable (fun j : ℕ => if 1 ≤ j then
        η j * (S.r_j j * (S.L j : ℝ)) ^ (-(m : ℤ)) else 0) :=
    fun m _ => dyadic_growth_summable S hc m
  obtain ⟨ht, hsm, hcm, hd, hop, hel⟩ :=
    limitPeriodicField_general_props hδ0 hδ1 hη hs hsmall
      (dyadic_r_range S) S.hL0 S.hL_pos S.hL_dvd hg
  exact ⟨ht, hsm, hcm, hd, hop, hel, dyadic_bohr hw_anti S hc hc₁,
    dyadic_localization S η, dyadic_annulus S η⟩

end AlmostPeriodicLipschitzFailure
