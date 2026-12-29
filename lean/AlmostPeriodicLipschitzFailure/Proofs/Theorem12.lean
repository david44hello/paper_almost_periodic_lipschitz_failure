module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import AlmostPeriodicLipschitzFailure.Defs.Basic
public import AlmostPeriodicLipschitzFailure.Proofs.HexMedia
public import AlmostPeriodicLipschitzFailure.Proofs.IBPAndPoincare
public import AlmostPeriodicLipschitzFailure.Proofs.MaxPrinciple
public import AlmostPeriodicLipschitzFailure.Proofs.DirectSumLift
public import AlmostPeriodicLipschitzFailure.Proofs.SingleScale
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Order.Filter.AtTopBot.Field

@[expose] public section

open scoped ContDiff RealInnerProductSpace Pointwise
open Filter MeasureTheory Set Topology

namespace AlmostPeriodicLipschitzFailure

/-!
# Proof of Theorem 1.2: Fixed Linear Dirichlet Datum Blow-Up for Smooth Limit-Periodic Media
-/

/-- Proposition 6.1 retaining `ContDiffOn ℝ ∞ v_hom (closedBall 0 1)` (exported directly by
`prop_single_scale`). -/
private theorem prop_single_scale_cont (hPDE : ClassicalEllipticPDE) :
    ∃ η_ss : ℝ, 0 < η_ss ∧ η_ss < 1 / 8 ∧
    ∀ (L₀ : ℝ), 1 ≤ L₀ →
    ∀ (A₀ : Euc 2 → Mat 2),
      IsSmoothMat A₀ → IsHexPeriodic L₀ A₀ → IsD6Invariant A₀ →
      (∀ z, (A₀ z).IsSymm) → (∀ z, matOpNorm (A₀ z - 1) ≤ 1 / 8) →
    ∀ (η r₀ : ℝ), 0 < η → η ≤ η_ss → 0 < r₀ → r₀ < (2 : ℝ) ^ (-(100 : ℤ)) →
      ∃ (α_pos : ℝ) (v_hom : Euc 2 → ℝ) (C' : ℝ),
        ContDiffOn ℝ ∞ v_hom (Metric.closedBall (0 : Euc 2) 1) ∧
        (1 / 2 : ℝ) * η ≤ 1 - α_pos ∧ 1 - α_pos ≤ 2 * η ∧ 0 < C' ∧
        (2 : ℝ) ^ (-(9 : ℤ)) * r₀ ^ α_pos ≤
          Real.sqrt ((volume (Metric.ball (0 : Euc 2) (32 * r₀))).toReal⁻¹ *
            (∫ x in Metric.ball (0 : Euc 2) (32 * r₀), (v_hom x) ^ 2)) ∧
        ∀ (R : ℝ), 4 * L₀ < R →
          let A_per : Euc 2 → Mat 2 :=
            fun x => A₀ (R • x) + η • (zetaBump r₀ (‖x‖ / 2) • radialMatVec x)
          ∀ (v_per : Euc 2 → ℝ),
            ContDiffOn ℝ ∞ v_per (Metric.closedBall (0 : Euc 2) 1) →
            IsClassicalEllipticSol A_per (Metric.ball (0 : Euc 2) 1) v_per →
            (∀ x ∈ Metric.sphere (0 : Euc 2) 1, v_per x = x 0) →
            ballL2Norm 1 (fun x => v_per x - v_hom x) ≤ C' * Real.sqrt (L₀ / R) :=
  prop_single_scale hPDE

/-! ### Step 1: Pre-fixed amplitude and inner-radius sequences -/

private noncomputable def thm12Eta (c₀ : ℝ) (k₀ : ℕ) (j : ℕ) : ℝ :=
  c₀ * (2 : ℝ) ^ (-((k₀ + j - 1 : ℕ) : ℤ))

private noncomputable def thm12Rad (k₀ : ℕ) (j : ℕ) : ℝ :=
  Real.exp (-((j : ℝ) * (2 : ℝ) ^ (k₀ + j)))

private lemma natCast_le_two_pow (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith

private lemma thm12Eta_props {δ η_ss : ℝ} (hδ0 : 0 < δ) (hη_ss : 0 < η_ss) :
    let c₀ : ℝ := min (1 / 4) (δ / 4)
    let k₀ : ℕ := max 20 (Nat.ceil (c₀ / η_ss) + 1)
    0 < c₀ ∧ 20 ≤ k₀ ∧
    (∀ j : ℕ, 1 ≤ j → 0 < thm12Eta c₀ k₀ j) ∧
    (∀ j : ℕ, 1 ≤ j → thm12Eta c₀ k₀ j ≤ η_ss) ∧
    Summable (fun j : ℕ => if 1 ≤ j then thm12Eta c₀ k₀ j else 0) ∧
    (∑' j : ℕ, if 1 ≤ j then thm12Eta c₀ k₀ j else 0) ≤ δ / 8 := by
  intro c₀ k₀
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by linarith)
  have hc₀_δ : c₀ ≤ δ / 4 := min_le_right _ _
  have hk₀_20 : 20 ≤ k₀ := le_max_left _ _
  have hk₀_ceil : Nat.ceil (c₀ / η_ss) + 1 ≤ k₀ := le_max_right _ _
  have hk₀_eta : c₀ * (2 : ℝ) ^ (-(k₀ : ℤ)) ≤ η_ss := by
    rw [zpow_neg, zpow_natCast]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k₀ := pow_pos (by norm_num) k₀
    have h1 : c₀ / η_ss ≤ (Nat.ceil (c₀ / η_ss) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (c₀ / η_ss) : ℝ) < (k₀ : ℝ) := by
      have hcast : ((Nat.ceil (c₀ / η_ss) + 1 : ℕ) : ℝ) ≤ (k₀ : ℝ) := by
        exact_mod_cast hk₀_ceil
      rw [Nat.cast_add, Nat.cast_one] at hcast
      linarith
    have h3 : c₀ / η_ss ≤ (2 : ℝ) ^ k₀ :=
      le_trans (le_of_lt (lt_of_le_of_lt h1 h2)) (natCast_le_two_pow k₀)
    have h4 : c₀ ≤ (2 : ℝ) ^ k₀ * η_ss := (div_le_iff₀ hη_ss).1 h3
    have h5 : c₀ / (2 : ℝ) ^ k₀ ≤ η_ss := (div_le_iff₀' hpow_pos).2 h4
    simpa only [div_eq_mul_inv] using h5
  have hη_pos : ∀ j : ℕ, 1 ≤ j → 0 < thm12Eta c₀ k₀ j := by
    intro j _
    exact mul_pos hc₀_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)
  have hη_le : ∀ j : ℕ, 1 ≤ j → thm12Eta c₀ k₀ j ≤ η_ss := by
    intro j hj
    have hexp : (-((k₀ + j - 1 : ℕ) : ℤ)) ≤ -(k₀ : ℤ) := by omega
    have hz : (2 : ℝ) ^ (-((k₀ + j - 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(k₀ : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
    exact le_trans (mul_le_mul_of_nonneg_left hz hc₀_pos.le) hk₀_eta
  let f : ℕ → ℝ := fun j => if 1 ≤ j then thm12Eta c₀ k₀ j else 0
  have hf_shift : (fun m : ℕ => f (m + 1)) =
      fun m : ℕ => (c₀ * (2 : ℝ) ^ (-(k₀ : ℤ))) * ((1 / 2 : ℝ) ^ m) := by
    funext m
    have hm1 : 1 ≤ m + 1 := by omega
    have hsub : k₀ + (m + 1) - 1 = k₀ + m := by omega
    simp only [f, hm1, ↓reduceIte, thm12Eta, hsub]
    rw [zpow_neg, zpow_natCast, pow_add, mul_inv, zpow_neg, zpow_natCast, one_div, inv_pow,
      mul_assoc]
  have h_hasSum_shift : HasSum (fun m : ℕ => f (m + 1)) ((c₀ * (2 : ℝ) ^ (-(k₀ : ℤ))) * 2) := by
    rw [hf_shift]
    exact hasSum_geometric_two.mul_left (c₀ * (2 : ℝ) ^ (-(k₀ : ℤ)))
  have h_hasSum : HasSum f ((c₀ * (2 : ℝ) ^ (-(k₀ : ℤ))) * 2) := by
    have h0 : ∑ i ∈ Finset.range 1, f i = 0 := by simp [f]
    have h' := (hasSum_nat_add_iff (f := f) 1).1 h_hasSum_shift
    rwa [h0, add_zero] at h'
  have hf_small : (∑' j : ℕ, f j) ≤ δ / 8 := by
    rw [h_hasSum.tsum_eq]
    have hz2 : (2 : ℝ) ^ (-(k₀ : ℤ)) ≤ (2 : ℝ) ^ (-(2 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hz4 : (2 : ℝ) ^ (-(2 : ℤ)) = 1 / 4 := by norm_num
    rw [hz4] at hz2
    nlinarith
  exact ⟨hc₀_pos, hk₀_20, hη_pos, hη_le, h_hasSum.summable, hf_small⟩

private lemma thm12Rad_props {k₀ : ℕ} (hk₀ : 20 ≤ k₀) :
    (∀ j : ℕ, 1 ≤ j → 0 < thm12Rad k₀ j ∧ thm12Rad k₀ j < (2 : ℝ) ^ (-(100 : ℤ))) ∧
    (∀ j : ℕ, 1 ≤ j → thm12Rad k₀ j < 1 / 16) ∧
    (∀ j : ℕ, 1 ≤ j → 32 * thm12Rad k₀ j < 1 / 2) ∧
    Tendsto (thm12Rad k₀) atTop (𝓝 0) := by
  have hbounds : ∀ j : ℕ, 1 ≤ j → 0 < thm12Rad k₀ j ∧ thm12Rad k₀ j < (2 : ℝ) ^ (-(100 : ℤ)) := by
    intro j hj
    refine ⟨Real.exp_pos _, ?_⟩
    have h21 : (2 : ℝ) ^ (21 : ℕ) ≤ (2 : ℝ) ^ (k₀ + j) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hgt : (101 : ℝ) < (j : ℝ) * (2 : ℝ) ^ (k₀ + j) := by
      have hnum : (101 : ℝ) < (2 : ℝ) ^ (21 : ℕ) := by norm_num
      nlinarith
    have hexp_lt : thm12Rad k₀ j < Real.exp (-(101 : ℝ)) :=
      Real.exp_lt_exp.2 (by linarith)
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow_le : (2 : ℝ) ^ (101 : ℕ) ≤ Real.exp (101 : ℝ) := by
      have hp : (2 : ℝ) ^ (101 : ℕ) ≤ (Real.exp 1) ^ (101 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) h2_le_e 101
      have he : (Real.exp 1) ^ (101 : ℕ) = Real.exp (101 : ℝ) := by
        rw [← Real.exp_nat_mul]
        norm_num
      rwa [he] at hp
    have hinv_le : Real.exp (-(101 : ℝ)) ≤ ((2 : ℝ) ^ (101 : ℕ))⁻¹ := by
      rw [Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) (pow_pos (by norm_num) 101)).2 hpow_le
    have h100 : ((2 : ℝ) ^ (101 : ℕ))⁻¹ < (2 : ℝ) ^ (-(100 : ℤ)) := by norm_num
    exact lt_trans (lt_of_lt_of_le hexp_lt hinv_le) h100
  have hr16 : ∀ j : ℕ, 1 ≤ j → thm12Rad k₀ j < 1 / 16 := by
    intro j hj
    have hlt := (hbounds j hj).2
    have hnum : (2 : ℝ) ^ (-(100 : ℤ)) < 1 / 16 := by norm_num
    exact lt_trans hlt hnum
  have hr32 : ∀ j : ℕ, 1 ≤ j → 32 * thm12Rad k₀ j < 1 / 2 := by
    intro j hj
    have hlt := (hbounds j hj).2
    have hnum : (32 : ℝ) * (2 : ℝ) ^ (-(100 : ℤ)) < 1 / 2 := by norm_num
    have hmul : (32 : ℝ) * thm12Rad k₀ j < (32 : ℝ) * (2 : ℝ) ^ (-(100 : ℤ)) :=
      mul_lt_mul_of_pos_left hlt (by norm_num)
    exact lt_trans hmul hnum
  have htend : Tendsto (thm12Rad k₀) atTop (𝓝 0) := by
    have hle : ∀ j : ℕ, thm12Rad k₀ j ≤ ((j : ℝ) + 1)⁻¹ := by
      intro j
      let X : ℝ := (j : ℝ) * (2 : ℝ) ^ (k₀ + j)
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k₀ + j) :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hX_ge : (j : ℝ) ≤ X := by dsimp [X]; nlinarith
      have hexp_ge : (j : ℝ) + 1 ≤ Real.exp X := by
        linarith [Real.add_one_le_exp X]
      change Real.exp (-X) ≤ ((j : ℝ) + 1)⁻¹
      rw [Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos X) (by linarith)).2 hexp_ge
    have htop : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun j : ℕ => by linarith : ∀ j : ℕ, (j : ℝ) ≤ (j : ℝ) + 1)
        tendsto_natCast_atTop_atTop
    have hinv0 : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp htop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv0
      (fun j => (Real.exp_pos _).le) hle
  exact ⟨hbounds, hr16, hr32, htend⟩

private lemma volume_ball_euc2_toReal {ρ : ℝ} (hρ : 0 < ρ) :
    (volume (Metric.ball (0 : Euc 2) ρ)).toReal = ρ ^ 2 * Real.pi := by
  rw [EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hρ.le, ENNReal.toReal_ofReal Real.pi_nonneg]

/-! ### Step 2: Non-circular inductive construction of nested integer periods `L_j` -/

private def ValidPeriods (r : ℕ → ℝ) (f : ℕ → ℕ) : Prop :=
  f 0 = 1 ∧
  (∀ i : ℕ, 0 < f i) ∧
  (∀ i : ℕ, 1 ≤ i → f (i - 1) ∣ f i) ∧
  (∀ i : ℕ, 1 ≤ i → 1 ≤ r i * (f i : ℝ))

private noncomputable def basePeriods (r : ℕ → ℝ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => (Nat.ceil ((r (i + 1))⁻¹) + 1) * basePeriods r i

private lemma basePeriods_valid {r : ℕ → ℝ} (hr_pos : ∀ j : ℕ, 1 ≤ j → 0 < r j) :
    ValidPeriods r (basePeriods r) := by
  have hpos : ∀ i : ℕ, 0 < basePeriods r i := by
    intro i
    induction i with
    | zero => exact Nat.zero_lt_one
    | succ k ih => exact Nat.mul_pos (Nat.succ_pos _) ih
  refine ⟨rfl, hpos, ?_, ?_⟩
  · intro i hi
    rcases i with _ | k
    · omega
    · exact dvd_mul_left (basePeriods r k) _
  · intro i hi
    rcases i with _ | k
    · omega
    · have hrk : 0 < r (k + 1) := hr_pos (k + 1) (by omega)
      have hbk : (1 : ℝ) ≤ (basePeriods r k : ℝ) := by exact_mod_cast hpos k
      have hceil : (r (k + 1))⁻¹ ≤ ((Nat.ceil ((r (k + 1))⁻¹) + 1 : ℕ) : ℝ) := by
        have hc : (r (k + 1))⁻¹ ≤ (Nat.ceil ((r (k + 1))⁻¹) : ℝ) := Nat.le_ceil _
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      have hmul1 : (1 : ℝ) ≤ r (k + 1) * ((Nat.ceil ((r (k + 1))⁻¹) + 1 : ℕ) : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hceil hrk.le
        rwa [mul_inv_cancel₀ hrk.ne'] at hm
      simp only [basePeriods, Nat.cast_mul]
      nlinarith

private def scaleTail (J M : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i ≤ J then f i else M * f i

private lemma scaleTail_valid {r : ℕ → ℝ} (hr_pos : ∀ j : ℕ, 1 ≤ j → 0 < r j)
    {J M : ℕ} (hM : 1 ≤ M) {f : ℕ → ℕ} (hf : ValidPeriods r f) :
    ValidPeriods r (scaleTail J M f) := by
  refine ⟨by simp [scaleTail, hf.1], ?_, ?_, ?_⟩
  · intro i
    by_cases h : i ≤ J
    · simp [scaleTail, h, hf.2.1 i]
    · simp only [scaleTail, h, ↓reduceIte]
      exact Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hM) (hf.2.1 i)
  · intro i hi
    by_cases h1 : i ≤ J
    · have h0 : i - 1 ≤ J := by omega
      simp only [scaleTail, h1, h0, ↓reduceIte]
      exact hf.2.2.1 i hi
    · by_cases h0 : i - 1 ≤ J
      · simp only [scaleTail, h1, h0, ↓reduceIte]
        exact dvd_trans (hf.2.2.1 i hi) (dvd_mul_left (f i) M)
      · simp only [scaleTail, h1, h0, ↓reduceIte]
        exact mul_dvd_mul_left M (hf.2.2.1 i hi)
  · intro i hi
    have hle : f i ≤ scaleTail J M f i := by
      by_cases h : i ≤ J
      · simp [scaleTail, h]
      · simp only [scaleTail, h, ↓reduceIte]
        exact Nat.le_mul_of_pos_left (f i) (by omega)
    have hle_r : (f i : ℝ) ≤ (scaleTail J M f i : ℝ) := by exact_mod_cast hle
    have hri : 0 < r i := hr_pos i hi
    exact le_trans (hf.2.2.2 i hi) (mul_le_mul_of_nonneg_left hle_r hri.le)

private lemma validPeriods_field_props
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {η r : ℕ → ℝ} {f : ℕ → ℕ}
    (hη_pos : ∀ j : ℕ, 1 ≤ j → 0 < η j)
    (hη_sum : Summable (fun j : ℕ => if 1 ≤ j then η j else 0))
    (hη_small : (∑' j : ℕ, if 1 ≤ j then η j else 0) ≤ δ / 8)
    (hr_pos : ∀ j : ℕ, 1 ≤ j → 0 < r j)
    (hr16 : ∀ j : ℕ, 1 ≤ j → r j < 1 / 16)
    (hf : ValidPeriods r f) :
    let Lr : ℕ → ℝ := fun j => (f j : ℝ)
    let A_J := limitPeriodicTrunc η r Lr
    let A := limitPeriodicField η r Lr
    (∀ J : ℕ, IsSmoothMat (A_J J) ∧ (∀ y, (A_J J y).IsSymm) ∧
      IsHexPeriodic (Lr J) (A_J J) ∧ IsD6Invariant (A_J J) ∧
      (∀ y, matOpNorm (A_J J y - 1) ≤ δ / 8) ∧ IsSymmElliptic (A_J J) (1 - δ) (1 + δ)) ∧
    IsSmoothMat A ∧ IsCmLimitPeriodic A ∧ IsD6Invariant A ∧
    (∀ y, matOpNorm (A y - 1) ≤ δ / 8) ∧ IsSymmElliptic A (1 - δ) (1 + δ) := by
  refine limitPeriodicField_general_props hδ0 hδ1 hη_pos hη_sum hη_small
    (fun j hj => ⟨hr_pos j hj, hr16 j hj⟩) hf.1 hf.2.1 hf.2.2.1 ?_
  intro m hm
  refine Summable.of_nonneg_of_le ?_ ?_ hη_sum
  · intro j
    by_cases hj : 1 ≤ j
    · simp only [hj, ↓reduceIte]
      have hrL : 0 < r j * (f j : ℝ) := lt_of_lt_of_le zero_lt_one (hf.2.2.2 j hj)
      exact mul_nonneg (hη_pos j hj).le (zpow_pos hrL _).le
    · simp [hj]
  · intro j
    by_cases hj : 1 ≤ j
    · simp only [hj, ↓reduceIte]
      have hrL1 : 1 ≤ r j * (f j : ℝ) := hf.2.2.2 j hj
      have hz : (r j * (f j : ℝ)) ^ (-(m : ℤ)) ≤ 1 := by
        have h1 := zpow_le_zpow_right₀ hrL1 (show (-(m : ℤ)) ≤ 0 by omega)
        rwa [zpow_zero] at h1
      nlinarith [hη_pos j hj]
    · simp [hj]

private lemma limitPeriodicTrunc_congr_prefix (η r L₁ L₂ : ℕ → ℝ) (J : ℕ)
    (h : ∀ i : ℕ, i ≤ J → L₁ i = L₂ i) :
    limitPeriodicTrunc η r L₁ J = limitPeriodicTrunc η r L₂ J := by
  funext y
  unfold limitPeriodicTrunc
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_Icc.1 hi).2]

private def PeriodStepProp (η r : ℕ → ℝ) (J : ℕ) (f : ℕ → ℕ) : Prop :=
  max (2 * (f J : ℝ)) ((2 : ℝ) ^ (J + 1)) < r (J + 1) * (f (J + 1) : ℝ) ∧
  8 * (f J : ℝ) < (f (J + 1) : ℝ) ∧
  ∃ (α_pos : ℝ) (v_hom : Euc 2 → ℝ),
    ContDiffOn ℝ ∞ v_hom (Metric.closedBall (0 : Euc 2) 1) ∧
    (1 / 2 : ℝ) * η (J + 1) ≤ 1 - α_pos ∧
    (2 : ℝ) ^ (-(9 : ℤ)) * (r (J + 1)) ^ α_pos ≤
      Real.sqrt ((volume (Metric.ball (0 : Euc 2) (32 * r (J + 1)))).toReal⁻¹ *
        (∫ x in Metric.ball (0 : Euc 2) (32 * r (J + 1)), (v_hom x) ^ 2)) ∧
    ∀ (v_per : Euc 2 → ℝ),
      ContDiffOn ℝ ∞ v_per (Metric.closedBall (0 : Euc 2) 1) →
      IsClassicalEllipticSol
        (fun x => limitPeriodicTrunc η r (fun i => (f i : ℝ)) J (((f (J + 1) : ℝ) / 2) • x) +
          η (J + 1) • (zetaBump (r (J + 1)) (‖x‖ / 2) • radialMatVec x))
        (Metric.ball (0 : Euc 2) 1) v_per →
      (∀ x ∈ Metric.sphere (0 : Euc 2) 1, v_per x = x 0) →
      ballL2Norm 1 (fun x => v_per x - v_hom x) ≤
        (2 : ℝ) ^ (-(10 : ℤ)) *
          Real.sqrt (volume (Metric.ball (0 : Euc 2) (32 * r (J + 1)))).toReal *
          (r (J + 1)) ^ 2

private lemma exists_next_periods
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {η_ss : ℝ}
    (h_ss : ∀ (L₀ : ℝ), 1 ≤ L₀ →
      ∀ (A₀ : Euc 2 → Mat 2),
        IsSmoothMat A₀ → IsHexPeriodic L₀ A₀ → IsD6Invariant A₀ →
        (∀ z, (A₀ z).IsSymm) → (∀ z, matOpNorm (A₀ z - 1) ≤ 1 / 8) →
      ∀ (η_v r₀ : ℝ), 0 < η_v → η_v ≤ η_ss → 0 < r₀ → r₀ < (2 : ℝ) ^ (-(100 : ℤ)) →
        ∃ (α_pos : ℝ) (v_hom : Euc 2 → ℝ) (C' : ℝ),
          ContDiffOn ℝ ∞ v_hom (Metric.closedBall (0 : Euc 2) 1) ∧
          (1 / 2 : ℝ) * η_v ≤ 1 - α_pos ∧ 1 - α_pos ≤ 2 * η_v ∧ 0 < C' ∧
          (2 : ℝ) ^ (-(9 : ℤ)) * r₀ ^ α_pos ≤
            Real.sqrt ((volume (Metric.ball (0 : Euc 2) (32 * r₀))).toReal⁻¹ *
              (∫ x in Metric.ball (0 : Euc 2) (32 * r₀), (v_hom x) ^ 2)) ∧
          ∀ (R : ℝ), 4 * L₀ < R →
            let A_per : Euc 2 → Mat 2 :=
              fun x => A₀ (R • x) + η_v • (zetaBump r₀ (‖x‖ / 2) • radialMatVec x)
            ∀ (v_per : Euc 2 → ℝ),
              ContDiffOn ℝ ∞ v_per (Metric.closedBall (0 : Euc 2) 1) →
              IsClassicalEllipticSol A_per (Metric.ball (0 : Euc 2) 1) v_per →
              (∀ x ∈ Metric.sphere (0 : Euc 2) 1, v_per x = x 0) →
              ballL2Norm 1 (fun x => v_per x - v_hom x) ≤ C' * Real.sqrt (L₀ / R))
    {η r : ℕ → ℝ}
    (hη_pos : ∀ j : ℕ, 1 ≤ j → 0 < η j)
    (hη_le : ∀ j : ℕ, 1 ≤ j → η j ≤ η_ss)
    (hη_sum : Summable (fun j : ℕ => if 1 ≤ j then η j else 0))
    (hη_small : (∑' j : ℕ, if 1 ≤ j then η j else 0) ≤ δ / 8)
    (hr_bounds : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < (2 : ℝ) ^ (-(100 : ℤ)))
    (hr16 : ∀ j : ℕ, 1 ≤ j → r j < 1 / 16)
    (J : ℕ) (f : ℕ → ℕ) (hf : ValidPeriods r f) :
    ∃ f' : ℕ → ℕ, ValidPeriods r f' ∧ (∀ i : ℕ, i ≤ J → f' i = f i) ∧
      PeriodStepProp η r J f' := by
  have hr_pos : ∀ j : ℕ, 1 ≤ j → 0 < r j := fun j hj => (hr_bounds j hj).1
  have hAJ := (validPeriods_field_props hδ0 hδ1 hη_pos hη_sum hη_small hr_pos hr16 hf).1 J
  let L₀ : ℝ := (f J : ℝ)
  have hL₀1 : 1 ≤ L₀ := by dsimp [L₀]; exact_mod_cast Nat.succ_le_of_lt (hf.2.1 J)
  let A₀ : Euc 2 → Mat 2 := limitPeriodicTrunc η r (fun i => (f i : ℝ)) J
  have hA₀_op : ∀ z : Euc 2, matOpNorm (A₀ z - 1) ≤ 1 / 8 := by
    intro z
    have hd : matOpNorm (A₀ z - 1) ≤ δ / 8 := hAJ.2.2.2.2.1 z
    linarith
  have hj1 : 1 ≤ J + 1 := by omega
  obtain ⟨α_pos, v_hom, C', hv_hom_c, hα1, _, hC'_pos, h_low, h_err⟩ :=
    h_ss L₀ hL₀1 A₀ hAJ.1 hAJ.2.2.1 hAJ.2.2.2.1 hAJ.2.1 hA₀_op
      (η (J + 1)) (r (J + 1)) (hη_pos (J + 1) hj1) (hη_le (J + 1) hj1)
      (hr_bounds (J + 1) hj1).1 (hr_bounds (J + 1) hj1).2
  let r₁ : ℝ := r (J + 1)
  have hr₁_pos : 0 < r₁ := (hr_bounds (J + 1) hj1).1
  let B : ℝ := (f (J + 1) : ℝ)
  have hB_pos : 0 < B := by dsimp [B]; exact_mod_cast hf.2.1 (J + 1)
  let target : ℝ :=
    (2 : ℝ) ^ (-(10 : ℤ)) *
      Real.sqrt (volume (Metric.ball (0 : Euc 2) (32 * r₁))).toReal * r₁ ^ 2
  have hvol_pos : 0 < (volume (Metric.ball (0 : Euc 2) (32 * r₁))).toReal := by
    rw [volume_ball_euc2_toReal (by linarith : 0 < 32 * r₁)]
    exact mul_pos (sq_pos_of_pos (by linarith)) Real.pi_pos
  have htarget_pos : 0 < target :=
    mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hvol_pos)) (sq_pos_of_pos hr₁_pos)
  let T₁ : ℝ := max (2 * L₀) ((2 : ℝ) ^ (J + 1)) / (r₁ * B)
  let T₂ : ℝ := 8 * L₀ / B
  let T₃ : ℝ := (2 * L₀ * C' ^ 2) / (target ^ 2 * B)
  let M : ℕ := Nat.ceil (max T₁ (max T₂ T₃)) + 1
  have hM1 : 1 ≤ M := by omega
  have hM_gt : max T₁ (max T₂ T₃) < (M : ℝ) := by
    have hceil : max T₁ (max T₂ T₃) ≤ (Nat.ceil (max T₁ (max T₂ T₃)) : ℝ) := Nat.le_ceil _
    change max T₁ (max T₂ T₃) < ((Nat.ceil (max T₁ (max T₂ T₃)) + 1 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hT₁ : T₁ < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
  have hT₂ : T₂ < (M : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hM_gt
  have hT₃ : T₃ < (M : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hM_gt
  let f' : ℕ → ℕ := scaleTail J M f
  have hf'_valid : ValidPeriods r f' := scaleTail_valid hr_pos hM1 hf
  have hf'_pref : ∀ i : ℕ, i ≤ J → f' i = f i := by
    intro i hi
    simp [f', scaleTail, hi]
  have hf'_J : (f' J : ℝ) = L₀ := by simp [hf'_pref J le_rfl, L₀]
  have hf'_succ : (f' (J + 1) : ℝ) = (M : ℝ) * B := by
    have hnot : ¬ (J + 1 ≤ J) := by omega
    simp [f', scaleTail, hnot, B, Nat.cast_mul]
  have hLnew_pos : 0 < (M : ℝ) * B := mul_pos (by exact_mod_cast hM1) hB_pos
  have hbnd1 : max (2 * L₀) ((2 : ℝ) ^ (J + 1)) < r₁ * ((M : ℝ) * B) := by
    have hden : 0 < r₁ * B := mul_pos hr₁_pos hB_pos
    have hm := mul_lt_mul_of_pos_right hT₁ hden
    rw [div_mul_cancel₀ _ hden.ne'] at hm
    linarith
  have hbnd2 : 8 * L₀ < (M : ℝ) * B := by
    have hm := mul_lt_mul_of_pos_right hT₂ hB_pos
    rw [div_mul_cancel₀ _ hB_pos.ne'] at hm
    exact hm
  have hbnd3 : C' * Real.sqrt (L₀ / (((M : ℝ) * B) / 2)) ≤ target := by
    have hden : 0 < target ^ 2 * B := mul_pos (sq_pos_of_pos htarget_pos) hB_pos
    have hm := mul_lt_mul_of_pos_right hT₃ hden
    rw [div_mul_cancel₀ _ hden.ne'] at hm
    have hquot : L₀ / (((M : ℝ) * B) / 2) ≤ (target / C') ^ 2 := by
      have hpos_prod : 0 < ((M : ℝ) * B) * C' ^ 2 :=
        mul_pos hLnew_pos (sq_pos_of_pos hC'_pos)
      have hprod : (L₀ / (((M : ℝ) * B) / 2)) * (((M : ℝ) * B) * C' ^ 2) ≤
          ((target / C') ^ 2) * (((M : ℝ) * B) * C' ^ 2) := by
        have heq1 : (L₀ / (((M : ℝ) * B) / 2)) * (((M : ℝ) * B) * C' ^ 2) =
            2 * L₀ * C' ^ 2 := by
          field_simp [hLnew_pos.ne']
        have heq2 : ((target / C') ^ 2) * (((M : ℝ) * B) * C' ^ 2) =
            (M : ℝ) * (target ^ 2 * B) := by
          field_simp [hC'_pos.ne']
        linarith
      exact le_of_mul_le_mul_right hprod hpos_prod
    have hsq : Real.sqrt (L₀ / (((M : ℝ) * B) / 2)) ≤ target / C' := by
      have hs := Real.sqrt_le_sqrt hquot
      rwa [Real.sqrt_sq (div_pos htarget_pos hC'_pos).le] at hs
    have hcm := mul_le_mul_of_nonneg_left hsq hC'_pos.le
    rwa [mul_div_cancel₀ target hC'_pos.ne'] at hcm
  have htrunc_eq : limitPeriodicTrunc η r (fun i => (f' i : ℝ)) J = A₀ :=
    limitPeriodicTrunc_congr_prefix η r _ _ J (fun i hi => by simp [hf'_pref i hi])
  refine ⟨f', hf'_valid, hf'_pref, ?_⟩
  refine ⟨by simpa only [hf'_J, hf'_succ, r₁] using hbnd1,
    by simpa only [hf'_J, hf'_succ] using hbnd2, α_pos, v_hom, hv_hom_c, hα1, h_low, ?_⟩
  intro v_per hv_per_c hv_per_sol hv_per_bdry
  rw [htrunc_eq, hf'_succ] at hv_per_sol
  have h4 : 4 * L₀ < ((M : ℝ) * B) / 2 := by linarith
  exact le_trans (h_err (((M : ℝ) * B) / 2) h4 v_per hv_per_c hv_per_sol hv_per_bdry) hbnd3

private lemma exists_thm12_periods
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {η_ss : ℝ}
    (h_ss : ∀ (L₀ : ℝ), 1 ≤ L₀ →
      ∀ (A₀ : Euc 2 → Mat 2),
        IsSmoothMat A₀ → IsHexPeriodic L₀ A₀ → IsD6Invariant A₀ →
        (∀ z, (A₀ z).IsSymm) → (∀ z, matOpNorm (A₀ z - 1) ≤ 1 / 8) →
      ∀ (η_v r₀ : ℝ), 0 < η_v → η_v ≤ η_ss → 0 < r₀ → r₀ < (2 : ℝ) ^ (-(100 : ℤ)) →
        ∃ (α_pos : ℝ) (v_hom : Euc 2 → ℝ) (C' : ℝ),
          ContDiffOn ℝ ∞ v_hom (Metric.closedBall (0 : Euc 2) 1) ∧
          (1 / 2 : ℝ) * η_v ≤ 1 - α_pos ∧ 1 - α_pos ≤ 2 * η_v ∧ 0 < C' ∧
          (2 : ℝ) ^ (-(9 : ℤ)) * r₀ ^ α_pos ≤
            Real.sqrt ((volume (Metric.ball (0 : Euc 2) (32 * r₀))).toReal⁻¹ *
              (∫ x in Metric.ball (0 : Euc 2) (32 * r₀), (v_hom x) ^ 2)) ∧
          ∀ (R : ℝ), 4 * L₀ < R →
            let A_per : Euc 2 → Mat 2 :=
              fun x => A₀ (R • x) + η_v • (zetaBump r₀ (‖x‖ / 2) • radialMatVec x)
            ∀ (v_per : Euc 2 → ℝ),
              ContDiffOn ℝ ∞ v_per (Metric.closedBall (0 : Euc 2) 1) →
              IsClassicalEllipticSol A_per (Metric.ball (0 : Euc 2) 1) v_per →
              (∀ x ∈ Metric.sphere (0 : Euc 2) 1, v_per x = x 0) →
              ballL2Norm 1 (fun x => v_per x - v_hom x) ≤ C' * Real.sqrt (L₀ / R))
    {η r : ℕ → ℝ}
    (hη_pos : ∀ j : ℕ, 1 ≤ j → 0 < η j)
    (hη_le : ∀ j : ℕ, 1 ≤ j → η j ≤ η_ss)
    (hη_sum : Summable (fun j : ℕ => if 1 ≤ j then η j else 0))
    (hη_small : (∑' j : ℕ, if 1 ≤ j then η j else 0) ≤ δ / 8)
    (hr_bounds : ∀ j : ℕ, 1 ≤ j → 0 < r j ∧ r j < (2 : ℝ) ^ (-(100 : ℤ)))
    (hr16 : ∀ j : ℕ, 1 ≤ j → r j < 1 / 16) :
    ∃ L : ℕ → ℕ, ValidPeriods r L ∧ ∀ J : ℕ, PeriodStepProp η r J L := by
  have hr_pos : ∀ j : ℕ, 1 ≤ j → 0 < r j := fun j hj => (hr_bounds j hj).1
  have hnext := fun J (f : ℕ → ℕ) (hf : ValidPeriods r f) =>
    exists_next_periods hδ0 hδ1 h_ss hη_pos hη_le hη_sum hη_small hr_bounds hr16 J f hf
  let seqAt : ℕ → { f : ℕ → ℕ // ValidPeriods r f } :=
    Nat.rec ⟨basePeriods r, basePeriods_valid hr_pos⟩
      (fun J p => ⟨Classical.choose (hnext J p.1 p.2), (Classical.choose_spec (hnext J p.1 p.2)).1⟩)
  have hstep_pref : ∀ J i : ℕ, i ≤ J → (seqAt (J + 1)).1 i = (seqAt J).1 i :=
    fun J i hi => (Classical.choose_spec (hnext J (seqAt J).1 (seqAt J).2)).2.1 i hi
  have hstep_prop : ∀ J : ℕ, PeriodStepProp η r J (seqAt (J + 1)).1 :=
    fun J => (Classical.choose_spec (hnext J (seqAt J).1 (seqAt J).2)).2.2
  have hstab : ∀ K i : ℕ, i ≤ K → (seqAt K).1 i = (seqAt i).1 i := by
    intro K
    induction K with
    | zero =>
      intro i hi
      have h0 : i = 0 := by omega
      subst h0
      rfl
    | succ m ih =>
      intro i hi
      by_cases him : i ≤ m
      · rw [hstep_pref m i him, ih i him]
      · have heq : i = m + 1 := by omega
        subst heq
        rfl
  let L : ℕ → ℕ := fun i => (seqAt i).1 i
  have hL_eq : ∀ K i : ℕ, i ≤ K → L i = (seqAt K).1 i :=
    fun K i hi => (hstab K i hi).symm
  have hL_valid : ValidPeriods r L := by
    refine ⟨(seqAt 0).2.1, fun i => (seqAt i).2.2.1 i, ?_, fun i hi => (seqAt i).2.2.2.2 i hi⟩
    intro i hi
    rw [hL_eq i (i - 1) (by omega), hL_eq i i le_rfl]
    exact (seqAt i).2.2.2.1 i hi
  refine ⟨L, hL_valid, ?_⟩
  intro J
  have hp := hstep_prop J
  have hJ : L J = (seqAt (J + 1)).1 J := hL_eq (J + 1) J (by omega)
  have hJ1 : L (J + 1) = (seqAt (J + 1)).1 (J + 1) := hL_eq (J + 1) (J + 1) le_rfl
  have htr : limitPeriodicTrunc η r (fun i => (L i : ℝ)) J =
      limitPeriodicTrunc η r (fun i => ((seqAt (J + 1)).1 i : ℝ)) J :=
    limitPeriodicTrunc_congr_prefix η r _ _ J
      (fun i hi => by simp [hL_eq (J + 1) i (by omega)])
  unfold PeriodStepProp at hp ⊢
  rwa [hJ, hJ1, htr]

/-! ### Step 3: Support localization of `limitPeriodicField` on `closedBall 0 1` -/

private lemma radialMatVec_smul_pos {c : ℝ} (hc : 0 < c) (z : Euc 2) :
    radialMatVec (c • z) = radialMatVec z := by
  by_cases hz : z = 0
  · simp [hz, radialMatVec]
  · have hcz : c • z ≠ 0 := smul_ne_zero hc.ne' hz
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    have hnorm : ‖c • z‖ ^ 2 = c ^ 2 * ‖z‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow]
    have hz0 : (c • z) 0 = c * z 0 := by simp only [PiLp.smul_apply, smul_eq_mul]
    have hz1 : (c • z) 1 = c * z 1 := by simp only [PiLp.smul_apply, smul_eq_mul]
    have h00 : ((c • z) 0 ^ 2 - (c • z) 1 ^ 2) / ‖c • z‖ ^ 2 =
        (z 0 ^ 2 - z 1 ^ 2) / ‖z‖ ^ 2 := by
      rw [hz0, hz1, hnorm,
        show (c * z 0) ^ 2 - (c * z 1) ^ 2 = c ^ 2 * (z 0 ^ 2 - z 1 ^ 2) by ring,
        mul_div_mul_left _ _ hc2]
    have h01 : (2 * (c • z) 0 * (c • z) 1) / ‖c • z‖ ^ 2 =
        (2 * z 0 * z 1) / ‖z‖ ^ 2 := by
      rw [hz0, hz1, hnorm,
        show 2 * (c * z 0) * (c * z 1) = c ^ 2 * (2 * z 0 * z 1) by ring,
        mul_div_mul_left _ _ hc2]
    have h11 : ((c • z) 1 ^ 2 - (c • z) 0 ^ 2) / ‖c • z‖ ^ 2 =
        (z 1 ^ 2 - z 0 ^ 2) / ‖z‖ ^ 2 := by
      rw [hz0, hz1, hnorm,
        show (c * z 1) ^ 2 - (c * z 0) ^ 2 = c ^ 2 * (z 1 ^ 2 - z 0 ^ 2) by ring,
        mul_div_mul_left _ _ hc2]
    unfold radialMatVec
    rw [if_neg hcz, if_neg hz]
    dsimp only
    rw [h00, h01, h11]

private lemma periods_mono {L : ℕ → ℕ}
    (hstep : ∀ J : ℕ, (L J : ℝ) ≤ (L (J + 1) : ℝ)) :
    ∀ {a b : ℕ}, a ≤ b → (L a : ℝ) ≤ (L b : ℝ) := by
  intro a b hab
  induction b with
  | zero =>
    have h0 : a = 0 := by omega
    subst h0
    exact le_rfl
  | succ k ih =>
    by_cases hak : a ≤ k
    · exact le_trans (ih hak) (hstep k)
    · have heq : a = k + 1 := by omega
      subst heq
      exact le_rfl

private lemma limitPeriodicField_rescaled_unitBall
    {η r : ℕ → ℝ} {L : ℕ → ℕ}
    (hr_pos : ∀ j : ℕ, 1 ≤ j → 0 < r j)
    (hr16 : ∀ j : ℕ, 1 ≤ j → r j < 1 / 16)
    (hL_pos : ∀ j : ℕ, 0 < L j)
    (hL_grow : ∀ J : ℕ, 2 * (L J : ℝ) < r (J + 1) * (L (J + 1) : ℝ))
    (hL_step : ∀ J : ℕ, 8 * (L J : ℝ) < (L (J + 1) : ℝ))
    (J : ℕ) {x : Euc 2} (hx : x ∈ Metric.closedBall (0 : Euc 2) 1) :
    let Lr : ℕ → ℝ := fun i => (L i : ℝ)
    let R : ℝ := Lr (J + 1) / 2
    limitPeriodicField η r Lr (R • x) =
      limitPeriodicTrunc η r Lr J (R • x) +
        η (J + 1) • (zetaBump (r (J + 1)) (‖x‖ / 2) • radialMatVec x) := by
  intro Lr R
  have hx1 : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hLJ1_pos : 0 < Lr (J + 1) := by dsimp [Lr]; exact_mod_cast hL_pos (J + 1)
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hy_norm : ‖R • x‖ ≤ Lr (J + 1) / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
    dsimp [R]
    nlinarith
  have hmono : ∀ {a b : ℕ}, a ≤ b → Lr a ≤ Lr b :=
    periods_mono (fun k => by
      have hk : 0 < Lr k := by dsimp [Lr]; exact_mod_cast hL_pos k
      linarith [hL_step k])
  have htsum : (∑' l : ℕ, if 1 ≤ l then η l • hexBump (r l) ((Lr l)⁻¹ • (R • x)) else 0) =
      ∑ l ∈ Finset.Icc 1 (J + 1), η l • hexBump (r l) ((Lr l)⁻¹ • (R • x)) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 (J + 1))]
    · refine Finset.sum_congr rfl fun l hl => ?_
      rw [if_pos (Finset.mem_Icc.1 hl).1]
    · intro l hl
      rw [Finset.mem_Icc, not_and_or] at hl
      rcases hl with hl0 | hgt
      · simp [hl0]
      · rcases l with _ | m
        · omega
        · have hm_ge : J + 1 ≤ m := by omega
          have hm1 : 1 ≤ m + 1 := by omega
          have hLm_pos : 0 < Lr (m + 1) := by dsimp [Lr]; exact_mod_cast hL_pos (m + 1)
          have hLm : Lr (J + 1) ≤ Lr m := hmono hm_ge
          have hlt_rL : ‖R • x‖ < r (m + 1) * Lr (m + 1) := by
            linarith [hL_grow m]
          have hnorm_lt : ‖(Lr (m + 1))⁻¹ • (R • x)‖ < r (m + 1) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hLm_pos)]
            have hm' := mul_lt_mul_of_pos_left hlt_rL (inv_pos.2 hLm_pos)
            rwa [mul_comm (r (m + 1)), ← mul_assoc, inv_mul_cancel₀ hLm_pos.ne', one_mul] at hm'
          have hzero :=
            (hexBump_props (hr_pos (m + 1) hm1) (hr16 (m + 1) hm1)).2.2.2.2.2.2 _ hnorm_lt
          simp [hm1, hzero]
  have htrunc : limitPeriodicField η r Lr (R • x) = limitPeriodicTrunc η r Lr (J + 1) (R • x) := by
    unfold limitPeriodicField limitPeriodicTrunc
    rw [htsum]
  rw [htrunc]
  unfold limitPeriodicTrunc
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ J + 1), ← add_assoc]
  congr 2
  have hsmul : (Lr (J + 1))⁻¹ • (R • x) = (1 / 2 : ℝ) • x := by
    rw [smul_smul]
    congr 1
    dsimp [R]
    field_simp [hLJ1_pos.ne']
  rw [hsmul]
  have hhalf_norm : ‖(1 / 2 : ℝ) • x‖ = ‖x‖ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have hhalf_le : ‖(1 / 2 : ℝ) • x‖ ≤ 1 / 2 := by linarith
  have hj1 : 1 ≤ J + 1 := by omega
  rw [(hexBump_props (hr_pos (J + 1) hj1) (hr16 (J + 1) hj1)).2.2.2.2.2.1 _ hhalf_le,
    hhalf_norm, radialMatVec_smul_pos (by norm_num : (0 : ℝ) < 1 / 2) x]

/-! ### Step 4: Unit-disk Dirichlet solutions, maximum principle, energy, and blow-up -/

private lemma isClassicalEllipticSol_congr_open {d : ℕ}
    {A₁ A₂ : Euc d → Mat d} {U : Set (Euc d)} (hU : IsOpen U)
    (hA : ∀ x ∈ U, A₁ x = A₂ x) {u : Euc d → ℝ}
    (hu : IsClassicalEllipticSol A₁ U u) :
    IsClassicalEllipticSol A₂ U u := by
  refine ⟨hu.1, fun y hy => ?_⟩
  have hdiv : divVec (fluxVec A₂ u) y = divVec (fluxVec A₁ u) y := by
    unfold divVec
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq : (fun z : Euc d => fluxVec A₂ u z i) =ᶠ[𝓝 y] (fun z : Euc d => fluxVec A₁ u z i) :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => by
        simp only [fluxVec, hA z hz]
    rw [heq.fderiv_eq]
  rw [hdiv, hu.2 y hy]

private lemma rotPi3_sq :
    rotPi3 * rotPi3 = !![(-1 / 2 : ℝ), -(Real.sqrt 3 / 2); Real.sqrt 3 / 2, -1 / 2] := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)
  · simp [rotPi3, Matrix.mul_apply, Fin.sum_univ_two]; ring_nf; rw [h3]; norm_num
  · simp [rotPi3, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [rotPi3, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [rotPi3, Matrix.mul_apply, Fin.sum_univ_two]; ring_nf; rw [h3]; norm_num

private lemma isD6Matrix_neg_reflS : IsD6Matrix (-reflS) := by
  refine ⟨⟨3, by decide⟩, true, ?_⟩
  simp only [↓reduceIte]
  have hpow : rotPi3 ^ (3 : ℕ) = rotPi3 * (rotPi3 * rotPi3) := by
    rw [pow_succ, pow_succ, pow_one, mul_assoc]
  rw [hpow, rotPi3_sq]
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hcube : rotPi3 * !![(-1 / 2 : ℝ), -(Real.sqrt 3 / 2); Real.sqrt 3 / 2, -1 / 2] = -1 := by
    refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
      Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)
    · simp [rotPi3, Matrix.mul_apply, Fin.sum_univ_two]; ring_nf; rw [h3]; norm_num
    · simp [rotPi3, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [rotPi3, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [rotPi3, Matrix.mul_apply, Fin.sum_univ_two]; ring_nf; rw [h3]; norm_num
  rw [hcube, neg_one_mul]

private lemma rescaledMat_props
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {A₂ : Euc 2 → Mat 2}
    (hA₂_s : IsSmoothMat A₂) (hA₂_d6 : IsD6Invariant A₂)
    (hA₂_ell : IsSymmElliptic A₂ (1 - δ) (1 + δ))
    (R : ℝ) :
    let As : Euc 2 → Mat 2 := fun x => A₂ (R • x)
    IsSmoothMat As ∧
    IsSymmElliptic As (1 / 2) 2 ∧
    (∀ y : Euc 2,
      (-reflS) * As ((Matrix.toEuclideanLin (-reflS).transpose) y) * (-reflS).transpose = As y) := by
  intro As
  have hS_cont : ContDiff ℝ ∞ (fun x : Euc 2 => R • x) :=
    (R • ContinuousLinearMap.id ℝ (Euc 2)).contDiff
  have hAs_s : IsSmoothMat As := fun i j => (hA₂_s i j).comp hS_cont
  have hAs_ell : IsSymmElliptic As (1 / 2) 2 := by
    refine ⟨fun y => hA₂_ell.1 (R • y), fun y ξ => ?_⟩
    have hq := hA₂_ell.2 (R • y) ξ
    have hn : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg _
    exact ⟨by nlinarith, by nlinarith⟩
  have hAs_negS : ∀ y : Euc 2,
      (-reflS) * As ((Matrix.toEuclideanLin (-reflS).transpose) y) * (-reflS).transpose =
        As y := by
    intro y
    change (-reflS) * A₂ (R • (Matrix.toEuclideanLin (-reflS).transpose) y) * (-reflS).transpose =
      A₂ (R • y)
    have hsm : R • (Matrix.toEuclideanLin (-reflS).transpose) y =
        (Matrix.toEuclideanLin (-reflS).transpose) (R • y) :=
      (map_smul (Matrix.toEuclideanLin (-reflS).transpose) R y).symm
    rw [hsm]
    exact hA₂_d6 (-reflS) isD6Matrix_neg_reflS (R • y)
  exact ⟨hAs_s, hAs_ell, hAs_negS⟩

private lemma gradVec_neg {d : ℕ} (u : Euc d → ℝ) (y : Euc d) :
    gradVec (fun z => -(u z)) y = -(gradVec u y) := by
  ext i
  simp [gradVec, fderiv_fun_neg]

private lemma divVec_fluxVec_neg {d : ℕ} (A : Euc d → Mat d) (u : Euc d → ℝ) (y : Euc d) :
    divVec (fluxVec A (fun z => -(u z))) y = -(divVec (fluxVec A u) y) := by
  have hflux : ∀ z : Euc d, fluxVec A (fun w => -(u w)) z = -(fluxVec A u z) := by
    intro z
    simp only [fluxVec, gradVec_neg, map_neg]
  unfold divVec
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcoord : (fun z : Euc d => fluxVec A (fun w => -(u w)) z i) =
      fun z : Euc d => -(fluxVec A u z i) := by
    funext z
    rw [hflux z, PiLp.neg_apply]
  rw [hcoord, fderiv_fun_neg]
  simp

private lemma dirichlet_unitBall_abs_le_one
    {A : Euc 2 → Mat 2} (hA_s : IsSmoothMat A) (hA_ell : IsSymmElliptic A (1 / 2) 2)
    {v : Euc 2 → ℝ}
    (hv_c : ContDiffOn ℝ ∞ v (Metric.closedBall (0 : Euc 2) 1))
    (hv_sol : IsClassicalEllipticSol A (Metric.ball (0 : Euc 2) 1) v)
    (hv_bdry : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, v x = x 0) :
    ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, |v x| ≤ 1 := by
  have hcl : closure (Metric.ball (0 : Euc 2) 1) = Metric.closedBall (0 : Euc 2) 1 :=
    closure_ball (0 : Euc 2) one_ne_zero
  have hfr : frontier (Metric.ball (0 : Euc 2) 1) = Metric.sphere (0 : Euc 2) 1 :=
    frontier_ball (0 : Euc 2) one_ne_zero
  have hbdry_abs : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, |x 0| ≤ 1 := by
    intro x hx
    have hxn : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
    have hle := PiLp.norm_apply_le x (0 : Fin 2)
    rwa [Real.norm_eq_abs, hxn] at hle
  have hpos : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, v x ≤ 1 := by
    rw [← hcl]
    refine elliptic_weak_max_principle Metric.isOpen_ball Metric.isBounded_ball hA_s hA_ell
      (contDiffOn_infty.1 hv_sol.1 2) (by rw [hcl]; exact hv_c.continuousOn)
      (fun x hx => by rw [hv_sol.2 x hx]) ?_
    intro x hx
    rw [hfr] at hx
    rw [hv_bdry x hx]
    exact le_trans (le_abs_self _) (hbdry_abs x hx)
  have hneg : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, -(v x) ≤ 1 := by
    rw [← hcl]
    refine elliptic_weak_max_principle Metric.isOpen_ball Metric.isBounded_ball hA_s hA_ell
      (contDiffOn_infty.1 hv_sol.1 2).neg (by rw [hcl]; exact hv_c.continuousOn.neg)
      (fun x hx => by rw [divVec_fluxVec_neg, hv_sol.2 x hx, neg_zero]) ?_
    intro x hx
    rw [hfr] at hx
    rw [hv_bdry x hx]
    exact le_trans (neg_le_abs _) (hbdry_abs x hx)
  intro x hx
  exact abs_le.2 ⟨by linarith [hneg x hx], hpos x hx⟩

private lemma uniqueDiffOn_closedBall_euc2 {R : ℝ} (hR : 0 < R) :
    UniqueDiffOn ℝ (Metric.closedBall (0 : Euc 2) R) :=
  uniqueDiffOn_convex (convex_closedBall (0 : Euc 2) R)
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hR)⟩

private lemma integrableOn_gradVec_and_quadForm {R : ℝ} (hR : 0 < R)
    {A : Euc 2 → Mat 2} (hA_s : IsSmoothMat A)
    {u : Euc 2 → ℝ} (hu_c : ContDiffOn ℝ ∞ u (Metric.closedBall (0 : Euc 2) R)) :
    IntegrableOn (fun y : Euc 2 => ‖gradVec u y‖ ^ 2) (Metric.ball (0 : Euc 2) R) volume ∧
    IntegrableOn (fun y : Euc 2 => quadForm (A y) (gradVec u y))
      (Metric.ball (0 : Euc 2) R) volume := by
  let K : Set (Euc 2) := Metric.closedBall (0 : Euc 2) R
  have hf' : ContinuousOn (fderivWithin ℝ u K) K :=
    (((contDiffOn_infty_iff_fderivWithin (uniqueDiffOn_closedBall_euc2 hR)).1 hu_c).2).continuousOn
  let g : Euc 2 → Euc 2 := fun y =>
    (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i : Fin 2 =>
      fderivWithin ℝ u K y (EuclideanSpace.single i (1 : ℝ))
  have hg_cont : ContinuousOn g K := by
    refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous).comp_continuousOn' ?_
    refine continuousOn_pi.2 fun i => ?_
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn' hf'
  have hg_eq : EqOn g (gradVec u) (Metric.ball (0 : Euc 2) R) := by
    intro y hy
    have hmem : K ∈ 𝓝 y :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy) Metric.ball_subset_closedBall
    simp only [g, gradVec, fderivWithin_of_mem_nhds hmem]
  have hint_norm : IntegrableOn (fun y : Euc 2 => ‖gradVec u y‖ ^ 2)
      (Metric.ball (0 : Euc 2) R) volume := by
    have hK : IntegrableOn (fun y : Euc 2 => ‖g y‖ ^ 2) (Metric.ball (0 : Euc 2) R) volume :=
      ((hg_cont.norm.pow 2).integrableOn_compact (isCompact_closedBall (0 : Euc 2) R)).mono_set
        Metric.ball_subset_closedBall
    exact (integrableOn_congr_fun (fun y hy => by simp only [hg_eq hy]) measurableSet_ball).1 hK
  have hgi : ∀ i : Fin 2, ContinuousOn (fun y : Euc 2 => g y i) K := fun i =>
    ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Euc 2 →L[ℝ] ℝ).continuous).comp_continuousOn' hg_cont
  have hq_cont : ContinuousOn (fun y : Euc 2 => quadForm (A y) (g y)) K := by
    have hq_exp : (fun y : Euc 2 => quadForm (A y) (g y)) =
        fun y : Euc 2 =>
          (A y 0 0 * g y 0 * g y 0 + A y 0 1 * g y 0 * g y 1) +
          (A y 1 0 * g y 1 * g y 0 + A y 1 1 * g y 1 * g y 1) := by
      funext y
      simp only [quadForm, Fin.sum_univ_two]
    rw [hq_exp]
    have hAij : ∀ i j : Fin 2, ContinuousOn (fun y : Euc 2 => A y i j) K :=
      fun i j => (hA_s i j).continuous.continuousOn
    exact (((hAij 0 0).mul (hgi 0)).mul (hgi 0) |>.add (((hAij 0 1).mul (hgi 0)).mul (hgi 1))).add
      ((((hAij 1 0).mul (hgi 1)).mul (hgi 0)).add (((hAij 1 1).mul (hgi 1)).mul (hgi 1)))
  have hint_quad : IntegrableOn (fun y : Euc 2 => quadForm (A y) (gradVec u y))
      (Metric.ball (0 : Euc 2) R) volume := by
    have hK : IntegrableOn (fun y : Euc 2 => quadForm (A y) (g y))
        (Metric.ball (0 : Euc 2) R) volume :=
      (hq_cont.integrableOn_compact (isCompact_closedBall (0 : Euc 2) R)).mono_set
        Metric.ball_subset_closedBall
    exact (integrableOn_congr_fun (fun y hy => by simp only [hg_eq hy]) measurableSet_ball).1 hK
  exact ⟨hint_norm, hint_quad⟩

private lemma gradVec_coord0 (y : Euc 2) :
    gradVec (fun z : Euc 2 => z 0) y = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  let L0 : Euc 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)
  have hL0 : (fun z : Euc 2 => z 0) = ⇑L0 := rfl
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [gradVec, hL0, L0.fderiv]
    rfl
  · simp only [gradVec, hL0, L0.fderiv]
    simp [L0, PiLp.single_apply]

private lemma dirichlet_unitBall_energy_bound
    {A : Euc 2 → Mat 2} (hA_s : IsSmoothMat A) (hA_ell : IsSymmElliptic A (1 / 2) 2)
    {v : Euc 2 → ℝ}
    (hv_c : ContDiffOn ℝ ∞ v (Metric.closedBall (0 : Euc 2) 1))
    (hv_sol : IsClassicalEllipticSol A (Metric.ball (0 : Euc 2) 1) v)
    (hv_bdry : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, v x = x 0) :
    ballL2GradNorm 1 v ≤ 2 * Real.sqrt Real.pi ∧
    ballL2GradAvg 1 v ≤ 2 := by
  let B₁ : Set (Euc 2) := Metric.ball (0 : Euc 2) 1
  let coord0 : Euc 2 → ℝ := fun z => z 0
  have hcoord_c : ContDiff ℝ ∞ coord0 :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff
  have hmin := dirichlet_ball_energy_min zero_lt_one hA_s hA_ell hv_c hcoord_c.contDiffOn
    hv_sol hv_bdry
  obtain ⟨hint_v_norm, hint_v_quad⟩ := integrableOn_gradVec_and_quadForm zero_lt_one hA_s hv_c
  obtain ⟨_, hint_c_quad⟩ :=
    integrableOn_gradVec_and_quadForm zero_lt_one hA_s hcoord_c.contDiffOn
  have hint_half : IntegrableOn (fun y : Euc 2 => (1 / 2 : ℝ) * ‖gradVec v y‖ ^ 2) B₁ volume :=
    hint_v_norm.const_mul (1 / 2 : ℝ)
  have hint_two : IntegrableOn (fun _ : Euc 2 => (2 : ℝ)) B₁ volume :=
    (continuousOn_const.integrableOn_compact
      (isCompact_closedBall (x := (0 : Euc 2)) (r := 1))).mono_set Metric.ball_subset_closedBall
  have hlow : (1 / 2 : ℝ) * (∫ y in B₁, ‖gradVec v y‖ ^ 2) ≤
      ∫ y in B₁, quadForm (A y) (gradVec v y) := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_mono_on hint_half hint_v_quad measurableSet_ball
      (fun y _ => (hA_ell.2 y (gradVec v y)).1)
  have hhigh : (∫ y in B₁, quadForm (A y) (gradVec coord0 y)) ≤ 2 * Real.pi := by
    have hle : (∫ y in B₁, quadForm (A y) (gradVec coord0 y)) ≤ ∫ _ in B₁, (2 : ℝ) := by
      refine setIntegral_mono_on hint_c_quad hint_two measurableSet_ball fun y _ => ?_
      change quadForm (A y) (gradVec (fun z : Euc 2 => z 0) y) ≤ 2
      rw [gradVec_coord0 y]
      have hq := (hA_ell.2 y (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).2
      rwa [PiLp.norm_single, Real.norm_eq_abs, abs_one, one_pow, mul_one] at hq
    rw [setIntegral_const, measureReal_def, volume_ball_euc2_toReal zero_lt_one, smul_eq_mul] at hle
    linarith
  have hint_le : (∫ y in B₁, ‖gradVec v y‖ ^ 2) ≤ 4 * Real.pi := by linarith
  have hnorm_le : ballL2GradNorm 1 v ≤ 2 * Real.sqrt Real.pi := by
    unfold ballL2GradNorm
    have hs := Real.sqrt_le_sqrt hint_le
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt (4 : ℝ) = 2 by norm_num] at hs
    exact hs
  have havg_le : ballL2GradAvg 1 v ≤ 2 := by
    unfold ballL2GradAvg
    rw [volume_ball_euc2_toReal zero_lt_one, one_pow, one_mul]
    have hpi_inv : 0 ≤ (Real.pi)⁻¹ := (inv_pos.2 Real.pi_pos).le
    have hm := mul_le_mul_of_nonneg_left hint_le hpi_inv
    have h4 : (Real.pi)⁻¹ * (4 * Real.pi) = 4 := by field_simp [Real.pi_pos.ne']
    rw [h4] at hm
    have hs := Real.sqrt_le_sqrt hm
    rwa [show Real.sqrt (4 : ℝ) = 2 by norm_num] at hs
  exact ⟨hnorm_le, havg_le⟩

private lemma ball_l2_add_le {ρ : ℝ} (hρ : 0 < ρ)
    {f g : Euc 2 → ℝ}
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
    push_neg at hlt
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

private lemma bddAbove_gradVec_halfBall
    {A : Euc 2 → Mat 2} {v : Euc 2 → ℝ}
    (hv_sol : IsClassicalEllipticSol A (Metric.ball (0 : Euc 2) 1) v) :
    BddAbove (Set.range fun x : Metric.ball (0 : Euc 2) (1 / 2) => ‖gradVec v x.1‖) := by
  have hf' : ContinuousOn (fderiv ℝ v) (Metric.ball (0 : Euc 2) 1) :=
    (((contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).1 hv_sol.1).2).continuousOn
  have hgrad_cont : ContinuousOn (fun y : Euc 2 => ‖gradVec v y‖) (Metric.ball (0 : Euc 2) 1) := by
    refine ContinuousOn.norm ?_
    refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous).comp_continuousOn' ?_
    refine continuousOn_pi.2 fun i => ?_
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn' hf'
  have hcompact_bdd : BddAbove ((fun y : Euc 2 => ‖gradVec v y‖) ''
      Metric.closedBall (0 : Euc 2) (1 / 2)) :=
    ((isCompact_closedBall (0 : Euc 2) (1 / 2)).image_of_continuousOn
      (hgrad_cont.mono (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)))).bddAbove
  refine hcompact_bdd.mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x.1, Metric.ball_subset_closedBall x.2, rfl⟩

private lemma ballL2GradAvg_le_ballLinfGrad
    {A : Euc 2 → Mat 2} (hA_s : IsSmoothMat A)
    {v : Euc 2 → ℝ}
    (hv_c : ContDiffOn ℝ ∞ v (Metric.closedBall (0 : Euc 2) 1))
    (hbdd : BddAbove (Set.range fun x : Metric.ball (0 : Euc 2) (1 / 2) => ‖gradVec v x.1‖))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ_half : ρ ≤ 1 / 2) :
    ballL2GradAvg ρ v ≤ ballLinfGrad (1 / 2) v := by
  let M : ℝ := ballLinfGrad (1 / 2) v
  have hM0 : 0 ≤ M := by
    let x0 : Metric.ball (0 : Euc 2) (1 / 2) :=
      ⟨0, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩
    exact le_trans (norm_nonneg _) (le_csSup hbdd ⟨x0, rfl⟩)
  have hint1 : IntegrableOn (fun y : Euc 2 => ‖gradVec v y‖ ^ 2)
      (Metric.ball (0 : Euc 2) ρ) volume :=
    (integrableOn_gradVec_and_quadForm zero_lt_one hA_s hv_c).1.mono_set
      (Metric.ball_subset_ball (by linarith : ρ ≤ 1))
  have hint2 : IntegrableOn (fun _ : Euc 2 => M ^ 2) (Metric.ball (0 : Euc 2) ρ) volume :=
    (continuousOn_const.integrableOn_compact
      (isCompact_closedBall (x := (0 : Euc 2)) (r := ρ))).mono_set Metric.ball_subset_closedBall
  have hmono : (∫ y in Metric.ball (0 : Euc 2) ρ, ‖gradVec v y‖ ^ 2) ≤
      (volume (Metric.ball (0 : Euc 2) ρ)).toReal * M ^ 2 := by
    have hs := setIntegral_mono_on hint1 hint2 measurableSet_ball fun y hy => by
      have hy_half : y ∈ Metric.ball (0 : Euc 2) (1 / 2) := Metric.ball_subset_ball hρ_half hy
      have hle : ‖gradVec v y‖ ≤ M := le_csSup hbdd ⟨⟨y, hy_half⟩, rfl⟩
      nlinarith [norm_nonneg (gradVec v y)]
    rwa [setIntegral_const, measureReal_def, smul_eq_mul] at hs
  have hV_pos : 0 < (volume (Metric.ball (0 : Euc 2) ρ)).toReal := by
    rw [volume_ball_euc2_toReal hρ0]
    exact mul_pos (sq_pos_of_pos hρ0) Real.pi_pos
  have havg_sq : (volume (Metric.ball (0 : Euc 2) ρ)).toReal⁻¹ *
      (∫ y in Metric.ball (0 : Euc 2) ρ, ‖gradVec v y‖ ^ 2) ≤ M ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hmono (inv_pos.2 hV_pos).le
    rwa [← mul_assoc, inv_mul_cancel₀ hV_pos.ne', one_mul] at hm
  unfold ballL2GradAvg
  have hs := Real.sqrt_le_sqrt havg_sq
  rwa [Real.sqrt_sq hM0] at hs

private lemma singleScale_grad_blowup_step
    {c₀ : ℝ} {k₀ : ℕ} {C_P : ℝ} (hC_P_pos : 0 < C_P)
    (h_poin : ∀ (ρ : ℝ), 0 < ρ →
      ∀ u : Euc 2 → ℝ, ContDiffOn ℝ ∞ u (Metric.closedBall (0 : Euc 2) ρ) →
        (∫ y in Metric.ball (0 : Euc 2) ρ, u y) = 0 →
        Real.sqrt ((volume (Metric.ball (0 : Euc 2) ρ)).toReal⁻¹ *
          (∫ y in Metric.ball (0 : Euc 2) ρ, (u y) ^ 2)) ≤
          C_P * ρ * ballL2GradAvg ρ u)
    (hc₀_pos : 0 < c₀) (hk₀ : 20 ≤ k₀) (J : ℕ)
    {α_pos : ℝ} {v_hom v_j : Euc 2 → ℝ}
    (hv_hom_c : ContDiffOn ℝ ∞ v_hom (Metric.closedBall (0 : Euc 2) 1))
    (hα_low : (1 / 2 : ℝ) * thm12Eta c₀ k₀ (J + 1) ≤ 1 - α_pos)
    (hv_hom_low :
      (2 : ℝ) ^ (-(9 : ℤ)) * (thm12Rad k₀ (J + 1)) ^ α_pos ≤
        Real.sqrt ((volume (Metric.ball (0 : Euc 2) (32 * thm12Rad k₀ (J + 1)))).toReal⁻¹ *
          (∫ x in Metric.ball (0 : Euc 2) (32 * thm12Rad k₀ (J + 1)), (v_hom x) ^ 2)))
    (hv_j_c : ContDiffOn ℝ ∞ v_j (Metric.closedBall (0 : Euc 2) 1))
    (hv_j_mean0 : (∫ y in Metric.ball (0 : Euc 2) (32 * thm12Rad k₀ (J + 1)), v_j y) = 0)
    (hv_err :
      ballL2Norm 1 (fun x => v_j x - v_hom x) ≤
        (2 : ℝ) ^ (-(10 : ℤ)) *
          Real.sqrt (volume (Metric.ball (0 : Euc 2) (32 * thm12Rad k₀ (J + 1)))).toReal *
          (thm12Rad k₀ (J + 1)) ^ 2) :
    ((2 : ℝ) ^ (-(15 : ℤ)) / C_P) * Real.exp (c₀ * ((J + 1 : ℕ) : ℝ)) ≤
      ballL2GradAvg (32 * thm12Rad k₀ (J + 1)) v_j := by
  let j : ℕ := J + 1
  have hj1 : 1 ≤ j := by omega
  obtain ⟨hr_bnds, _, hr32, _⟩ := thm12Rad_props hk₀
  let r₀ : ℝ := thm12Rad k₀ j
  have hr₀_pos : 0 < r₀ := (hr_bnds j hj1).1
  have hr₀_lt1 : r₀ < 1 := by
    have hlt := (hr_bnds j hj1).2
    have hnum : (2 : ℝ) ^ (-(100 : ℤ)) < 1 := by norm_num
    linarith
  let ρ : ℝ := 32 * r₀
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_lt_half : ρ < 1 / 2 := hr32 j hj1
  have hV_pos : 0 < (volume (Metric.ball (0 : Euc 2) ρ)).toReal := by
    rw [volume_ball_euc2_toReal hρ_pos]
    exact mul_pos (sq_pos_of_pos hρ_pos) Real.pi_pos
  have hη_pos : 0 < thm12Eta c₀ k₀ j :=
    mul_pos hc₀_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)
  have hα_lt2 : α_pos < 2 := by linarith
  have hrpow_le : r₀ ^ 2 ≤ r₀ ^ α_pos := by
    have hr2 : r₀ ^ (2 : ℕ) = r₀ ^ (2 : ℝ) := (Real.rpow_natCast r₀ 2).symm
    rw [hr2]
    exact (Real.rpow_lt_rpow_of_exponent_gt hr₀_pos hr₀_lt1 hα_lt2).le
  have hdiff_cont : ContinuousOn (fun x : Euc 2 => (v_j x - v_hom x) ^ 2)
      (Metric.closedBall (0 : Euc 2) 1) :=
    (hv_j_c.continuousOn.sub hv_hom_c.continuousOn).pow 2
  have hdiff_int1 : IntegrableOn (fun x : Euc 2 => (v_j x - v_hom x) ^ 2)
      (Metric.ball (0 : Euc 2) 1) volume :=
    (hdiff_cont.integrableOn_compact (isCompact_closedBall (0 : Euc 2) 1)).mono_set
      Metric.ball_subset_closedBall
  have hsub_l2 : Real.sqrt (∫ x in Metric.ball (0 : Euc 2) ρ, (v_j x - v_hom x) ^ 2) ≤
      ballL2Norm 1 (fun x => v_j x - v_hom x) := by
    unfold ballL2Norm
    refine Real.sqrt_le_sqrt ?_
    exact setIntegral_mono_set hdiff_int1 (ae_of_all _ fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall (Metric.ball_subset_ball (by linarith : ρ ≤ 1)))
  have herr_avg : Real.sqrt ((volume (Metric.ball (0 : Euc 2) ρ)).toReal⁻¹ *
      (∫ x in Metric.ball (0 : Euc 2) ρ, (v_j x - v_hom x) ^ 2)) ≤
      (2 : ℝ) ^ (-(10 : ℤ)) * r₀ ^ α_pos := by
    rw [Real.sqrt_mul (inv_pos.2 hV_pos).le]
    have h1 : Real.sqrt (∫ x in Metric.ball (0 : Euc 2) ρ, (v_j x - v_hom x) ^ 2) ≤
        (2 : ℝ) ^ (-(10 : ℤ)) * Real.sqrt (volume (Metric.ball (0 : Euc 2) ρ)).toReal *
          r₀ ^ α_pos := by
      have h2 := le_trans hsub_l2 hv_err
      have h3 : (2 : ℝ) ^ (-(10 : ℤ)) * Real.sqrt (volume (Metric.ball (0 : Euc 2) ρ)).toReal *
          r₀ ^ 2 ≤
        (2 : ℝ) ^ (-(10 : ℤ)) * Real.sqrt (volume (Metric.ball (0 : Euc 2) ρ)).toReal *
          r₀ ^ α_pos :=
        mul_le_mul_of_nonneg_left hrpow_le
          (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      exact le_trans h2 h3
    have hm := mul_le_mul_of_nonneg_left h1
      (Real.sqrt_nonneg ((volume (Metric.ball (0 : Euc 2) ρ)).toReal⁻¹))
    have hcancel : Real.sqrt ((volume (Metric.ball (0 : Euc 2) ρ)).toReal⁻¹) *
        ((2 : ℝ) ^ (-(10 : ℤ)) * Real.sqrt (volume (Metric.ball (0 : Euc 2) ρ)).toReal *
          r₀ ^ α_pos) =
        (2 : ℝ) ^ (-(10 : ℤ)) * r₀ ^ α_pos := by
      rw [Real.sqrt_inv]
      have hs_ne : Real.sqrt (volume (Metric.ball (0 : Euc 2) ρ)).toReal ≠ 0 :=
        (Real.sqrt_pos.2 hV_pos).ne'
      field_simp [hs_ne]
    rwa [hcancel] at hm
  have htri : Real.sqrt ((volume (Metric.ball (0 : Euc 2) ρ)).toReal⁻¹ *
      (∫ x in Metric.ball (0 : Euc 2) ρ, (v_hom x) ^ 2)) ≤
      Real.sqrt ((volume (Metric.ball (0 : Euc 2) ρ)).toReal⁻¹ *
        (∫ x in Metric.ball (0 : Euc 2) ρ, (v_j x) ^ 2)) +
      Real.sqrt ((volume (Metric.ball (0 : Euc 2) ρ)).toReal⁻¹ *
        (∫ x in Metric.ball (0 : Euc 2) ρ, (v_j x - v_hom x) ^ 2)) := by
    have hKsub : Metric.closedBall (0 : Euc 2) ρ ⊆ Metric.closedBall (0 : Euc 2) 1 :=
      Metric.closedBall_subset_closedBall (by linarith)
    have hadd := ball_l2_add_le hρ_pos (hv_j_c.continuousOn.mono hKsub)
      ((hv_hom_c.continuousOn.sub hv_j_c.continuousOn).mono hKsub)
    have hsum_eq : (fun x : Euc 2 => (v_j x + (v_hom x - v_j x)) ^ 2) =
        fun x : Euc 2 => (v_hom x) ^ 2 := by funext x; ring
    have hsub_eq : (fun x : Euc 2 => (v_hom x - v_j x) ^ 2) =
        fun x : Euc 2 => (v_j x - v_hom x) ^ 2 := by funext x; ring
    dsimp only [Pi.sub_apply] at hadd
    rw [hsum_eq, hsub_eq] at hadd
    rw [Real.sqrt_mul (inv_pos.2 hV_pos).le, Real.sqrt_mul (inv_pos.2 hV_pos).le,
      Real.sqrt_mul (inv_pos.2 hV_pos).le, ← mul_add]
    exact mul_le_mul_of_nonneg_left hadd (Real.sqrt_nonneg _)
  have hv_j_low : (2 : ℝ) ^ (-(10 : ℤ)) * r₀ ^ α_pos ≤
      Real.sqrt ((volume (Metric.ball (0 : Euc 2) ρ)).toReal⁻¹ *
        (∫ x in Metric.ball (0 : Euc 2) ρ, (v_j x) ^ 2)) := by
    have h9 : (2 : ℝ) ^ (-(9 : ℤ)) * r₀ ^ α_pos =
        (2 : ℝ) ^ (-(10 : ℤ)) * r₀ ^ α_pos + (2 : ℝ) ^ (-(10 : ℤ)) * r₀ ^ α_pos := by
      norm_num
      ring
    linarith [hv_hom_low, htri, herr_avg]
  have hv_j_poin : Real.sqrt ((volume (Metric.ball (0 : Euc 2) ρ)).toReal⁻¹ *
      (∫ x in Metric.ball (0 : Euc 2) ρ, (v_j x) ^ 2)) ≤
      C_P * ρ * ballL2GradAvg ρ v_j :=
    h_poin ρ hρ_pos v_j (hv_j_c.mono (Metric.closedBall_subset_closedBall (by linarith)))
      hv_j_mean0
  have hcomb : (2 : ℝ) ^ (-(10 : ℤ)) * r₀ ^ α_pos ≤ C_P * (32 * r₀) * ballL2GradAvg ρ v_j :=
    le_trans hv_j_low hv_j_poin
  let X : ℝ := (j : ℝ) * (2 : ℝ) ^ (k₀ + j)
  have hX_pos : 0 < X :=
    mul_pos (by exact_mod_cast hj1) (pow_pos (by norm_num) _)
  have hr₀_eq : r₀ = Real.exp (-X) := rfl
  have hrpow_eq : r₀ ^ α_pos = Real.exp (-X * α_pos) := by
    rw [Real.rpow_def_of_pos hr₀_pos, hr₀_eq, Real.log_exp]
  rw [hrpow_eq, hr₀_eq] at hcomb
  have hmul_exp := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos X).le
  have hlhs_exp : ((2 : ℝ) ^ (-(10 : ℤ)) * Real.exp (-X * α_pos)) * Real.exp X =
      (2 : ℝ) ^ (-(10 : ℤ)) * Real.exp ((1 - α_pos) * X) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hrhs_exp : (C_P * (32 * Real.exp (-X)) * ballL2GradAvg ρ v_j) * Real.exp X =
      (32 * C_P) * ballL2GradAvg ρ v_j := by
    have hexp0 : Real.exp (-X) * Real.exp X = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      (C_P * (32 * Real.exp (-X)) * ballL2GradAvg ρ v_j) * Real.exp X
        = (32 * C_P) * ballL2GradAvg ρ v_j * (Real.exp (-X) * Real.exp X) := by ring
      _ = (32 * C_P) * ballL2GradAvg ρ v_j := by rw [hexp0, mul_one]
  rw [hlhs_exp, hrhs_exp] at hmul_exp
  have hexp_arg : c₀ * (j : ℝ) ≤ (1 - α_pos) * X := by
    have hk_eq : k₀ + j = (k₀ + j - 1) + 1 := by omega
    have hcancel : thm12Eta c₀ k₀ j * (2 : ℝ) ^ (k₀ + j - 1) = c₀ := by
      unfold thm12Eta
      rw [zpow_neg, zpow_natCast, mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), mul_one]
    have hhalf_X : ((1 / 2 : ℝ) * thm12Eta c₀ k₀ j) * X = c₀ * (j : ℝ) := by
      dsimp [X]
      rw [hk_eq, pow_succ]
      calc
        ((1 / 2 : ℝ) * thm12Eta c₀ k₀ j) * ((j : ℝ) * ((2 : ℝ) ^ (k₀ + j - 1) * 2))
          = (thm12Eta c₀ k₀ j * (2 : ℝ) ^ (k₀ + j - 1)) * (j : ℝ) := by ring
        _ = c₀ * (j : ℝ) := by rw [hcancel]
    have hm := mul_le_mul_of_nonneg_right hα_low hX_pos.le
    rwa [hhalf_X] at hm
  have hexp_le : Real.exp (c₀ * (j : ℝ)) ≤ Real.exp ((1 - α_pos) * X) :=
    Real.exp_le_exp.2 hexp_arg
  have h10 : (2 : ℝ) ^ (-(10 : ℤ)) * Real.exp (c₀ * (j : ℝ)) ≤
      (32 * C_P) * ballL2GradAvg ρ v_j :=
    le_trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) hmul_exp
  have h32_pos : 0 < 32 * C_P := by linarith
  have hdiv := mul_le_mul_of_nonneg_left h10 (inv_pos.2 h32_pos).le
  have h32_cancel : (32 * C_P)⁻¹ * ((32 * C_P) * ballL2GradAvg ρ v_j) = ballL2GradAvg ρ v_j := by
    rw [← mul_assoc, inv_mul_cancel₀ h32_pos.ne', one_mul]
  have h15 : (32 * C_P)⁻¹ * ((2 : ℝ) ^ (-(10 : ℤ)) * Real.exp (c₀ * (j : ℝ))) =
      ((2 : ℝ) ^ (-(15 : ℤ)) / C_P) * Real.exp (c₀ * (j : ℝ)) := by
    field_simp [hC_P_pos.ne']
    norm_num
  rw [h32_cancel, h15] at hdiv
  exact hdiv

/-! ### Step 5: 2D rescaling and general `d ≥ 2` direct-sum lifting -/

private lemma gradVec_rescaled_sol {R : ℝ} (hR : 0 < R)
    {A₂ : Euc 2 → Mat 2} {v : Euc 2 → ℝ}
    (hv_sol : IsClassicalEllipticSol (fun x => A₂ (R • x)) (Metric.ball (0 : Euc 2) 1) v)
    {y : Euc 2} (hy : y ∈ Metric.ball (0 : Euc 2) R) :
    gradVec (fun z : Euc 2 => R * v (R⁻¹ • z)) y = gradVec v (R⁻¹ • y) := by
  have hx : R⁻¹ • y ∈ Metric.ball (0 : Euc 2) 1 := by
    simp only [Metric.mem_ball, dist_zero_right] at hy ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
    have hm := mul_lt_mul_of_pos_left hy (inv_pos.2 hR)
    rwa [inv_mul_cancel₀ hR.ne'] at hm
  have hv_diff : DifferentiableAt ℝ v (R⁻¹ • y) :=
    (((contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).1 hv_sol.1).1).differentiableAt
      (Metric.isOpen_ball.mem_nhds hx)
  let S : Euc 2 →L[ℝ] Euc 2 := R⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)
  have hcomp : HasFDerivAt (fun z : Euc 2 => R * v (S z))
      (R • ((fderiv ℝ v (S y)).comp S)) y :=
    ((hv_diff.hasFDerivAt.comp y S.hasFDerivAt).const_mul R)
  have hfderiv : fderiv ℝ (fun z : Euc 2 => R * v (R⁻¹ • z)) y =
      R • ((fderiv ℝ v (R⁻¹ • y)).comp S) := hcomp.fderiv
  ext i
  simp [gradVec, hfderiv, S, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]

private lemma isClassicalEllipticSol_rescaled {R : ℝ} (hR : 0 < R)
    {A₂ : Euc 2 → Mat 2} (hA₂_s : IsSmoothMat A₂)
    {v : Euc 2 → ℝ}
    (hv_sol : IsClassicalEllipticSol (fun x => A₂ (R • x)) (Metric.ball (0 : Euc 2) 1) v) :
    IsClassicalEllipticSol A₂ (Metric.ball (0 : Euc 2) R) (fun z : Euc 2 => R * v (R⁻¹ • z)) := by
  let S : Euc 2 →L[ℝ] Euc 2 := R⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)
  have hmaps : Set.MapsTo (⇑S) (Metric.ball (0 : Euc 2) R) (Metric.ball (0 : Euc 2) 1) := by
    intro z hz
    simp only [Metric.mem_ball, dist_zero_right] at hz ⊢
    change ‖R⁻¹ • z‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
    have hm := mul_lt_mul_of_pos_left hz (inv_pos.2 hR)
    rwa [inv_mul_cancel₀ hR.ne'] at hm
  have hu_smooth : ContDiffOn ℝ ∞ (fun z : Euc 2 => R * v (R⁻¹ • z))
      (Metric.ball (0 : Euc 2) R) :=
    contDiffOn_const.mul (hv_sol.1.comp S.contDiff.contDiffOn hmaps)
  refine ⟨hu_smooth, fun y hy => ?_⟩
  let u₂ : Euc 2 → ℝ := fun z => R * v (R⁻¹ • z)
  let As : Euc 2 → Mat 2 := fun x => A₂ (R • x)
  let F₁ : Euc 2 → Euc 2 := fluxVec As v
  have hx : S y ∈ Metric.ball (0 : Euc 2) 1 := hmaps hy
  have hf'_diff : DifferentiableOn ℝ (fderiv ℝ v) (Metric.ball (0 : Euc 2) 1) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).1
      (((contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).1 hv_sol.1).2)).1
  have hAs_s : IsSmoothMat As :=
    fun a b => (hA₂_s a b).comp (R • ContinuousLinearMap.id ℝ (Euc 2)).contDiff
  have hF₁_diff : ∀ i : Fin 2, DifferentiableAt ℝ (fun x : Euc 2 => F₁ x i) (S y) := by
    intro i
    have hF₁_exp : (fun x : Euc 2 => F₁ x i) =
        fun x : Euc 2 => As x i 0 * (gradVec v x) 0 + As x i 1 * (gradVec v x) 1 := by
      funext x
      change (∑ k : Fin 2, As x i k * (gradVec v x) k) = _
      exact Fin.sum_univ_two _
    rw [hF₁_exp]
    have hgrad_k : ∀ k : Fin 2, DifferentiableAt ℝ (fun x : Euc 2 => (gradVec v x) k) (S y) := by
      intro k
      let ev : (Euc 2 →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))
      exact ev.differentiableAt.comp (S y)
        (hf'_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hx))
    have hAs_k : ∀ k : Fin 2, DifferentiableAt ℝ (fun x : Euc 2 => As x i k) (S y) :=
      fun k => ((contDiff_infty_iff_fderiv.1 (hAs_s i k)).1) (S y)
    exact ((hAs_k 0).mul (hgrad_k 0)).add ((hAs_k 1).mul (hgrad_k 1))
  have hdiv : divVec (fluxVec A₂ u₂) y = R⁻¹ * divVec F₁ (S y) := by
    unfold divVec
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq : (fun z : Euc 2 => fluxVec A₂ u₂ z i) =ᶠ[𝓝 y] (fun z : Euc 2 => F₁ (S z) i) := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz => ?_
      have hRS : R • (R⁻¹ • z) = z := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      change ((Matrix.toEuclideanLin (A₂ z)) (gradVec u₂ z)) i =
        ((Matrix.toEuclideanLin (A₂ (R • (R⁻¹ • z)))) (gradVec v (R⁻¹ • z))) i
      rw [hRS, gradVec_rescaled_sol hR hv_sol hz]
    rw [heq.fderiv_eq]
    have hcomp_i : HasFDerivAt (fun z : Euc 2 => F₁ (S z) i)
        ((fderiv ℝ (fun x : Euc 2 => F₁ x i) (S y)).comp S) y :=
      (hF₁_diff i).hasFDerivAt.comp y S.hasFDerivAt
    rw [hcomp_i.fderiv]
    simp [S, smul_eq_mul]
  rw [hdiv, hv_sol.2 (S y) hx, mul_zero]

private lemma inv_smul_ball_euc2 {R ρ : ℝ} (hR : 0 < R) :
    (R⁻¹ : ℝ) • Metric.ball (0 : Euc 2) (R * ρ) = Metric.ball (0 : Euc 2) ρ := by
  ext x
  simp only [Set.mem_smul_set, Metric.mem_ball, dist_zero_right]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
    have hm := mul_lt_mul_of_pos_left hy (inv_pos.2 hR)
    rwa [← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul] at hm
  · intro hx
    refine ⟨R • x, ?_, by rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_lt_mul_of_pos_left hx hR

private lemma ballL2GradAvg_rescaled {R ρ : ℝ} (hR : 0 < R) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {A₂ : Euc 2 → Mat 2} {v : Euc 2 → ℝ}
    (hv_sol : IsClassicalEllipticSol (fun x => A₂ (R • x)) (Metric.ball (0 : Euc 2) 1) v) :
    ballL2GradAvg (R * ρ) (fun z : Euc 2 => R * v (R⁻¹ • z)) = ballL2GradAvg ρ v := by
  let u₂ : Euc 2 → ℝ := fun z => R * v (R⁻¹ • z)
  have hcongr : (∫ y in Metric.ball (0 : Euc 2) (R * ρ), ‖gradVec u₂ y‖ ^ 2) =
      ∫ y in Metric.ball (0 : Euc 2) (R * ρ), ‖gradVec v (R⁻¹ • y)‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    have hyR : y ∈ Metric.ball (0 : Euc 2) R :=
      Metric.ball_subset_ball (by nlinarith : R * ρ ≤ R) hy
    rw [gradVec_rescaled_sol hR hv_sol hyR]
  have hhaar := volume.setIntegral_comp_smul_of_pos (fun x : Euc 2 => ‖gradVec v x‖ ^ 2)
    (Metric.ball (0 : Euc 2) (R * ρ)) (inv_pos.2 hR)
  rw [finrank_euclideanSpace_fin, inv_smul_ball_euc2 hR, smul_eq_mul] at hhaar
  unfold ballL2GradAvg
  congr 1
  rw [hcongr, hhaar, volume_ball_euc2_toReal (mul_pos hR hρ0), volume_ball_euc2_toReal hρ0]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hρ_ne : ρ ≠ 0 := hρ0.ne'
  field_simp [hR.ne', hρ_ne, hpi_ne]

private lemma projTwo_two (hd : 2 ≤ 2) (y : Euc 2) : projTwo hd y = y := by
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

private lemma directSumId_two (hd : 2 ≤ 2) (A₂ : Euc 2 → Mat 2) :
    directSumId hd A₂ = A₂ := by
  funext y
  ext i j
  simp only [directSumId, Matrix.of_apply, i.isLt, j.isLt, ↓reduceDIte, projTwo_two hd y]

/-! ### Complete Proof of Theorem 1.2 -/

/-- **Complete proof of Theorem 1.2** in all dimensions `d ≥ 2`. -/
theorem theorem_1_2_proof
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
  obtain ⟨η_ss, hη_ss_pos, _, h_ss⟩ := prop_single_scale_cont hPDE
  let c₀ : ℝ := min (1 / 4) (δ / 4)
  let k₀ : ℕ := max 20 (Nat.ceil (c₀ / η_ss) + 1)
  obtain ⟨hc₀_pos, hk₀_20, hη_pos, hη_le, hη_sum, hη_small⟩ := thm12Eta_props hδ0 hη_ss_pos
  obtain ⟨hr_bnds, hr16, hr32, hr_zero⟩ := thm12Rad_props hk₀_20
  let η : ℕ → ℝ := thm12Eta c₀ k₀
  let r : ℕ → ℝ := thm12Rad k₀
  obtain ⟨L, hL_valid, hL_step⟩ :=
    exists_thm12_periods hδ0 hδ1 h_ss hη_pos hη_le hη_sum hη_small hr_bnds hr16
  let Lr : ℕ → ℝ := fun j => (L j : ℝ)
  let A₂ : Euc 2 → Mat 2 := limitPeriodicField η r Lr
  have hr_pos : ∀ j : ℕ, 1 ≤ j → 0 < r j := fun j hj => (hr_bnds j hj).1
  have hfield :=
    validPeriods_field_props hδ0 hδ1 hη_pos hη_sum hη_small hr_pos hr16 hL_valid
  have hA₂_s : IsSmoothMat A₂ := hfield.2.1
  have hA₂_lp : IsCmLimitPeriodic A₂ := hfield.2.2.1
  have hA₂_d6 : IsD6Invariant A₂ := hfield.2.2.2.1
  have hA₂_ell : IsSymmElliptic A₂ (1 - δ) (1 + δ) := hfield.2.2.2.2.2
  let R_seq : ℕ → ℝ := fun n => Lr (n + 1) / 2
  have hR_pos : ∀ n : ℕ, 0 < R_seq n := by
    intro n
    have hLn : 0 < Lr (n + 1) := by dsimp [Lr]; exact_mod_cast hL_valid.2.1 (n + 1)
    dsimp [R_seq]
    linarith
  have hv_exists : ∀ n : ℕ,
      ∃ vn : Euc 2 → ℝ,
        ContDiffOn ℝ ∞ vn (Metric.closedBall (0 : Euc 2) 1) ∧
        IsClassicalEllipticSol (fun x => A₂ (R_seq n • x)) (Metric.ball (0 : Euc 2) 1) vn ∧
        ∀ x ∈ Metric.sphere (0 : Euc 2) 1, vn x = x 0 := by
    intro n
    obtain ⟨hAs_s, hAs_ell, _⟩ := rescaledMat_props hδ0 hδ1 hA₂_s hA₂_d6 hA₂_ell (R_seq n)
    obtain ⟨vn, hvn_c, hvn_sol, hvn_bdry⟩ :=
      hPDE.dirichlet_ball_exists 1 zero_lt_one (fun x => A₂ (R_seq n • x)) hAs_s hAs_ell 1
    exact ⟨vn, hvn_c, hvn_sol, fun x hx => by simpa only [one_mul] using hvn_bdry x hx⟩
  let v_seq : ℕ → Euc 2 → ℝ := fun n => Classical.choose (hv_exists n)
  have hv_c : ∀ n : ℕ, ContDiffOn ℝ ∞ (v_seq n) (Metric.closedBall (0 : Euc 2) 1) :=
    fun n => (Classical.choose_spec (hv_exists n)).1
  have hv_sol : ∀ n : ℕ,
      IsClassicalEllipticSol (fun x => A₂ (R_seq n • x)) (Metric.ball (0 : Euc 2) 1) (v_seq n) :=
    fun n => (Classical.choose_spec (hv_exists n)).2.1
  have hv_bdry : ∀ n : ℕ, ∀ x ∈ Metric.sphere (0 : Euc 2) 1, v_seq n x = x 0 :=
    fun n => (Classical.choose_spec (hv_exists n)).2.2
  have hv_max : ∀ n : ℕ, ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, |v_seq n x| ≤ 1 := by
    intro n
    obtain ⟨hAs_s, hAs_ell, _⟩ := rescaledMat_props hδ0 hδ1 hA₂_s hA₂_d6 hA₂_ell (R_seq n)
    exact dirichlet_unitBall_abs_le_one hAs_s hAs_ell (hv_c n) (hv_sol n) (hv_bdry n)
  have hv_energy : ∀ n : ℕ,
      ballL2GradNorm 1 (v_seq n) ≤ 2 * Real.sqrt Real.pi ∧
      ballL2GradAvg 1 (v_seq n) ≤ 2 := by
    intro n
    obtain ⟨hAs_s, hAs_ell, _⟩ := rescaledMat_props hδ0 hδ1 hA₂_s hA₂_d6 hA₂_ell (R_seq n)
    exact dirichlet_unitBall_energy_bound hAs_s hAs_ell (hv_c n) (hv_sol n) (hv_bdry n)
  have hv_bdd : ∀ n : ℕ,
      BddAbove (Set.range fun x : Metric.ball (0 : Euc 2) (1 / 2) => ‖gradVec (v_seq n) x.1‖) :=
    fun n => bddAbove_gradVec_halfBall (hv_sol n)
  obtain ⟨C_P, hC_P_pos, h_poin⟩ := poincare_ball_mean_zero 2 (le_refl 2)
  have hv_grad_low : ∀ n : ℕ,
      ((2 : ℝ) ^ (-(15 : ℤ)) / C_P) * Real.exp (c₀ * ((n + 1 : ℕ) : ℝ)) ≤
        ballL2GradAvg (32 * r (n + 1)) (v_seq n) := by
    intro n
    have hn1 : 1 ≤ n + 1 := by omega
    obtain ⟨hAs_s, hAs_ell, hAs_negS⟩ := rescaledMat_props hδ0 hδ1 hA₂_s hA₂_d6 hA₂_ell (R_seq n)
    have hmean0 : (∫ y in Metric.ball (0 : Euc 2) (32 * r (n + 1)), v_seq n y) = 0 := by
      have hbdry1 : ∀ y ∈ Metric.sphere (0 : Euc 2) 1, v_seq n y = (1 : ℝ) * y 0 :=
        fun y hy => by simpa only [one_mul] using hv_bdry n y hy
      exact (dirichlet_ball_odd_x1 zero_lt_one hAs_s hAs_ell hAs_negS
        (hv_c n) (hv_sol n) hbdry1).2 (32 * r (n + 1))
        (mul_pos (by norm_num) (hr_pos (n + 1) hn1))
        (by linarith [hr32 (n + 1) hn1])
    obtain ⟨_, _, α_pos, v_hom, hv_hom_c, hα_low, hv_hom_low, h_per_err⟩ := hL_step n
    have hloc : ∀ x ∈ Metric.ball (0 : Euc 2) 1,
        A₂ (R_seq n • x) =
          limitPeriodicTrunc η r Lr n (R_seq n • x) +
            η (n + 1) • (zetaBump (r (n + 1)) (‖x‖ / 2) • radialMatVec x) := by
      intro x hx
      exact limitPeriodicField_rescaled_unitBall hr_pos hr16 hL_valid.2.1
        (fun k => lt_of_le_of_lt (le_max_left _ _) (hL_step k).1)
        (fun k => (hL_step k).2.1) n (Metric.ball_subset_closedBall hx)
    have hv_sol_per :=
      isClassicalEllipticSol_congr_open Metric.isOpen_ball hloc (hv_sol n)
    have hv_err := h_per_err (v_seq n) (hv_c n) hv_sol_per (hv_bdry n)
    exact singleScale_grad_blowup_step hC_P_pos h_poin hc₀_pos hk₀_20 n
      hv_hom_c hα_low hv_hom_low (hv_c n) hmean0 hv_err
  have hv_inner_blow : Tendsto (fun n : ℕ => ballL2GradAvg (32 * r (n + 1)) (v_seq n))
      atTop atTop := by
    have hlin : ∀ n : ℕ, (((2 : ℝ) ^ (-(15 : ℤ)) / C_P) * c₀) * (n : ℝ) ≤
        ballL2GradAvg (32 * r (n + 1)) (v_seq n) := by
      intro n
      have hexp_ge : c₀ * (n : ℝ) ≤ Real.exp (c₀ * ((n + 1 : ℕ) : ℝ)) := by
        have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        have hcm : c₀ * (n : ℝ) ≤ c₀ * ((n + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hn_le hc₀_pos.le
        linarith [Real.add_one_le_exp (c₀ * ((n + 1 : ℕ) : ℝ))]
      have hcoef : 0 < (2 : ℝ) ^ (-(15 : ℤ)) / C_P := div_pos (by norm_num) hC_P_pos
      calc
        (((2 : ℝ) ^ (-(15 : ℤ)) / C_P) * c₀) * (n : ℝ)
          = ((2 : ℝ) ^ (-(15 : ℤ)) / C_P) * (c₀ * (n : ℝ)) := by ring
        _ ≤ ((2 : ℝ) ^ (-(15 : ℤ)) / C_P) * Real.exp (c₀ * ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_ge hcoef.le
        _ ≤ ballL2GradAvg (32 * r (n + 1)) (v_seq n) := hv_grad_low n
    have hcoef_pos : 0 < ((2 : ℝ) ^ (-(15 : ℤ)) / C_P) * c₀ :=
      mul_pos (div_pos (by norm_num) hC_P_pos) hc₀_pos
    exact tendsto_atTop_mono hlin
      (Tendsto.const_mul_atTop hcoef_pos tendsto_natCast_atTop_atTop)
  have hv_pos1 : ∀ n : ℕ, 0 < ballL2GradAvg 1 (v_seq n) := by
    intro n
    have hn1 : 1 ≤ n + 1 := by omega
    have hlow_pos : 0 < ballL2GradAvg (32 * r (n + 1)) (v_seq n) :=
      lt_of_lt_of_le
        (mul_pos (div_pos (by norm_num) hC_P_pos) (Real.exp_pos _)) (hv_grad_low n)
    unfold ballL2GradAvg at hlow_pos ⊢
    rw [Real.sqrt_pos] at hlow_pos ⊢
    have hVρ : 0 < (volume (Metric.ball (0 : Euc 2) (32 * r (n + 1)))).toReal := by
      rw [volume_ball_euc2_toReal (mul_pos (by norm_num) (hr_pos (n + 1) hn1))]
      exact mul_pos (sq_pos_of_pos (mul_pos (by norm_num) (hr_pos (n + 1) hn1))) Real.pi_pos
    have hint_pos : 0 < ∫ y in Metric.ball (0 : Euc 2) (32 * r (n + 1)),
        ‖gradVec (v_seq n) y‖ ^ 2 := by
      by_contra hle
      push_neg at hle
      have hnp : (volume (Metric.ball (0 : Euc 2) (32 * r (n + 1)))).toReal⁻¹ *
          (∫ y in Metric.ball (0 : Euc 2) (32 * r (n + 1)), ‖gradVec (v_seq n) y‖ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hVρ).le hle
      linarith
    obtain ⟨hAs_s, _, _⟩ := rescaledMat_props hδ0 hδ1 hA₂_s hA₂_d6 hA₂_ell (R_seq n)
    have hint_norm :=
      (integrableOn_gradVec_and_quadForm zero_lt_one hAs_s (hv_c n)).1
    have hint1_pos : 0 < ∫ y in Metric.ball (0 : Euc 2) 1, ‖gradVec (v_seq n) y‖ ^ 2 :=
      lt_of_lt_of_le hint_pos
        (setIntegral_mono_set hint_norm (ae_of_all _ fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall
            (Metric.ball_subset_ball (by linarith [hr32 (n + 1) hn1]))))
    rw [volume_ball_euc2_toReal zero_lt_one, one_pow, one_mul]
    exact mul_pos (inv_pos.2 Real.pi_pos) hint1_pos
  let r_seq : ℕ → ℝ := fun n => 32 * r (n + 1) * R_seq n
  let u₂ : ℕ → Euc 2 → ℝ := fun n z => R_seq n * v_seq n ((R_seq n)⁻¹ • z)
  have hrR : ∀ n : ℕ, 1 ≤ r_seq n ∧ r_seq n < R_seq n := by
    intro n
    have hn1 : 1 ≤ n + 1 := by omega
    have hrL_gt : (2 : ℝ) ^ (n + 1) < r (n + 1) * Lr (n + 1) :=
      lt_of_le_of_lt (le_max_right _ _) (hL_step n).1
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have h1 : 1 ≤ r_seq n := by
      have heq : r_seq n = 16 * (r (n + 1) * Lr (n + 1)) := by
        dsimp [r_seq, R_seq]
        ring
      rw [heq]
      linarith
    have h2 : r_seq n < R_seq n := by
      have h32 : 32 * r (n + 1) < 1 := by linarith [hr32 (n + 1) hn1]
      have hRn : 0 < R_seq n := hR_pos n
      dsimp [r_seq]
      nlinarith
    exact ⟨h1, h2⟩
  have hR_top : Tendsto R_seq atTop atTop := by
    have hle : ∀ n : ℕ, (1 / 2 : ℝ) * (n : ℝ) ≤ R_seq n := by
      intro n
      have hn1 : 1 ≤ n + 1 := by omega
      have hrL_gt : (2 : ℝ) ^ (n + 1) < r (n + 1) * Lr (n + 1) :=
        lt_of_le_of_lt (le_max_right _ _) (hL_step n).1
      have hr_lt1 : r (n + 1) < 1 := by
        have hlt := (hr_bnds (n + 1) hn1).2
        have hnum : (2 : ℝ) ^ (-(100 : ℤ)) < 1 := by norm_num
        linarith
      have hLn_pos : 0 < Lr (n + 1) := by dsimp [Lr]; exact_mod_cast hL_valid.2.1 (n + 1)
      have hn_pow : (n : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        have h1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        exact le_trans h1 (natCast_le_two_pow (n + 1))
      dsimp [R_seq]
      nlinarith
    exact tendsto_atTop_mono hle
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) tendsto_natCast_atTop_atTop)
  have hrR_zero : Tendsto (fun n : ℕ => r_seq n / R_seq n) atTop (𝓝 0) := by
    have hfun : (fun n : ℕ => r_seq n / R_seq n) = fun n : ℕ => (32 : ℝ) * r (n + 1) := by
      funext n
      dsimp [r_seq]
      exact mul_div_cancel_right₀ _ (hR_pos n).ne'
    rw [hfun]
    have hr_shift : Tendsto (fun n : ℕ => r (n + 1)) atTop (𝓝 0) :=
      hr_zero.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)
    have h32 := tendsto_const_nhds (x := (32 : ℝ)).mul hr_shift
    rwa [mul_zero] at h32
  have hu₂_sol : ∀ n : ℕ,
      IsClassicalEllipticSol A₂ (Metric.ball (0 : Euc 2) (R_seq n)) (u₂ n) :=
    fun n => isClassicalEllipticSol_rescaled (hR_pos n) hA₂_s (hv_sol n)
  have hu₂_avg_R : ∀ n : ℕ, ballL2GradAvg (R_seq n) (u₂ n) = ballL2GradAvg 1 (v_seq n) := by
    intro n
    have hR1 : R_seq n = R_seq n * 1 := (mul_one _).symm
    conv_lhs => rw [hR1]
    exact ballL2GradAvg_rescaled (hR_pos n) zero_lt_one le_rfl (hv_sol n)
  have hu₂_avg_r : ∀ n : ℕ,
      ballL2GradAvg (r_seq n) (u₂ n) = ballL2GradAvg (32 * r (n + 1)) (v_seq n) := by
    intro n
    have hn1 : 1 ≤ n + 1 := by omega
    have hr_eq : r_seq n = R_seq n * (32 * r (n + 1)) := by dsimp [r_seq]; ring
    rw [hr_eq]
    exact ballL2GradAvg_rescaled (hR_pos n) (mul_pos (by norm_num) (hr_pos (n + 1) hn1))
      (by linarith [hr32 (n + 1) hn1]) (hv_sol n)
  have hu₂_pos : ∀ n : ℕ, 0 < ballL2GradAvg (R_seq n) (u₂ n) := by
    intro n
    rw [hu₂_avg_R n]
    exact hv_pos1 n
  have hu₂_blowup : Tendsto
      (fun n : ℕ => ballL2GradAvg (r_seq n) (u₂ n) / ballL2GradAvg (R_seq n) (u₂ n))
      atTop atTop := by
    have hle : ∀ n : ℕ, (1 / 2 : ℝ) * ballL2GradAvg (32 * r (n + 1)) (v_seq n) ≤
        ballL2GradAvg (r_seq n) (u₂ n) / ballL2GradAvg (R_seq n) (u₂ n) := by
      intro n
      rw [hu₂_avg_r n, hu₂_avg_R n]
      let N : ℝ := ballL2GradAvg (32 * r (n + 1)) (v_seq n)
      let D : ℝ := ballL2GradAvg 1 (v_seq n)
      have hD_pos : 0 < D := hv_pos1 n
      have hD_le : D ≤ 2 := (hv_energy n).2
      have hN0 : 0 ≤ N := Real.sqrt_nonneg _
      have h2D : 0 < 2 * D := by linarith
      have hprod : ((1 / 2 : ℝ) * N) * (2 * D) ≤ (N / D) * (2 * D) := by
        have heq1 : ((1 / 2 : ℝ) * N) * (2 * D) = N * D := by ring
        have heq2 : (N / D) * (2 * D) = 2 * N := by field_simp [hD_pos.ne']
        rw [heq1, heq2]
        nlinarith
      exact le_of_mul_le_mul_right hprod h2D
    exact tendsto_atTop_mono hle
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hv_inner_blow)
  have hLift := directSum_blowup_lift hd hδ0 hδ1 hA₂_s hA₂_ell
    hrR hR_top hrR_zero hu₂_sol hu₂_pos hu₂_blowup
  refine ⟨directSumId hd A₂, hLift.1, hLift.2.1, hLift.2.2.1 hA₂_lp, ?_, ?_⟩
  · obtain ⟨r', R', u, hrR', hR'_top, hrR'_zero, hu_cl, _, hu_pos, hu_blow, hv_props, hv_blow⟩ :=
      hLift.2.2.2.2
    exact ⟨r', R', u, hrR', hR'_top, hrR'_zero, hu_cl, hu_pos, hu_blow, hv_props, hv_blow⟩
  · intro hd2
    subst hd2
    rw [directSumId_two hd A₂]
    let ε_seq : ℕ → ℝ := fun n => (R_seq n)⁻¹
    have hv_linf_blow : Tendsto (fun n : ℕ => ballLinfGrad (1 / 2) (v_seq n)) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) hv_inner_blow
      have hn1 : 1 ≤ n + 1 := by omega
      obtain ⟨hAs_s, _, _⟩ := rescaledMat_props hδ0 hδ1 hA₂_s hA₂_d6 hA₂_ell (R_seq n)
      exact ballL2GradAvg_le_ballLinfGrad hAs_s (hv_c n) (hv_bdd n)
        (mul_pos (by norm_num) (hr_pos (n + 1) hn1)) (hr32 (n + 1) hn1).le
    refine ⟨ε_seq, v_seq, fun n => inv_pos.2 (hR_pos n), tendsto_inv_atTop_zero.comp hR_top,
      hv_c, ?_, ?_, ?_, fun n => (hv_energy n).1, hv_bdd, hv_linf_blow⟩
    · intro n
      simpa only [ε_seq, inv_inv] using hv_sol n
    · intro n x hx
      exact hv_bdry n x hx
    · intro n x hx
      exact hv_max n x (Metric.ball_subset_closedBall hx)

end AlmostPeriodicLipschitzFailure
