module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import AlmostPeriodicLipschitzFailure.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Filter MeasureTheory Set Topology

namespace AlmostPeriodicLipschitzFailure

/-!
# Lemma 2.1: Dyadic Non-Dini Extraction with Super-Exponential Separation

Given any non-increasing positive modulus `w : [1, ∞) → (0, ∞)` with `w(R) → 0` and
`∫_1^∞ w(R)/R dR = +∞`, and any minimum threshold `K₀ : ℕ`, this module constructs the
extracted dyadic level sequence `k_j`, nested integer periods `L_j` (`L_{j-1} ∣ L_j`),
and nested radii `r_j, R_j^-, R_j^+, ε_j` satisfying every estimate of Lemma 2.1.
-/

/-- Bundled output of Lemma 2.1 (`lem:dyadic`). Indexing follows the paper: `L 0 = 1`,
and the extracted scales are indexed by `j ≥ 1`. -/
structure DyadicScales (w : ℝ → ℝ) (K₀ : ℕ) where
  k_init : ℕ
  hk_init_ge : max 20 K₀ ≤ k_init
  hk_init_w : (2 : ℝ) ^ (-(k_init : ℤ)) < w 1
  k : ℕ → ℕ
  hk_gt : ∀ j : ℕ, 1 ≤ j → k_init < k j
  hk_mono : ∀ j : ℕ, 1 ≤ j → k j < k (j + 1)
  L : ℕ → ℕ
  hL0 : L 0 = 1
  hL_pos : ∀ j : ℕ, 0 < L j
  hL_dvd : ∀ j : ℕ, 1 ≤ j → L (j - 1) ∣ L j
  hL_ratio : ∀ j : ℕ, 1 ≤ j →
    (1 / 4 : ℝ) * Real.exp ((2 : ℝ) ^ ((k j : ℝ) / 2)) ≤ (L j : ℝ) / (L (j - 1) : ℝ)
  hL_w : ∀ j : ℕ, 1 ≤ j → (2 : ℝ) ^ (-(k j : ℤ)) ≤ w (L j : ℝ)
  h_div_series :
    Tendsto (fun J : ℕ =>
      ∑ j ∈ Finset.Icc 1 J,
        (2 : ℝ) ^ (-(k j : ℤ)) * Real.log (((L j : ℝ) / 8) / Real.sqrt ((L (j - 1) : ℝ) * (L j : ℝ))))
      atTop atTop

private lemma two_zpow_neg_eq (n : ℕ) : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [pow_succ, Nat.cast_succ, Real.exp_add]
    exact mul_le_mul ih h2 (by norm_num) (Real.exp_pos _).le

private lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [Nat.cast_succ, pow_succ]
    linarith

private lemma two_rpow_half_eq_sqrt_pow (m : ℕ) :
    (2 : ℝ) ^ ((m : ℝ) / 2) = (Real.sqrt 2) ^ m := by
  have h1 : (m : ℝ) / 2 = (1 / 2 : ℝ) * (m : ℝ) := by ring
  rw [h1, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow, Real.rpow_natCast]

private lemma two_zpow_neg_mul_rpow_half (m : ℕ) :
    (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ ((m : ℝ) / 2) = (Real.sqrt 2)⁻¹ ^ m := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hsm : (Real.sqrt 2) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt (Real.sqrt_pos.mpr h2pos))
  have h2m : (2 : ℝ) ^ m = (Real.sqrt 2) ^ m * (Real.sqrt 2) ^ m := by
    rw [← mul_pow, Real.mul_self_sqrt h2pos.le]
  rw [two_zpow_neg_eq, two_rpow_half_eq_sqrt_pow, one_div, inv_pow, inv_pow, h2m,
    mul_inv, mul_assoc, inv_mul_cancel₀ hsm, mul_one]

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)

private lemma inv_sqrt_two_lt_one : (Real.sqrt 2)⁻¹ < 1 := by
  have hpos : (0 : ℝ) < Real.sqrt 2 := lt_trans zero_lt_one one_lt_sqrt_two
  rw [inv_lt_one_iff₀]
  exact Or.inr one_lt_sqrt_two

private lemma geom_sum_le_one_div {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, q ^ n ≤ 1 / (1 - q) := by
  have hmul : (1 - q) * ∑ n ∈ Finset.range N, q ^ n = 1 - q ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have h1q : 0 < 1 - q := by linarith
  have hqN : 0 ≤ q ^ N := pow_nonneg hq0 N
  rw [le_div_iff₀ h1q]
  linarith [mul_comm (∑ n ∈ Finset.range N, q ^ n) (1 - q)]

private lemma sub_div_le_two_mul_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb2 : b ≤ 2 * a) :
    (b - a) / a ≤ 2 * Real.log (b / a) := by
  set x : ℝ := (b - a) / a
  set u : ℝ := x / 2
  have hx0 : 0 ≤ x := div_nonneg (by linarith) ha.le
  have hx1 : x ≤ 1 := (div_le_one ha).mpr (by linarith)
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : u ≤ 1 / 2 := by dsimp only [u]; linarith
  have h1u : 0 < 1 - u := by linarith
  have hba : b / a = 1 + x := by
    dsimp only [x]
    field_simp [ha.ne']
    ring
  have hexp_le1 : (1 - u) * Real.exp u ≤ 1 := by
    have hadd : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    calc
      (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
        mul_le_mul_of_nonneg_right hadd (Real.exp_pos u).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1_le : 1 ≤ (1 - u) * (1 + x) := by
    have hx2u : x = 2 * u := by dsimp only [u]; ring
    rw [hx2u]
    nlinarith
  have hexp_le : Real.exp u ≤ b / a := by
    rw [hba]
    exact le_of_mul_le_mul_left (le_trans hexp_le1 h1_le) h1u
  have hlog : u ≤ Real.log (b / a) :=
    (Real.le_log_iff_exp_le (div_pos (lt_of_lt_of_le ha hab) ha)).mpr hexp_le
  dsimp only [u] at hlog
  linarith

private lemma lintegral_inv_Ioc_le_step {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb2 : b ≤ 2 * a) :
    ∫⁻ R in Set.Ioc a b, ENNReal.ofReal (1 / R) ≤ ENNReal.ofReal (2 * Real.log (b / a)) := by
  have h1 :
      ∫⁻ R in Set.Ioc a b, ENNReal.ofReal (1 / R) ≤
        ∫⁻ _R in Set.Ioc a b, ENNReal.ofReal (1 / a) := by
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun R hR => ?_)
    apply ENNReal.ofReal_le_ofReal
    have hRpos : 0 < R := lt_trans ha hR.1
    rw [div_le_div_iff₀ hRpos ha]
    linarith [hR.1]
  calc
    ∫⁻ R in Set.Ioc a b, ENNReal.ofReal (1 / R)
        ≤ ∫⁻ _R in Set.Ioc a b, ENNReal.ofReal (1 / a) := h1
    _ = ENNReal.ofReal (1 / a) * ENNReal.ofReal (b - a) := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    _ = ENNReal.ofReal ((b - a) / a) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (2 * Real.log (b / a)) :=
        ENNReal.ofReal_le_ofReal (sub_div_le_two_mul_log ha hab hb2)

private lemma lintegral_union_le_aux (f : ℝ → ENNReal) (s t : Set ℝ) :
    ∫⁻ x in s ∪ t, f x ≤ (∫⁻ x in s, f x) + (∫⁻ x in t, f x) := by
  let S : ℕ → Set ℝ := fun n => if n = 0 then s else if n = 1 then t else ∅
  have hu : s ∪ t = ⋃ n : ℕ, S n := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (h | h)
      · exact ⟨0, by simpa [S] using h⟩
      · exact ⟨1, by simpa [S] using h⟩
    · rintro ⟨n, hn⟩
      rcases n with _ | _ | n
      · exact Or.inl (by simpa [S] using hn)
      · exact Or.inr (by simpa [S] using hn)
      · simp [S] at hn
  rw [hu]
  refine le_trans (lintegral_iUnion_le S f) ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  let G : Finset ℕ := F ∪ ({0, 1} : Finset ℕ)
  have h1 : ∑ n ∈ F, ∫⁻ x in S n, f x ≤ ∑ n ∈ G, ∫⁻ x in S n, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => zero_le)
  have h2 : ∑ n ∈ ({0, 1} : Finset ℕ), ∫⁻ x in S n, f x = ∑ n ∈ G, ∫⁻ x in S n, f x := by
    refine Finset.sum_subset Finset.subset_union_right fun n _ hn => ?_
    have h0 : n ≠ 0 := by intro h; exact hn (by simp [h])
    have h1' : n ≠ 1 := by intro h; exact hn (by simp [h])
    have hS : S n = ∅ := by simp [S, h0, h1']
    simp [hS]
  have h3 : ∑ n ∈ ({0, 1} : Finset ℕ), ∫⁻ x in S n, f x = (∫⁻ x in s, f x) + (∫⁻ x in t, f x) := by
    rw [Finset.sum_pair (by decide)]
    simp [S]
  rw [← h2, h3] at h1
  exact h1

private lemma lintegral_inv_Ioc_le_aux :
    ∀ (N : ℕ) {a b : ℝ}, 0 < a → a ≤ b → b ≤ (2 : ℝ) ^ N * a →
      ∫⁻ R in Set.Ioc a b, ENNReal.ofReal (1 / R) ≤ ENNReal.ofReal (2 * Real.log (b / a))
  | 0, a, b, ha, hab, hpow => by
    have hba : b ≤ a := by simpa using hpow
    rw [Set.Ioc_eq_empty (not_lt.mpr hba)]
    simp
  | N + 1, a, b, ha, hab, hpow => by
    by_cases h2 : b ≤ 2 * a
    · exact lintegral_inv_Ioc_le_step ha hab h2
    · push_neg at h2
      have hunion : Set.Ioc a (2 * a) ∪ Set.Ioc (2 * a) b = Set.Ioc a b := by
        ext R
        simp only [Set.mem_union, Set.mem_Ioc]
        constructor
        · rintro (⟨h1, h2'⟩ | ⟨h1, h2'⟩)
          · exact ⟨h1, le_trans h2' h2.le⟩
          · exact ⟨lt_trans (by linarith) h1, h2'⟩
        · rintro ⟨h1, h2'⟩
          rcases le_or_gt R (2 * a) with h | h
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨h, h2'⟩
      have hstep1 :
          ∫⁻ R in Set.Ioc a (2 * a), ENNReal.ofReal (1 / R) ≤
            ENNReal.ofReal (2 * Real.log ((2 * a) / a)) :=
        lintegral_inv_Ioc_le_step ha (by linarith) le_rfl
      have hpow' : b ≤ (2 : ℝ) ^ N * (2 * a) := by
        rw [pow_succ] at hpow
        linarith
      have hstep2 :
          ∫⁻ R in Set.Ioc (2 * a) b, ENNReal.ofReal (1 / R) ≤
            ENNReal.ofReal (2 * Real.log (b / (2 * a))) :=
        lintegral_inv_Ioc_le_aux N (by linarith) h2.le hpow'
      have hlog1_nn : 0 ≤ 2 * Real.log ((2 * a) / a) := by
        have h1 : 1 ≤ (2 * a) / a := (one_le_div ha).mpr (by linarith)
        exact mul_nonneg (by norm_num) (Real.log_nonneg h1)
      have hlog2_nn : 0 ≤ 2 * Real.log (b / (2 * a)) := by
        have h1 : 1 ≤ b / (2 * a) := (one_le_div (by linarith)).mpr h2.le
        exact mul_nonneg (by norm_num) (Real.log_nonneg h1)
      calc
        ∫⁻ R in Set.Ioc a b, ENNReal.ofReal (1 / R)
            ≤ (∫⁻ R in Set.Ioc a (2 * a), ENNReal.ofReal (1 / R)) +
              (∫⁻ R in Set.Ioc (2 * a) b, ENNReal.ofReal (1 / R)) := by
              rw [← hunion]
              exact lintegral_union_le_aux _ _ _
        _ ≤ ENNReal.ofReal (2 * Real.log ((2 * a) / a)) +
              ENNReal.ofReal (2 * Real.log (b / (2 * a))) := add_le_add hstep1 hstep2
        _ = ENNReal.ofReal (2 * Real.log ((2 * a) / a) + 2 * Real.log (b / (2 * a))) :=
              (ENNReal.ofReal_add hlog1_nn hlog2_nn).symm
        _ = ENNReal.ofReal (2 * Real.log (b / a)) := by
              congr 1
              have hne1 : (2 * a) / a ≠ 0 := ne_of_gt (div_pos (by linarith) ha)
              have hne2 : b / (2 * a) ≠ 0 := ne_of_gt (div_pos (lt_trans (by linarith) h2) (by linarith))
              have hmul : ((2 * a) / a) * (b / (2 * a)) = b / a := by
                field_simp [ha.ne']
              rw [← mul_add, ← Real.log_mul hne1 hne2, hmul]

private lemma lintegral_inv_Ioc_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ R in Set.Ioc a b, ENNReal.ofReal (1 / R) ≤ ENNReal.ofReal (2 * Real.log (b / a)) := by
  let N : ℕ := Nat.ceil (b / a)
  have hba : b / a ≤ (2 : ℝ) ^ N := le_trans (Nat.le_ceil (b / a)) (nat_le_two_pow N)
  have hpow : b ≤ (2 : ℝ) ^ N * a := (div_le_iff₀ ha).mp hba
  exact lintegral_inv_Ioc_le_aux N ha hab hpow

private noncomputable def natEnum (S : Set ℕ) (hS : ∀ n : ℕ, ∃ m, n ≤ m ∧ m ∈ S) : ℕ → ℕ
  | 0 => @Nat.find (fun m => 0 ≤ m ∧ m ∈ S) (Classical.decPred _) (hS 0)
  | j + 1 =>
      @Nat.find (fun m => natEnum S hS j + 1 ≤ m ∧ m ∈ S) (Classical.decPred _)
        (hS (natEnum S hS j + 1))

private lemma natEnum_mem (S : Set ℕ) (hS : ∀ n : ℕ, ∃ m, n ≤ m ∧ m ∈ S) (j : ℕ) :
    natEnum S hS j ∈ S := by
  cases j with
  | zero =>
    letI : DecidablePred (fun m => 0 ≤ m ∧ m ∈ S) := Classical.decPred _
    exact (Nat.find_spec (hS 0)).2
  | succ j =>
    letI : DecidablePred (fun m => natEnum S hS j + 1 ≤ m ∧ m ∈ S) := Classical.decPred _
    exact (Nat.find_spec (hS (natEnum S hS j + 1))).2

private lemma natEnum_lt_succ (S : Set ℕ) (hS : ∀ n : ℕ, ∃ m, n ≤ m ∧ m ∈ S) (j : ℕ) :
    natEnum S hS j < natEnum S hS (j + 1) := by
  letI : DecidablePred (fun m => natEnum S hS j + 1 ≤ m ∧ m ∈ S) := Classical.decPred _
  exact Nat.lt_of_succ_le (Nat.find_spec (hS (natEnum S hS j + 1))).1

private lemma natEnum_strictMono (S : Set ℕ) (hS : ∀ n : ℕ, ∃ m, n ≤ m ∧ m ∈ S) :
    StrictMono (natEnum S hS) :=
  strictMono_nat_of_lt_succ (natEnum_lt_succ S hS)

private lemma natEnum_ge (S : Set ℕ) (hS : ∀ n : ℕ, ∃ m, n ≤ m ∧ m ∈ S) (n : ℕ) :
    n ≤ natEnum S hS n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hlt := natEnum_lt_succ S hS n
    omega

private lemma natEnum_surj_aux (S : Set ℕ) (hS : ∀ n : ℕ, ∃ m, n ≤ m ∧ m ∈ S) :
    ∀ n m : ℕ, m ∈ S → m ≤ natEnum S hS n → ∃ j ≤ n, natEnum S hS j = m := by
  intro n
  induction n with
  | zero =>
    intro m hm hle
    letI : DecidablePred (fun x => 0 ≤ x ∧ x ∈ S) := Classical.decPred _
    have hmin : natEnum S hS 0 ≤ m := Nat.find_min' (hS 0) ⟨Nat.zero_le m, hm⟩
    exact ⟨0, le_rfl, le_antisymm hmin hle⟩
  | succ n ih =>
    intro m hm hle
    by_cases h : m ≤ natEnum S hS n
    · obtain ⟨j, hj, heq⟩ := ih m hm h
      exact ⟨j, Nat.le_succ_of_le hj, heq⟩
    · have hgt : natEnum S hS n + 1 ≤ m := by omega
      letI : DecidablePred (fun x => natEnum S hS n + 1 ≤ x ∧ x ∈ S) := Classical.decPred _
      have hmin : natEnum S hS (n + 1) ≤ m :=
        Nat.find_min' (hS (natEnum S hS n + 1)) ⟨hgt, hm⟩
      exact ⟨n + 1, le_rfl, le_antisymm hmin hle⟩

private lemma natEnum_surj (S : Set ℕ) (hS : ∀ n : ℕ, ∃ m, n ≤ m ∧ m ∈ S)
    {m : ℕ} (hm : m ∈ S) : ∃ j : ℕ, natEnum S hS j = m := by
  obtain ⟨j, _, heq⟩ := natEnum_surj_aux S hS m m hm (natEnum_ge S hS m)
  exact ⟨j, heq⟩

private noncomputable def dyadicL (R_star : ℕ → ℝ) (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => Nat.floor (R_star (k (j + 1)) / (2 * (dyadicL R_star k j : ℝ))) * dyadicL R_star k j

namespace DyadicScales

variable {w : ℝ → ℝ} {K₀ : ℕ} (S : DyadicScales w K₀)

/-- Inner cutoff parameter `r_j := (1/2) (L_{j-1} / L_j)^{1/2}`. -/
noncomputable def r_j (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt ((S.L (j - 1) : ℝ) / (S.L j : ℝ))

/-- Inner Meyers radius `R_j^- := 2 r_j L_j = (L_{j-1} L_j)^{1/2}`. -/
noncomputable def R_minus (j : ℕ) : ℝ :=
  2 * S.r_j j * (S.L j : ℝ)

/-- Outer Meyers radius `R_j^+ := L_j / 8`. -/
noncomputable def R_plus (j : ℕ) : ℝ :=
  (S.L j : ℝ) / 8

/-- Scale separation ratio `ε_j := L_{j-1} / R_j^- = (L_{j-1} / L_j)^{1/2}`. -/
noncomputable def eps_j (j : ℕ) : ℝ :=
  Real.sqrt ((S.L (j - 1) : ℝ) / (S.L j : ℝ))

private lemma k_ge_21 (j : ℕ) (hj : 1 ≤ j) : 21 ≤ S.k j := by
  have h1 : 20 ≤ S.k_init := le_trans (le_max_left 20 K₀) S.hk_init_ge
  have h2 : S.k_init < S.k j := S.hk_gt j hj
  omega

private lemma k_ge_self (j : ℕ) (hj : 1 ≤ j) : j ≤ S.k j := by
  induction j with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      change 1 ≤ S.k 1
      have h21 := S.k_ge_21 1 le_rfl
      omega
    | succ m =>
      have h1 : m + 1 ≤ S.k (m + 1) := ih (Nat.succ_pos m)
      have hlt : S.k (m + 1) < S.k (m + 1 + 1) := S.hk_mono (m + 1) (Nat.succ_pos m)
      omega

private lemma two_rpow_half_sub_one_ge (j : ℕ) (hj : 1 ≤ j) :
    (512 : ℝ) ≤ (2 : ℝ) ^ ((S.k j : ℝ) / 2 - 1) := by
  have hk21 : (21 : ℝ) ≤ (S.k j : ℝ) := by exact_mod_cast S.k_ge_21 j hj
  have hexp : (9 : ℝ) ≤ (S.k j : ℝ) / 2 - 1 := by linarith
  calc
    (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) := by norm_num
    _ = (2 : ℝ) ^ (9 : ℝ) := (Real.rpow_natCast 2 9).symm
    _ ≤ (2 : ℝ) ^ ((S.k j : ℝ) / 2 - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

private lemma ratio_gt_1024 (j : ℕ) (hj : 1 ≤ j) :
    (1024 : ℝ) < (S.L j : ℝ) / (S.L (j - 1) : ℝ) := by
  have hu : (512 : ℝ) ≤ (2 : ℝ) ^ ((S.k j : ℝ) / 2 - 1) := S.two_rpow_half_sub_one_ge j hj
  have hpow2 : (2 : ℝ) ^ ((S.k j : ℝ) / 2) = 2 * (2 : ℝ) ^ ((S.k j : ℝ) / 2 - 1) := by
    calc
      (2 : ℝ) ^ ((S.k j : ℝ) / 2)
          = (2 : ℝ) ^ ((1 : ℝ) + ((S.k j : ℝ) / 2 - 1)) := by congr 1; ring
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((S.k j : ℝ) / 2 - 1) :=
          Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _
      _ = 2 * (2 : ℝ) ^ ((S.k j : ℝ) / 2 - 1) := by rw [Real.rpow_one]
  have h13 : (13 : ℝ) ≤ (2 : ℝ) ^ ((S.k j : ℝ) / 2) := by linarith
  have hexp13 : (8192 : ℝ) ≤ Real.exp ((2 : ℝ) ^ ((S.k j : ℝ) / 2)) := by
    calc
      (8192 : ℝ) = (2 : ℝ) ^ (13 : ℕ) := by norm_num
      _ ≤ Real.exp ((13 : ℕ) : ℝ) := two_pow_le_exp 13
      _ ≤ Real.exp ((2 : ℝ) ^ ((S.k j : ℝ) / 2)) := Real.exp_le_exp.mpr (by simpa using h13)
  linarith [S.hL_ratio j hj]

/-- `R_minus j = sqrt (L (j-1) * L j)` for `j ≥ 1`. -/
theorem R_minus_eq_sqrt (j : ℕ) (hj : 1 ≤ j) :
    S.R_minus j = Real.sqrt ((S.L (j - 1) : ℝ) * (S.L j : ℝ)) := by
  have _ := hj
  have ha : (0 : ℝ) ≤ (S.L (j - 1) : ℝ) := Nat.cast_nonneg _
  have hb : (0 : ℝ) < (S.L j : ℝ) := Nat.cast_pos.mpr (S.hL_pos j)
  have hsb : Real.sqrt (S.L j : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hb)
  unfold R_minus r_j
  rw [Real.sqrt_div ha, Real.sqrt_mul ha]
  have hsq : Real.sqrt (S.L j : ℝ) * Real.sqrt (S.L j : ℝ) = (S.L j : ℝ) :=
    Real.mul_self_sqrt hb.le
  calc
    2 * (1 / 2 * (Real.sqrt (S.L (j - 1) : ℝ) / Real.sqrt (S.L j : ℝ))) * (S.L j : ℝ)
        = (Real.sqrt (S.L (j - 1) : ℝ) / Real.sqrt (S.L j : ℝ)) *
            (Real.sqrt (S.L j : ℝ) * Real.sqrt (S.L j : ℝ)) := by
          rw [hsq]; ring
    _ = Real.sqrt (S.L (j - 1) : ℝ) * Real.sqrt (S.L j : ℝ) := by
          field_simp [hsb]

/-- `eps_j j = L (j-1) / R_minus j` and `r_j j = (1/2) * eps_j j`. -/
theorem eps_j_eq_ratio (j : ℕ) (hj : 1 ≤ j) :
    S.eps_j j = (S.L (j - 1) : ℝ) / S.R_minus j ∧ S.r_j j = (1 / 2 : ℝ) * S.eps_j j := by
  refine ⟨?_, rfl⟩
  have ha : (0 : ℝ) < (S.L (j - 1) : ℝ) := Nat.cast_pos.mpr (S.hL_pos (j - 1))
  have hb : (0 : ℝ) < (S.L j : ℝ) := Nat.cast_pos.mpr (S.hL_pos j)
  have hsa : Real.sqrt (S.L (j - 1) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
  have hsb : Real.sqrt (S.L j : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hb)
  rw [S.R_minus_eq_sqrt j hj, eps_j, Real.sqrt_div ha.le, Real.sqrt_mul ha.le,
    div_eq_div_iff hsb (mul_ne_zero hsa hsb)]
  have hsq : Real.sqrt (S.L (j - 1) : ℝ) * Real.sqrt (S.L (j - 1) : ℝ) = (S.L (j - 1) : ℝ) :=
    Real.mul_self_sqrt ha.le
  calc
    Real.sqrt (S.L (j - 1) : ℝ) * (Real.sqrt (S.L (j - 1) : ℝ) * Real.sqrt (S.L j : ℝ))
        = (Real.sqrt (S.L (j - 1) : ℝ) * Real.sqrt (S.L (j - 1) : ℝ)) * Real.sqrt (S.L j : ℝ) := by
          ring
    _ = (S.L (j - 1) : ℝ) * Real.sqrt (S.L j : ℝ) := by rw [hsq]

/-- Super-exponential decay (2.4) of `ε_j` and growth of `r_j L_j` (private helper). -/
private lemma eps_and_rL_bounds_aux (j : ℕ) (hj : 1 ≤ j) :
    S.eps_j j ≤ 2 * Real.exp (-(2 : ℝ) ^ ((S.k j : ℝ) / 2 - 1)) ∧
    (1 / 4 : ℝ) * Real.exp ((2 : ℝ) ^ ((S.k j : ℝ) / 2 - 1)) ≤ S.r_j j * (S.L j : ℝ) := by
  set u : ℝ := (2 : ℝ) ^ ((S.k j : ℝ) / 2 - 1)
  have ha : (0 : ℝ) < (S.L (j - 1) : ℝ) := Nat.cast_pos.mpr (S.hL_pos (j - 1))
  have hb : (0 : ℝ) < (S.L j : ℝ) := Nat.cast_pos.mpr (S.hL_pos j)
  have ha1 : (1 : ℝ) ≤ (S.L (j - 1) : ℝ) := by exact_mod_cast S.hL_pos (j - 1)
  have hpow2 : (2 : ℝ) ^ ((S.k j : ℝ) / 2) = u + u := by
    have h1 : (S.k j : ℝ) / 2 = 1 + ((S.k j : ℝ) / 2 - 1) := by ring
    dsimp only [u]
    rw [h1, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    ring
  have hrat : (1 / 4 : ℝ) * (Real.exp u * Real.exp u) ≤ (S.L j : ℝ) / (S.L (j - 1) : ℝ) := by
    have h := S.hL_ratio j hj
    rw [hpow2, Real.exp_add] at h
    exact h
  constructor
  · have hmul_a : (1 / 4 : ℝ) * (Real.exp u * Real.exp u) * (S.L (j - 1) : ℝ) ≤ (S.L j : ℝ) :=
      (le_div_iff₀ ha).mp hrat
    have hinv_cancel : (4 * Real.exp (-u) * Real.exp (-u)) *
        ((1 / 4 : ℝ) * (Real.exp u * Real.exp u)) = 1 := by
      have hc : Real.exp (-u) * Real.exp u = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc
        (4 * Real.exp (-u) * Real.exp (-u)) * ((1 / 4 : ℝ) * (Real.exp u * Real.exp u))
            = (Real.exp (-u) * Real.exp u) * (Real.exp (-u) * Real.exp u) := by ring
        _ = 1 := by rw [hc, mul_one]
    have hle_b : (S.L (j - 1) : ℝ) ≤
        (2 * Real.exp (-u)) * (2 * Real.exp (-u)) * (S.L j : ℝ) := by
      have hpos : (0 : ℝ) ≤ 4 * Real.exp (-u) * Real.exp (-u) := by positivity
      have hstep := mul_le_mul_of_nonneg_left hmul_a hpos
      have hEq1 : (4 * Real.exp (-u) * Real.exp (-u)) *
          ((1 / 4 : ℝ) * (Real.exp u * Real.exp u) * (S.L (j - 1) : ℝ)) = (S.L (j - 1) : ℝ) := by
        rw [← mul_assoc, hinv_cancel, one_mul]
      rw [hEq1] at hstep
      have hEq2 : (4 * Real.exp (-u) * Real.exp (-u)) * (S.L j : ℝ) =
          (2 * Real.exp (-u)) * (2 * Real.exp (-u)) * (S.L j : ℝ) := by ring
      rwa [hEq2] at hstep
    have hdiv : (S.L (j - 1) : ℝ) / (S.L j : ℝ) ≤ (2 * Real.exp (-u)) * (2 * Real.exp (-u)) :=
      (div_le_iff₀ hb).mpr hle_b
    calc
      S.eps_j j = Real.sqrt ((S.L (j - 1) : ℝ) / (S.L j : ℝ)) := rfl
      _ ≤ Real.sqrt ((2 * Real.exp (-u)) * (2 * Real.exp (-u))) := Real.sqrt_le_sqrt hdiv
      _ = 2 * Real.exp (-u) := Real.sqrt_mul_self (by positivity)
  · have hprod : (S.L j : ℝ) / (S.L (j - 1) : ℝ) ≤ (S.L (j - 1) : ℝ) * (S.L j : ℝ) := by
      have h1 : (S.L j : ℝ) / (S.L (j - 1) : ℝ) ≤ (S.L j : ℝ) := div_le_self hb.le ha1
      have h2 : (S.L j : ℝ) ≤ (S.L (j - 1) : ℝ) * (S.L j : ℝ) := by nlinarith
      exact le_trans h1 h2
    have hsq_le : ((1 / 2 : ℝ) * Real.exp u) * ((1 / 2 : ℝ) * Real.exp u) ≤
        (S.L (j - 1) : ℝ) * (S.L j : ℝ) := by
      have h1 : ((1 / 2 : ℝ) * Real.exp u) * ((1 / 2 : ℝ) * Real.exp u) =
          (1 / 4 : ℝ) * (Real.exp u * Real.exp u) := by ring
      rw [h1]
      exact le_trans hrat hprod
    have hsqrt : (1 / 2 : ℝ) * Real.exp u ≤ Real.sqrt ((S.L (j - 1) : ℝ) * (S.L j : ℝ)) := by
      calc
        (1 / 2 : ℝ) * Real.exp u
            = Real.sqrt (((1 / 2 : ℝ) * Real.exp u) * ((1 / 2 : ℝ) * Real.exp u)) :=
              (Real.sqrt_mul_self (by positivity)).symm
        _ ≤ Real.sqrt ((S.L (j - 1) : ℝ) * (S.L j : ℝ)) := Real.sqrt_le_sqrt hsq_le
    have hrL : S.r_j j * (S.L j : ℝ) = (1 / 2 : ℝ) * Real.sqrt ((S.L (j - 1) : ℝ) * (S.L j : ℝ)) := by
      rw [← S.R_minus_eq_sqrt j hj, R_minus]
      ring
    rw [hrL]
    linarith

/-- `0 < r_j < 2^{-100}` for every `j ≥ 1`. -/
theorem r_j_bounds (j : ℕ) (hj : 1 ≤ j) :
    0 < S.r_j j ∧ S.r_j j < (2 : ℝ) ^ (-(100 : ℤ)) := by
  have ha : (0 : ℝ) < (S.L (j - 1) : ℝ) := Nat.cast_pos.mpr (S.hL_pos (j - 1))
  have hb : (0 : ℝ) < (S.L j : ℝ) := Nat.cast_pos.mpr (S.hL_pos j)
  constructor
  · unfold r_j
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos ha hb))
  · set u : ℝ := (2 : ℝ) ^ ((S.k j : ℝ) / 2 - 1)
    have hu : (512 : ℝ) ≤ u := S.two_rpow_half_sub_one_ge j hj
    have heps : S.eps_j j ≤ 2 * Real.exp (-u) := (S.eps_and_rL_bounds_aux j hj).1
    have hr_le : S.r_j j ≤ Real.exp (-u) := by
      have h := (S.eps_j_eq_ratio j hj).2
      linarith
    have hpow_lt : (2 : ℝ) ^ (100 : ℕ) < Real.exp u := by
      calc
        (2 : ℝ) ^ (100 : ℕ) ≤ Real.exp ((100 : ℕ) : ℝ) := two_pow_le_exp 100
        _ < Real.exp u := Real.exp_lt_exp.mpr (by norm_num; linarith)
    have hmul_lt : Real.exp (-u) * (2 : ℝ) ^ (100 : ℕ) < 1 := by
      calc
        Real.exp (-u) * (2 : ℝ) ^ (100 : ℕ)
            < Real.exp (-u) * Real.exp u := mul_lt_mul_of_pos_left hpow_lt (Real.exp_pos (-u))
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (100 : ℕ) := by positivity
    have hexp_lt : Real.exp (-u) < (2 : ℝ) ^ (-(100 : ℤ)) := by
      have h : Real.exp (-u) < 1 / (2 : ℝ) ^ (100 : ℕ) := (lt_div_iff₀ h2pos).mpr hmul_lt
      have heq : (2 : ℝ) ^ (-(100 : ℤ)) = 1 / (2 : ℝ) ^ (100 : ℕ) := by
        calc
          (2 : ℝ) ^ (-(100 : ℤ)) = (2 : ℝ) ^ (-((100 : ℕ) : ℤ)) := rfl
          _ = (1 / 2 : ℝ) ^ (100 : ℕ) := two_zpow_neg_eq 100
          _ = 1 / (2 : ℝ) ^ (100 : ℕ) := by simp only [one_div, inv_pow]
      rwa [heq]
    exact lt_of_le_of_lt hr_le hexp_lt

/-- Strict nesting chain (2.3) of Lemma 2.1 for every `j ≥ 1`. -/
theorem nesting (j : ℕ) (hj : 1 ≤ j) :
    2 * (S.L (j - 1) : ℝ) < S.r_j j * (S.L j : ℝ) ∧
    S.r_j j * (S.L j : ℝ) = (1 / 2 : ℝ) * S.R_minus j ∧
    S.R_minus j < 2 * S.R_minus j ∧
    2 * S.R_minus j < (1 / 2 : ℝ) * S.R_plus j ∧
    (1 / 2 : ℝ) * S.R_plus j < S.R_plus j ∧
    S.R_plus j < 2 * S.R_plus j ∧
    2 * S.R_plus j = (1 / 4 : ℝ) * (S.L j : ℝ) ∧
    (S.L j : ℝ) < 2 * (S.L j : ℝ) ∧
    2 * (S.L j : ℝ) < S.r_j (j + 1) * (S.L (j + 1) : ℝ) := by
  have hfirst : ∀ m : ℕ, 1 ≤ m → 2 * (S.L (m - 1) : ℝ) < S.r_j m * (S.L m : ℝ) := by
    intro m hm
    have ha : (0 : ℝ) < (S.L (m - 1) : ℝ) := Nat.cast_pos.mpr (S.hL_pos (m - 1))
    have hb : (0 : ℝ) < (S.L m : ℝ) := Nat.cast_pos.mpr (S.hL_pos m)
    have hrat : (1024 : ℝ) < (S.L m : ℝ) / (S.L (m - 1) : ℝ) := S.ratio_gt_1024 m hm
    have hba : 1024 * (S.L (m - 1) : ℝ) < (S.L m : ℝ) := (lt_div_iff₀ ha).mp hrat
    have hsq : (4 * (S.L (m - 1) : ℝ)) * (4 * (S.L (m - 1) : ℝ)) <
        (S.L (m - 1) : ℝ) * (S.L m : ℝ) := by nlinarith
    have hsqrt : 4 * (S.L (m - 1) : ℝ) < Real.sqrt ((S.L (m - 1) : ℝ) * (S.L m : ℝ)) := by
      calc
        4 * (S.L (m - 1) : ℝ)
            = Real.sqrt ((4 * (S.L (m - 1) : ℝ)) * (4 * (S.L (m - 1) : ℝ))) :=
              (Real.sqrt_mul_self (by positivity)).symm
        _ < Real.sqrt ((S.L (m - 1) : ℝ) * (S.L m : ℝ)) :=
              Real.sqrt_lt_sqrt (by positivity) hsq
    have hrL : S.r_j m * (S.L m : ℝ) =
        (1 / 2 : ℝ) * Real.sqrt ((S.L (m - 1) : ℝ) * (S.L m : ℝ)) := by
      rw [← S.R_minus_eq_sqrt m hm, R_minus]
      ring
    linarith
  have ha : (0 : ℝ) < (S.L (j - 1) : ℝ) := Nat.cast_pos.mpr (S.hL_pos (j - 1))
  have hb : (0 : ℝ) < (S.L j : ℝ) := Nat.cast_pos.mpr (S.hL_pos j)
  have hRm_pos : 0 < S.R_minus j := by
    rw [S.R_minus_eq_sqrt j hj]
    exact Real.sqrt_pos.mpr (mul_pos ha hb)
  have hRp_pos : 0 < S.R_plus j := by
    unfold R_plus
    linarith
  have hRm_lt_Rp : 2 * S.R_minus j < (1 / 2 : ℝ) * S.R_plus j := by
    have hrat : (1024 : ℝ) < (S.L j : ℝ) / (S.L (j - 1) : ℝ) := S.ratio_gt_1024 j hj
    have hba : 1024 * (S.L (j - 1) : ℝ) < (S.L j : ℝ) := (lt_div_iff₀ ha).mp hrat
    have hsq : (S.L (j - 1) : ℝ) * (S.L j : ℝ) < ((S.L j : ℝ) / 32) * ((S.L j : ℝ) / 32) := by
      nlinarith
    have hsqrt : Real.sqrt ((S.L (j - 1) : ℝ) * (S.L j : ℝ)) < (S.L j : ℝ) / 32 := by
      calc
        Real.sqrt ((S.L (j - 1) : ℝ) * (S.L j : ℝ))
            < Real.sqrt (((S.L j : ℝ) / 32) * ((S.L j : ℝ) / 32)) :=
              Real.sqrt_lt_sqrt (by positivity) hsq
        _ = (S.L j : ℝ) / 32 := Real.sqrt_mul_self (by positivity)
    rw [S.R_minus_eq_sqrt j hj, R_plus]
    linarith
  refine ⟨hfirst j hj, ?_, ?_, hRm_lt_Rp, ?_, ?_, ?_, ?_, ?_⟩
  · unfold R_minus; ring
  · linarith
  · linarith
  · linarith
  · unfold R_plus; ring
  · linarith
  · simpa [Nat.add_sub_cancel] using hfirst (j + 1) (Nat.succ_pos j)

/-- Super-exponential decay (2.4) of `ε_j` and growth of `r_j L_j`. -/
theorem eps_and_rL_bounds (j : ℕ) (hj : 1 ≤ j) :
    S.eps_j j ≤ 2 * Real.exp (-(2 : ℝ) ^ ((S.k j : ℝ) / 2 - 1)) ∧
    (1 / 4 : ℝ) * Real.exp ((2 : ℝ) ^ ((S.k j : ℝ) / 2 - 1)) ≤ S.r_j j * (S.L j : ℝ) :=
  S.eps_and_rL_bounds_aux j hj

/-- Summability of `ε_j` and `2^{-k_j}`. -/
theorem summable_eps : Summable (fun j : ℕ => if 1 ≤ j then S.eps_j j else 0) := by
  have hq0 : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by positivity
  have hq1 : (Real.sqrt 2)⁻¹ < 1 := inv_sqrt_two_lt_one
  have hsum : Summable (fun j : ℕ => 4 * ((Real.sqrt 2)⁻¹) ^ j) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left 4
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hsum
  · split_ifs
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  · split_ifs with hj
    · set u : ℝ := (2 : ℝ) ^ ((S.k j : ℝ) / 2 - 1)
      have heps : S.eps_j j ≤ 2 * Real.exp (-u) := (S.eps_and_rL_bounds j hj).1
      have hkj : (j : ℝ) ≤ (S.k j : ℝ) := by exact_mod_cast S.k_ge_self j hj
      have hv_le_u : (2 : ℝ) ^ ((j : ℝ) / 2 - 1) ≤ u :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hv_eq : (2 : ℝ) ^ ((j : ℝ) / 2 - 1) = (Real.sqrt 2) ^ j / 2 := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, two_rpow_half_eq_sqrt_pow]
      have hsqrt_pos : (0 : ℝ) < (Real.sqrt 2) ^ j :=
        pow_pos (Real.sqrt_pos.mpr (by norm_num)) j
      have hv_le_exp : (Real.sqrt 2) ^ j / 2 ≤ Real.exp u := by
        calc
          (Real.sqrt 2) ^ j / 2 = (2 : ℝ) ^ ((j : ℝ) / 2 - 1) := hv_eq.symm
          _ ≤ u := hv_le_u
          _ ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hexp_inv : Real.exp (-u) ≤ 2 * ((Real.sqrt 2)⁻¹) ^ j := by
        have hmul : Real.exp (-u) * ((Real.sqrt 2) ^ j / 2) ≤ 1 := by
          calc
            Real.exp (-u) * ((Real.sqrt 2) ^ j / 2)
                ≤ Real.exp (-u) * Real.exp u :=
                  mul_le_mul_of_nonneg_left hv_le_exp (Real.exp_pos (-u)).le
            _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hdiv : Real.exp (-u) ≤ 1 / ((Real.sqrt 2) ^ j / 2) :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < (Real.sqrt 2) ^ j / 2)).mpr hmul
        have hrhs : 1 / ((Real.sqrt 2) ^ j / 2) = 2 * ((Real.sqrt 2)⁻¹) ^ j := by
          rw [inv_pow]
          field_simp [hsqrt_pos.ne']
        rwa [hrhs] at hdiv
      linarith
    · positivity

theorem summable_two_pow_neg_k :
    Summable (fun j : ℕ => if 1 ≤ j then (2 : ℝ) ^ (-(S.k j : ℤ)) else 0) := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) summable_geometric_two
  · split_ifs
    · positivity
    · exact le_rfl
  · split_ifs with hj
    · rw [two_zpow_neg_eq]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (S.k_ge_self j hj)
    · positivity

end DyadicScales

/-- **Lemma 2.1 (`lem:dyadic`)**: Existence of super-exponentially separated non-Dini dyadic
scales for any non-increasing positive non-Dini modulus `w` and any threshold `K₀`. -/
theorem exists_dyadicScales
    {w : ℝ → ℝ}
    (hw_pos : ∀ R : ℝ, 1 ≤ R → 0 < w R)
    (hw_anti : AntitoneOn w (Set.Ici 1))
    (hw_zero : Tendsto w atTop (𝓝 0))
    (hw_nonDini : (∫⁻ R in Set.Ici (1 : ℝ), ENNReal.ofReal (w R / R)) = ⊤)
    (K₀ : ℕ) :
    Nonempty (DyadicScales w K₀) := by
  -- Step 1: Choose k_init ≥ max 20 K₀ with 2^{-k_init} < w 1.
  have hw1 : 0 < w 1 := hw_pos 1 le_rfl
  have hpow_zero : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hpow_zero.eventually (Iio_mem_nhds hw1))
  let k_init : ℕ := max (max 20 K₀) N₀
  have hk_init_ge : max 20 K₀ ≤ k_init := le_max_left _ _
  have hk_init_20 : 20 ≤ k_init := le_trans (le_max_left 20 K₀) hk_init_ge
  have hk_init_w : (2 : ℝ) ^ (-(k_init : ℤ)) < w 1 := by
    rw [two_zpow_neg_eq]
    exact hN₀ k_init (le_max_right _ _)
  -- Step 2: Define level sets A k and thresholds R_star k.
  let A : ℕ → Set ℝ := fun k => {R : ℝ | 1 ≤ R ∧ (2 : ℝ) ^ (-(k : ℤ)) ≤ w R}
  let R_star : ℕ → ℝ := fun k => sSup (A k)
  have hA_one : ∀ k : ℕ, k_init ≤ k → (1 : ℝ) ∈ A k := by
    intro k hk
    refine ⟨le_rfl, le_trans ?_ hk_init_w.le⟩
    rw [two_zpow_neg_eq, two_zpow_neg_eq]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have hA_ne : ∀ k : ℕ, k_init ≤ k → (A k).Nonempty := fun k hk => ⟨1, hA_one k hk⟩
  have hA_bdd : ∀ k : ℕ, BddAbove (A k) := by
    intro k
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hw_zero.eventually (Iio_mem_nhds hpos))
    refine ⟨M, fun R hR => ?_⟩
    by_contra hlt
    push_neg at hlt
    exact not_lt_of_ge hR.2 (hM R hlt.le)
  have hR_ge_one : ∀ k : ℕ, k_init ≤ k → 1 ≤ R_star k := fun k hk =>
    le_csSup (hA_bdd k) (hA_one k hk)
  have hR_mono : ∀ k₁ k₂ : ℕ, k_init ≤ k₁ → k₁ ≤ k₂ → R_star k₁ ≤ R_star k₂ := by
    intro k₁ k₂ hk₁ hk12
    refine csSup_le_csSup (hA_bdd k₂) (hA_ne k₁ hk₁) fun R hR => ⟨hR.1, le_trans ?_ hR.2⟩
    rw [two_zpow_neg_eq, two_zpow_neg_eq]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk12
  have hR_unbdd : ∀ M : ℝ, ∃ n : ℕ, M ≤ R_star (k_init + n) := by
    intro M
    let M' : ℝ := max 1 M
    have h1M' : 1 ≤ M' := le_max_left 1 M
    have hwM' : 0 < w M' := hw_pos M' h1M'
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (hpow_zero.eventually (Iio_mem_nhds hwM'))
    refine ⟨n, le_trans (le_max_right 1 M) (le_csSup (hA_bdd (k_init + n)) ⟨h1M', ?_⟩)⟩
    rw [two_zpow_neg_eq]
    exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left n k_init))
      (hn n le_rfl).le
  have hw_gt : ∀ k : ℕ, k_init ≤ k → ∀ R : ℝ, R_star k < R → w R < (2 : ℝ) ^ (-(k : ℤ)) := by
    intro k hk R hR
    by_contra hle
    push_neg at hle
    have h1R : 1 ≤ R := le_trans (hR_ge_one k hk) hR.le
    exact not_lt_of_ge (le_csSup (hA_bdd k) ⟨h1R, hle⟩) hR
  have hw_lt : ∀ k : ℕ, k_init ≤ k → ∀ R : ℝ, 1 ≤ R → R < R_star k →
      (2 : ℝ) ^ (-(k : ℤ)) ≤ w R := by
    intro k hk R h1R hR
    obtain ⟨R', hR'mem, hRR'⟩ := exists_lt_of_lt_csSup (hA_ne k hk) hR
    exact le_trans hR'mem.2 (hw_anti h1R hR'mem.1 hRR'.le)
  -- Step 3: Show ∑_{n} 2^{-(k_init + n + 1)} log(R_star(k_init + n + 1) / R_star(k_init + n)) diverges.
  let a : ℕ → ℝ := fun n => R_star (k_init + n)
  have ha_ge_one : ∀ n : ℕ, 1 ≤ a n := fun n => hR_ge_one (k_init + n) (Nat.le_add_right _ _)
  have ha_mono : ∀ n : ℕ, a n ≤ a (n + 1) := fun n =>
    hR_mono (k_init + n) (k_init + (n + 1)) (Nat.le_add_right _ _) (by omega)
  let t : ℕ → ℝ := fun n =>
    (2 : ℝ) ^ (-((k_init + n + 1 : ℕ) : ℤ)) * Real.log (a (n + 1) / a n)
  have ht_nonneg : ∀ n : ℕ, 0 ≤ t n := by
    intro n
    have han_pos : 0 < a n := lt_of_lt_of_le zero_lt_one (ha_ge_one n)
    have hdiv : 1 ≤ a (n + 1) / a n := (one_le_div han_pos).mpr (ha_mono n)
    exact mul_nonneg (by positivity) (Real.log_nonneg hdiv)
  have h_init_le :
      ∫⁻ R in Set.Icc (1 : ℝ) (a 0), ENNReal.ofReal (w R / R) ≤
        ∫⁻ _R in Set.Icc (1 : ℝ) (a 0), ENNReal.ofReal (w 1) := by
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun R hR => ?_)
    apply ENNReal.ofReal_le_ofReal
    have hwR : w R ≤ w 1 := hw_anti le_rfl hR.1 hR.1
    have hdiv : w R / R ≤ w R := div_le_self (hw_pos R hR.1).le hR.1
    linarith
  have h_init_ne_top :
      ∫⁻ R in Set.Icc (1 : ℝ) (a 0), ENNReal.ofReal (w R / R) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt h_init_le ?_)
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have h_tail_top : ∫⁻ R in Set.Ioi (a 0), ENNReal.ofReal (w R / R) = ⊤ := by
    have hunion : Set.Icc (1 : ℝ) (a 0) ∪ Set.Ioi (a 0) = Set.Ici (1 : ℝ) := by
      ext R
      simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ici]
      constructor
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · linarith [ha_ge_one 0]
      · intro h1
        rcases le_or_gt R (a 0) with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr h
    have hsplit :
        ∫⁻ R in Set.Ici (1 : ℝ), ENNReal.ofReal (w R / R) ≤
          (∫⁻ R in Set.Icc (1 : ℝ) (a 0), ENNReal.ofReal (w R / R)) +
          (∫⁻ R in Set.Ioi (a 0), ENNReal.ofReal (w R / R)) := by
      rw [← hunion]
      exact lintegral_union_le_aux _ _ _
    by_contra hne
    have hsum_ne :
        (∫⁻ R in Set.Icc (1 : ℝ) (a 0), ENNReal.ofReal (w R / R)) +
        (∫⁻ R in Set.Ioi (a 0), ENNReal.ofReal (w R / R)) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨h_init_ne_top, hne⟩
    rw [hw_nonDini] at hsplit
    exact hsum_ne (top_unique hsplit)
  have h_cover : Set.Ioi (a 0) ⊆ ⋃ n : ℕ, Set.Ioc (a n) (a (n + 1)) := by
    intro R hR
    have hex : ∃ m : ℕ, R ≤ a m := hR_unbdd R
    letI : DecidablePred (fun m : ℕ => R ≤ a m) := Classical.decPred _
    let m := Nat.find hex
    have hm_le : R ≤ a m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := by
      intro h0
      rw [h0] at hm_le
      exact not_lt_of_ge hm_le hR
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hn_lt : a n < R := by
      by_contra hle
      push_neg at hle
      have hmin : m ≤ n := Nat.find_min' hex hle
      omega
    rw [hn] at hm_le
    exact Set.mem_iUnion.mpr ⟨n, hn_lt, hm_le⟩
  have h_piece : ∀ n : ℕ,
      ∫⁻ R in Set.Ioc (a n) (a (n + 1)), ENNReal.ofReal (w R / R) ≤
        ENNReal.ofReal (4 * t n) := by
    intro n
    have han_pos : 0 < a n := lt_of_lt_of_le zero_lt_one (ha_ge_one n)
    have han_le : a n ≤ a (n + 1) := ha_mono n
    have hmeas : Measurable (fun R : ℝ => ENNReal.ofReal (1 / R)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.div measurable_id)
    have h1 :
        ∫⁻ R in Set.Ioc (a n) (a (n + 1)), ENNReal.ofReal (w R / R) ≤
          ∫⁻ R in Set.Ioc (a n) (a (n + 1)),
            ENNReal.ofReal ((2 : ℝ) ^ (-((k_init + n : ℕ) : ℤ))) * ENNReal.ofReal (1 / R) := by
      refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun R hR => ?_)
      have hRpos : 0 < R := lt_trans han_pos hR.1
      have hwR : w R < (2 : ℝ) ^ (-((k_init + n : ℕ) : ℤ)) :=
        hw_gt (k_init + n) (Nat.le_add_right _ _) R hR.1
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hdiv : w R / R = w R * (1 / R) := by ring
      rw [hdiv]
      exact mul_le_mul_of_nonneg_right hwR.le (by positivity)
    calc
      ∫⁻ R in Set.Ioc (a n) (a (n + 1)), ENNReal.ofReal (w R / R)
          ≤ ∫⁻ R in Set.Ioc (a n) (a (n + 1)),
              ENNReal.ofReal ((2 : ℝ) ^ (-((k_init + n : ℕ) : ℤ))) * ENNReal.ofReal (1 / R) := h1
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-((k_init + n : ℕ) : ℤ))) *
            ∫⁻ R in Set.Ioc (a n) (a (n + 1)), ENNReal.ofReal (1 / R) :=
          lintegral_const_mul _ hmeas
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((k_init + n : ℕ) : ℤ))) *
            ENNReal.ofReal (2 * Real.log (a (n + 1) / a n)) :=
          mul_le_mul_of_nonneg_left (lintegral_inv_Ioc_le han_pos han_le) zero_le
      _ = ENNReal.ofReal (4 * t n) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only [t]
          rw [two_zpow_neg_eq, two_zpow_neg_eq, pow_succ]
          ring
  have h_tsum_top : (∑' n : ℕ, ENNReal.ofReal (4 * t n)) = ⊤ := by
    refine top_unique ?_
    calc
      (⊤ : ENNReal) = ∫⁻ R in Set.Ioi (a 0), ENNReal.ofReal (w R / R) := h_tail_top.symm
      _ ≤ ∫⁻ R in ⋃ n : ℕ, Set.Ioc (a n) (a (n + 1)), ENNReal.ofReal (w R / R) :=
          lintegral_mono_set h_cover
      _ ≤ ∑' n : ℕ, ∫⁻ R in Set.Ioc (a n) (a (n + 1)), ENNReal.ofReal (w R / R) :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (4 * t n) := ENNReal.tsum_le_tsum h_piece
  have h_t_unbdd : ∀ B : ℝ, ∃ N : ℕ, B ≤ ∑ n ∈ Finset.range N, t n := by
    intro B
    by_contra h
    push_neg at h
    have hB : ∀ s : Finset ℕ,
        ∑ n ∈ s, ENNReal.ofReal (4 * t n) ≤ ENNReal.ofReal (4 * max 0 B) := by
      intro s
      let N := s.sup id + 1
      have hsub : s ⊆ Finset.range N := by
        intro x hx
        rw [Finset.mem_range]
        have hle : x ≤ s.sup id := Finset.le_sup (f := id) hx
        omega
      calc
        ∑ n ∈ s, ENNReal.ofReal (4 * t n)
            ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal (4 * t n) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => zero_le)
        _ = ENNReal.ofReal (∑ n ∈ Finset.range N, 4 * t n) :=
              (ENNReal.ofReal_sum_of_nonneg (fun n _ => by linarith [ht_nonneg n])).symm
        _ ≤ ENNReal.ofReal (4 * max 0 B) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [← Finset.mul_sum]
              linarith [h N, le_max_right (0 : ℝ) B]
    have hle_top : (∑' n : ℕ, ENNReal.ofReal (4 * t n)) ≤ ENNReal.ofReal (4 * max 0 B) := by
      rw [ENNReal.tsum_eq_iSup_sum]
      exact iSup_le hB
    rw [h_tsum_top] at hle_top
    exact not_lt_of_ge hle_top ENNReal.ofReal_lt_top
  -- Step 4: Filter to the super-exponential jump set S_set.
  let S_set : Set ℕ :=
    {m : ℕ | k_init < m ∧ (2 : ℝ) ^ ((m : ℝ) / 2) ≤ Real.log (R_star m / R_star (m - 1))}
  letI : DecidablePred (· ∈ S_set) := Classical.decPred _
  have h_bad_le : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, if k_init + n + 1 ∉ S_set then t n else 0) ≤
        1 / (1 - (Real.sqrt 2)⁻¹) := by
    intro N
    have hq0 : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by positivity
    have hq1 : (Real.sqrt 2)⁻¹ < 1 := inv_sqrt_two_lt_one
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (geom_sum_le_one_div hq0 hq1 N)
    by_cases h : k_init + n + 1 ∉ S_set
    · rw [if_pos h]
      have hnot : ¬ (2 : ℝ) ^ (((k_init + n + 1 : ℕ) : ℝ) / 2) ≤
          Real.log (R_star (k_init + n + 1) / R_star (k_init + n + 1 - 1)) := by
        intro hle
        exact h ⟨by omega, hle⟩
      push_neg at hnot
      have hlog_le : Real.log (a (n + 1) / a n) ≤ (2 : ℝ) ^ (((k_init + n + 1 : ℕ) : ℝ) / 2) := by
        dsimp only [a]
        rw [Nat.add_sub_cancel] at hnot
        rw [← Nat.add_assoc]
        exact hnot.le
      calc
        t n = (2 : ℝ) ^ (-((k_init + n + 1 : ℕ) : ℤ)) * Real.log (a (n + 1) / a n) := rfl
        _ ≤ (2 : ℝ) ^ (-((k_init + n + 1 : ℕ) : ℤ)) *
              (2 : ℝ) ^ (((k_init + n + 1 : ℕ) : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = (Real.sqrt 2)⁻¹ ^ (k_init + n + 1) := two_zpow_neg_mul_rpow_half (k_init + n + 1)
        _ ≤ (Real.sqrt 2)⁻¹ ^ n :=
            pow_le_pow_of_le_one hq0 hq1.le (by omega)
    · rw [if_neg h]
      exact pow_nonneg hq0 n
  have h_good_unbdd : ∀ B : ℝ, ∃ N : ℕ,
      B ≤ ∑ n ∈ Finset.range N, if k_init + n + 1 ∈ S_set then t n else 0 := by
    intro B
    obtain ⟨N, hN⟩ := h_t_unbdd (B + 1 / (1 - (Real.sqrt 2)⁻¹))
    refine ⟨N, ?_⟩
    have hsplit :
        ∑ n ∈ Finset.range N, t n =
          (∑ n ∈ Finset.range N, if k_init + n + 1 ∈ S_set then t n else 0) +
          (∑ n ∈ Finset.range N, if k_init + n + 1 ∉ S_set then t n else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : k_init + n + 1 ∈ S_set
      · rw [if_pos h, if_neg (not_not.mpr h), add_zero]
      · rw [if_neg h, if_pos h, zero_add]
    linarith [h_bad_le N]
  have hS_unbdd : ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ m ∈ S_set := by
    by_contra h
    push_neg at h
    obtain ⟨M, hM⟩ := h
    obtain ⟨N, hN⟩ := h_good_unbdd ((∑ n ∈ Finset.range M, t n) + 1)
    let K := max N M
    have h1 : (∑ n ∈ Finset.range N, if k_init + n + 1 ∈ S_set then t n else 0) ≤
        ∑ n ∈ Finset.range K, if k_init + n + 1 ∈ S_set then t n else 0 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left N M)) ?_
      intro n _ _
      split_ifs
      · exact ht_nonneg n
      · exact le_rfl
    have h2 : (∑ n ∈ Finset.range M, if k_init + n + 1 ∈ S_set then t n else 0) =
        ∑ n ∈ Finset.range K, if k_init + n + 1 ∈ S_set then t n else 0 := by
      refine Finset.sum_subset (Finset.range_mono (le_max_right N M)) ?_
      intro n _ hnM
      rw [Finset.mem_range] at hnM
      exact if_neg (hM (k_init + n + 1) (by omega))
    have h3 : (∑ n ∈ Finset.range M, if k_init + n + 1 ∈ S_set then t n else 0) ≤
        ∑ n ∈ Finset.range M, t n := by
      refine Finset.sum_le_sum fun n _ => ?_
      split_ifs
      · exact le_rfl
      · exact ht_nonneg n
    linarith
  -- Step 5: Enumerate S_set strictly increasingly as k (j) for j ≥ 1.
  let k : ℕ → ℕ := fun j => if j = 0 then 0 else natEnum S_set hS_unbdd (j - 1)
  have hk_mem : ∀ j : ℕ, 1 ≤ j → k j ∈ S_set := by
    intro j hj
    dsimp only [k]
    rw [if_neg (by omega)]
    exact natEnum_mem S_set hS_unbdd (j - 1)
  have hk_gt : ∀ j : ℕ, 1 ≤ j → k_init < k j := fun j hj => (hk_mem j hj).1
  have hk_jump : ∀ j : ℕ, 1 ≤ j →
      (2 : ℝ) ^ ((k j : ℝ) / 2) ≤ Real.log (R_star (k j) / R_star (k j - 1)) :=
    fun j hj => (hk_mem j hj).2
  have hk_mono : ∀ j : ℕ, 1 ≤ j → k j < k (j + 1) := by
    intro j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    dsimp only [k]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact natEnum_lt_succ S_set hS_unbdd i
  have hk_inj : ∀ {x y : ℕ}, 1 ≤ x → 1 ≤ y → k x = k y → x = y := by
    intro x y hx hy hxy
    obtain ⟨x', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    obtain ⟨y', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
    dsimp only [k] at hxy
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hxy
    have := (natEnum_strictMono S_set hS_unbdd).injective hxy
    omega
  have hk_ge_j : ∀ i : ℕ, i + 1 ≤ natEnum S_set hS_unbdd i := by
    intro i
    induction i with
    | zero =>
      have h0 : k_init < natEnum S_set hS_unbdd 0 := (natEnum_mem S_set hS_unbdd 0).1
      omega
    | succ i ih =>
      have hlt := natEnum_lt_succ S_set hS_unbdd i
      omega
  -- Show ∑_{j=1}^J 2^{-k_j} log(R_star(k_j) / R_star(k_j - 1)) → ∞.
  let g : ℕ → ℝ := fun m => (2 : ℝ) ^ (-(m : ℤ)) * Real.log (R_star m / R_star (m - 1))
  have hg_nonneg : ∀ m : ℕ, k_init < m → 0 ≤ g m := by
    intro m hm
    have hpos : 0 < R_star (m - 1) := lt_of_lt_of_le zero_lt_one (hR_ge_one (m - 1) (by omega))
    have hle : R_star (m - 1) ≤ R_star m := hR_mono (m - 1) m (by omega) (by omega)
    exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hpos).mpr hle))
  have h_S_sum_unbdd : ∀ B : ℝ, ∃ J : ℕ, B ≤ ∑ j ∈ Finset.Icc 1 J, g (k j) := by
    intro B
    obtain ⟨N, hN⟩ := h_good_unbdd B
    refine ⟨k_init + N, le_trans hN ?_⟩
    let F : Finset ℕ := (Finset.range N).filter (fun n => k_init + n + 1 ∈ S_set)
    have h1 : (∑ n ∈ Finset.range N, if k_init + n + 1 ∈ S_set then t n else 0) =
        ∑ n ∈ F, g (k_init + n + 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : k_init + n + 1 ∈ S_set
      · rw [if_pos h, if_pos h]
        dsimp only [t, g, a]
        rw [Nat.add_sub_cancel, ← Nat.add_assoc]
      · rw [if_neg h, if_neg h]
    have h2 : ∑ n ∈ F, g (k_init + n + 1) =
        ∑ m ∈ F.image (fun n => k_init + n + 1), g m := by
      symm
      exact Finset.sum_image fun x _ y _ hxy => by omega
    have hsub : F.image (fun n => k_init + n + 1) ⊆ (Finset.Icc 1 (k_init + N)).image k := by
      intro m hm
      rw [Finset.mem_image] at hm ⊢
      obtain ⟨n, hnF, rfl⟩ := hm
      rw [Finset.mem_filter, Finset.mem_range] at hnF
      obtain ⟨i, hi⟩ := natEnum_surj S_set hS_unbdd hnF.2
      refine ⟨i + 1, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        have hi_le := hk_ge_j i
        omega
      · dsimp only [k]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact hi
    have h3 : ∑ m ∈ F.image (fun n => k_init + n + 1), g m ≤
        ∑ m ∈ (Finset.Icc 1 (k_init + N)).image k, g m := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
      rw [Finset.mem_image] at hm
      obtain ⟨j, hj, rfl⟩ := hm
      rw [Finset.mem_Icc] at hj
      exact hg_nonneg (k j) (hk_gt j hj.1)
    have h4 : ∑ m ∈ (Finset.Icc 1 (k_init + N)).image k, g m =
        ∑ j ∈ Finset.Icc 1 (k_init + N), g (k j) := by
      refine Finset.sum_image fun x hx y hy hxy => ?_
      rw [Finset.mem_coe, Finset.mem_Icc] at hx hy
      exact hk_inj hx.1 hy.1 hxy
    linarith
  -- Step 6: Construct L_j = dyadicL R_star k j and verify all properties.
  let L : ℕ → ℕ := dyadicL R_star k
  have hk_exp_ge : ∀ j : ℕ, 1 ≤ j →
      (8192 : ℝ) ≤ Real.exp ((2 : ℝ) ^ ((k j : ℝ) / 2)) := by
    intro j hj
    have hk21 : 21 ≤ k j := by have := hk_gt j hj; omega
    have hk21' : (21 : ℝ) ≤ (k j : ℝ) := by exact_mod_cast hk21
    have h10 : (10 : ℝ) ≤ (k j : ℝ) / 2 := by linarith
    have h1024 : (1024 : ℝ) ≤ (2 : ℝ) ^ ((k j : ℝ) / 2) := by
      calc
        (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
        _ = (2 : ℝ) ^ (10 : ℝ) := (Real.rpow_natCast 2 10).symm
        _ ≤ (2 : ℝ) ^ ((k j : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h10
    calc
      (8192 : ℝ) = (2 : ℝ) ^ (13 : ℕ) := by norm_num
      _ ≤ Real.exp ((13 : ℕ) : ℝ) := two_pow_le_exp 13
      _ ≤ Real.exp ((2 : ℝ) ^ ((k j : ℝ) / 2)) := Real.exp_le_exp.mpr (by norm_num; linarith)
  have hR_jump_exp : ∀ j : ℕ, 1 ≤ j →
      Real.exp ((2 : ℝ) ^ ((k j : ℝ) / 2)) ≤ R_star (k j) / R_star (k j - 1) := by
    intro j hj
    have hpos1 : 0 < R_star (k j) := lt_of_lt_of_le zero_lt_one (hR_ge_one (k j) (hk_gt j hj).le)
    have hpos2 : 0 < R_star (k j - 1) :=
      lt_of_lt_of_le zero_lt_one (hR_ge_one (k j - 1) (by have := hk_gt j hj; omega))
    exact (Real.le_log_iff_exp_le (div_pos hpos1 hpos2)).mp (hk_jump j hj)
  have hL_inv : ∀ j : ℕ, 0 < L j ∧ (1 ≤ j → (L j : ℝ) ≤ R_star (k j) / 2) := by
    intro j
    induction j with
    | zero =>
      exact ⟨Nat.zero_lt_one, fun h => by omega⟩
    | succ j ih =>
      obtain ⟨hLj_pos, hLj_ub⟩ := ih
      have hLj_rpos : (0 : ℝ) < (L j : ℝ) := Nat.cast_pos.mpr hLj_pos
      let q : ℝ := R_star (k (j + 1)) / (2 * (L j : ℝ))
      have hq_lb : (1 / 2 : ℝ) * Real.exp ((2 : ℝ) ^ ((k (j + 1) : ℝ) / 2)) ≤ q := by
        cases j with
        | zero =>
          have hL0 : (L 0 : ℝ) = 1 := by simp [L, dyadicL]
          have h1R : 1 ≤ R_star (k 1 - 1) := hR_ge_one (k 1 - 1) (by have := hk_gt 1 le_rfl; omega)
          have hRpos : 0 ≤ R_star (k 1) := le_trans zero_le_one (hR_ge_one (k 1) (hk_gt 1 le_rfl).le)
          have h1 : Real.exp ((2 : ℝ) ^ ((k 1 : ℝ) / 2)) ≤ R_star (k 1) :=
            le_trans (hR_jump_exp 1 le_rfl) (div_le_self hRpos h1R)
          dsimp only [q]
          rw [hL0]
          linarith
        | succ i =>
          have hub : (L (i + 1) : ℝ) ≤ R_star (k (i + 1)) / 2 := hLj_ub (Nat.succ_pos i)
          have hle_R : 2 * (L (i + 1) : ℝ) ≤ R_star (k (i + 2) - 1) := by
            have h1 : 2 * (L (i + 1) : ℝ) ≤ R_star (k (i + 1)) := by linarith
            have hlt_k : k (i + 1) < k (i + 2) := hk_mono (i + 1) (Nat.succ_pos i)
            have h2 : R_star (k (i + 1)) ≤ R_star (k (i + 2) - 1) :=
              hR_mono (k (i + 1)) (k (i + 2) - 1) (hk_gt (i + 1) (Nat.succ_pos i)).le (by omega)
            exact le_trans h1 h2
          have hR_pos_prev : 0 < R_star (k (i + 2) - 1) :=
            lt_of_lt_of_le (by positivity) hle_R
          have hR_nn : 0 ≤ R_star (k (i + 2)) :=
            le_trans zero_le_one (hR_ge_one (k (i + 2)) (hk_gt (i + 2) (Nat.succ_pos _)).le)
          have hdiv_le : R_star (k (i + 2)) / R_star (k (i + 2) - 1) ≤ q := by
            dsimp only [q]
            rw [div_le_div_iff₀ hR_pos_prev (by positivity)]
            exact mul_le_mul_of_nonneg_left hle_R hR_nn
          have hexp_pos : 0 < Real.exp ((2 : ℝ) ^ ((k (i + 2) : ℝ) / 2)) := Real.exp_pos _
          linarith [hR_jump_exp (i + 2) (Nat.succ_pos _)]
      have hq_ge2 : 2 ≤ q := by linarith [hk_exp_ge (j + 1) (Nat.succ_pos j)]
      have hfl_ge2 : 2 ≤ Nat.floor q := Nat.le_floor (by norm_num; linarith)
      have hL_succ : L (j + 1) = Nat.floor q * L j := rfl
      refine ⟨?_, fun _ => ?_⟩
      · rw [hL_succ]
        exact Nat.mul_pos (by omega) hLj_pos
      · rw [hL_succ, Nat.cast_mul]
        have hfl_le : (Nat.floor q : ℝ) ≤ q := Nat.floor_le (by linarith)
        calc
          (Nat.floor q : ℝ) * (L j : ℝ) ≤ q * (L j : ℝ) :=
            mul_le_mul_of_nonneg_right hfl_le hLj_rpos.le
          _ = R_star (k (j + 1)) / 2 := by
            dsimp only [q]
            field_simp [hLj_rpos.ne']
  have hL_pos : ∀ j : ℕ, 0 < L j := fun j => (hL_inv j).1
  have hL_ub : ∀ j : ℕ, 1 ≤ j → (L j : ℝ) ≤ R_star (k j) / 2 := fun j hj => (hL_inv j).2 hj
  have hL_dvd : ∀ j : ℕ, 1 ≤ j → L (j - 1) ∣ L j := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact dvd_mul_left (L i) _
  have hL_ratio : ∀ j : ℕ, 1 ≤ j →
      (1 / 4 : ℝ) * Real.exp ((2 : ℝ) ^ ((k j : ℝ) / 2)) ≤ (L j : ℝ) / (L (j - 1) : ℝ) := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have hLi_rpos : (0 : ℝ) < (L i : ℝ) := Nat.cast_pos.mpr (hL_pos i)
    let q : ℝ := R_star (k (i + 1)) / (2 * (L i : ℝ))
    have hq_lb : (1 / 2 : ℝ) * Real.exp ((2 : ℝ) ^ ((k (i + 1) : ℝ) / 2)) ≤ q := by
      cases i with
      | zero =>
        have hL0 : (L 0 : ℝ) = 1 := by simp [L, dyadicL]
        have h1R : 1 ≤ R_star (k 1 - 1) := hR_ge_one (k 1 - 1) (by have := hk_gt 1 le_rfl; omega)
        have hRpos : 0 ≤ R_star (k 1) := le_trans zero_le_one (hR_ge_one (k 1) (hk_gt 1 le_rfl).le)
        have h1 : Real.exp ((2 : ℝ) ^ ((k 1 : ℝ) / 2)) ≤ R_star (k 1) :=
          le_trans (hR_jump_exp 1 le_rfl) (div_le_self hRpos h1R)
        dsimp only [q]
        rw [hL0]
        linarith
      | succ m =>
        have hub : (L (m + 1) : ℝ) ≤ R_star (k (m + 1)) / 2 := hL_ub (m + 1) (Nat.succ_pos m)
        have hlt_k : k (m + 1) < k (m + 2) := hk_mono (m + 1) (Nat.succ_pos m)
        have hle_R : 2 * (L (m + 1) : ℝ) ≤ R_star (k (m + 2) - 1) :=
          le_trans (by linarith)
            (hR_mono (k (m + 1)) (k (m + 2) - 1) (hk_gt (m + 1) (Nat.succ_pos m)).le (by omega))
        have hR_pos_prev : 0 < R_star (k (m + 2) - 1) := lt_of_lt_of_le (by positivity) hle_R
        have hR_nn : 0 ≤ R_star (k (m + 2)) :=
          le_trans zero_le_one (hR_ge_one (k (m + 2)) (hk_gt (m + 2) (Nat.succ_pos _)).le)
        have hdiv_le : R_star (k (m + 2)) / R_star (k (m + 2) - 1) ≤ q := by
          dsimp only [q]
          rw [div_le_div_iff₀ hR_pos_prev (by positivity)]
          exact mul_le_mul_of_nonneg_left hle_R hR_nn
        have hexp_pos : 0 < Real.exp ((2 : ℝ) ^ ((k (m + 2) : ℝ) / 2)) := Real.exp_pos _
        linarith [hR_jump_exp (m + 2) (Nat.succ_pos _)]
    have hq_ge2 : 2 ≤ q := by linarith [hk_exp_ge (i + 1) (Nat.succ_pos i)]
    have hrat_eq : (L (i + 1) : ℝ) / (L i : ℝ) = (Nat.floor q : ℝ) := by
      have hdef : L (i + 1) = Nat.floor q * L i := rfl
      rw [hdef, Nat.cast_mul, mul_div_cancel_right₀ _ hLi_rpos.ne']
    rw [hrat_eq]
    have hfl : q - 1 < (Nat.floor q : ℝ) := Nat.sub_one_lt_floor q
    linarith
  have hL_ratio_sharp : ∀ j : ℕ, 2 ≤ j →
      (R_star (k j) / R_star (k j - 1)) / 2 ≤ (L j : ℝ) / (L (j - 1) : ℝ) := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub]
    have hLm_rpos : (0 : ℝ) < (L (m + 1) : ℝ) := Nat.cast_pos.mpr (hL_pos (m + 1))
    let q : ℝ := R_star (k (m + 2)) / (2 * (L (m + 1) : ℝ))
    have hub : (L (m + 1) : ℝ) ≤ R_star (k (m + 1)) / 2 := hL_ub (m + 1) (Nat.succ_pos m)
    have hlt_k : k (m + 1) < k (m + 2) := hk_mono (m + 1) (Nat.succ_pos m)
    have hle_R : 2 * (L (m + 1) : ℝ) ≤ R_star (k (m + 2) - 1) :=
      le_trans (by linarith)
        (hR_mono (k (m + 1)) (k (m + 2) - 1) (hk_gt (m + 1) (Nat.succ_pos m)).le (by omega))
    have hR_pos_prev : 0 < R_star (k (m + 2) - 1) := lt_of_lt_of_le (by positivity) hle_R
    have hR_nn : 0 ≤ R_star (k (m + 2)) :=
      le_trans zero_le_one (hR_ge_one (k (m + 2)) (hk_gt (m + 2) (Nat.succ_pos _)).le)
    have hdiv_le : R_star (k (m + 2)) / R_star (k (m + 2) - 1) ≤ q := by
      dsimp only [q]
      rw [div_le_div_iff₀ hR_pos_prev (by positivity)]
      exact mul_le_mul_of_nonneg_left hle_R hR_nn
    have hq_ge2 : 2 ≤ q := by
      linarith [hk_exp_ge (m + 2) (Nat.succ_pos _), hR_jump_exp (m + 2) (Nat.succ_pos _)]
    have hrat_eq : (L (m + 2) : ℝ) / (L (m + 1) : ℝ) = (Nat.floor q : ℝ) := by
      have hdef : L (m + 2) = Nat.floor q * L (m + 1) := rfl
      rw [hdef, Nat.cast_mul, mul_div_cancel_right₀ _ hLm_rpos.ne']
    rw [hrat_eq]
    have hfl : q - 1 < (Nat.floor q : ℝ) := Nat.sub_one_lt_floor q
    linarith
  have hL_w : ∀ j : ℕ, 1 ≤ j → (2 : ℝ) ^ (-(k j : ℤ)) ≤ w (L j : ℝ) := by
    intro j hj
    have h1L : (1 : ℝ) ≤ (L j : ℝ) := by exact_mod_cast hL_pos j
    have hRpos : 0 < R_star (k j) := lt_of_lt_of_le zero_lt_one (hR_ge_one (k j) (hk_gt j hj).le)
    have hL_lt : (L j : ℝ) < R_star (k j) := by linarith [hL_ub j hj]
    exact hw_lt (k j) (hk_gt j hj).le (L j : ℝ) h1L hL_lt
  -- Step 7: Prove h_div_series.
  have h_log_ident : ∀ j : ℕ, 1 ≤ j →
      Real.log (((L j : ℝ) / 8) / Real.sqrt ((L (j - 1) : ℝ) * (L j : ℝ))) =
        Real.log ((L j : ℝ) / (L (j - 1) : ℝ)) / 2 - Real.log 8 := by
    intro j _
    have ha' : (0 : ℝ) < (L (j - 1) : ℝ) := Nat.cast_pos.mpr (hL_pos (j - 1))
    have hb' : (0 : ℝ) < (L j : ℝ) := Nat.cast_pos.mpr (hL_pos j)
    have hsa : Real.sqrt (L (j - 1) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha')
    have hsb : Real.sqrt (L j : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hb')
    have hsqb : Real.sqrt (L j : ℝ) * Real.sqrt (L j : ℝ) = (L j : ℝ) := Real.mul_self_sqrt hb'.le
    have harg : ((L j : ℝ) / 8) / Real.sqrt ((L (j - 1) : ℝ) * (L j : ℝ)) =
        Real.sqrt ((L j : ℝ) / (L (j - 1) : ℝ)) / 8 := by
      rw [Real.sqrt_mul ha'.le, Real.sqrt_div hb'.le]
      calc
        ((L j : ℝ) / 8) / (Real.sqrt (L (j - 1) : ℝ) * Real.sqrt (L j : ℝ))
            = (Real.sqrt (L j : ℝ) * Real.sqrt (L j : ℝ) / 8) /
                (Real.sqrt (L (j - 1) : ℝ) * Real.sqrt (L j : ℝ)) := by rw [hsqb]
        _ = (Real.sqrt (L j : ℝ) / Real.sqrt (L (j - 1) : ℝ)) / 8 := by field_simp [hsa, hsb]
    rw [harg, Real.log_div (ne_of_gt (Real.sqrt_pos.mpr (div_pos hb' ha'))) (by norm_num),
      Real.log_sqrt (div_pos hb' ha').le]
  have h_log_term1_nn :
      0 ≤ (2 : ℝ) ^ (-(k 1 : ℤ)) *
        Real.log (((L 1 : ℝ) / 8) / Real.sqrt ((L (1 - 1) : ℝ) * (L 1 : ℝ))) := by
    rw [h_log_ident 1 le_rfl]
    refine mul_nonneg (by positivity) ?_
    have h64 : (8 : ℝ) * 8 ≤ (L 1 : ℝ) / (L (1 - 1) : ℝ) := by
      linarith [hL_ratio 1 le_rfl, hk_exp_ge 1 le_rfl]
    have hlog64 : Real.log ((8 : ℝ) * 8) ≤ Real.log ((L 1 : ℝ) / (L (1 - 1) : ℝ)) :=
      Real.log_le_log (by norm_num) h64
    rw [Real.log_mul (by norm_num) (by norm_num)] at hlog64
    linarith
  have h_log_term_ge : ∀ j : ℕ, 2 ≤ j →
      (1 / 4 : ℝ) * g (k j) ≤
        (2 : ℝ) ^ (-(k j : ℤ)) *
          Real.log (((L j : ℝ) / 8) / Real.sqrt ((L (j - 1) : ℝ) * (L j : ℝ))) := by
    intro j hj
    have hj1 : 1 ≤ j := by omega
    rw [h_log_ident j hj1]
    dsimp only [g]
    have hpos_R1 : 0 < R_star (k j) := lt_of_lt_of_le zero_lt_one (hR_ge_one (k j) (hk_gt j hj1).le)
    have hpos_R2 : 0 < R_star (k j - 1) :=
      lt_of_lt_of_le zero_lt_one (hR_ge_one (k j - 1) (by have := hk_gt j hj1; omega))
    set Q : ℝ := R_star (k j) / R_star (k j - 1)
    have hQpos : 0 < Q := div_pos hpos_R1 hpos_R2
    have hlog_ba : Real.log Q - Real.log 2 ≤ Real.log ((L j : ℝ) / (L (j - 1) : ℝ)) := by
      have h1 : Real.log (Q / 2) ≤ Real.log ((L j : ℝ) / (L (j - 1) : ℝ)) :=
        Real.log_le_log (by positivity) (hL_ratio_sharp j hj)
      rwa [Real.log_div hQpos.ne' (by norm_num)] at h1
    have hlog2 : Real.log 2 ≤ 1 :=
      (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hlog8 : Real.log 8 ≤ 3 := by
      refine (Real.log_le_iff_le_exp (by norm_num)).mpr ?_
      have h := two_pow_le_exp 3
      norm_num at h
      exact h
    have hk21 : (21 : ℝ) ≤ (k j : ℝ) := by
      have : 21 ≤ k j := by have := hk_gt j hj1; omega
      exact_mod_cast this
    have h1024 : (1024 : ℝ) ≤ Real.log Q := by
      have h1 : (1024 : ℝ) ≤ (2 : ℝ) ^ ((k j : ℝ) / 2) := by
        calc
          (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
          _ = (2 : ℝ) ^ (10 : ℝ) := (Real.rpow_natCast 2 10).symm
          _ ≤ (2 : ℝ) ^ ((k j : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact le_trans h1 (hk_jump j hj1)
    have hcore : (1 / 4 : ℝ) * Real.log Q ≤
        Real.log ((L j : ℝ) / (L (j - 1) : ℝ)) / 2 - Real.log 8 := by linarith
    calc
      (1 / 4 : ℝ) * ((2 : ℝ) ^ (-(k j : ℤ)) * Real.log Q)
          = (2 : ℝ) ^ (-(k j : ℤ)) * ((1 / 4 : ℝ) * Real.log Q) := by ring
      _ ≤ (2 : ℝ) ^ (-(k j : ℤ)) *
            (Real.log ((L j : ℝ) / (L (j - 1) : ℝ)) / 2 - Real.log 8) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
  have h_div_series :
      Tendsto (fun J : ℕ =>
        ∑ j ∈ Finset.Icc 1 J,
          (2 : ℝ) ^ (-(k j : ℤ)) *
            Real.log (((L j : ℝ) / 8) / Real.sqrt ((L (j - 1) : ℝ) * (L j : ℝ))))
        atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨J₀, hJ₀⟩ := h_S_sum_unbdd (4 * B + g (k 1))
    refine ⟨max 1 J₀, fun J hJ => ?_⟩
    have h1J : 1 ≤ J := le_trans (le_max_left 1 J₀) hJ
    have hJ0J : J₀ ≤ J := le_trans (le_max_right 1 J₀) hJ
    have hsum_mono : ∑ j ∈ Finset.Icc 1 J₀, g (k j) ≤ ∑ j ∈ Finset.Icc 1 J, g (k j) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hJ0J) ?_
      intro j hj _
      rw [Finset.mem_Icc] at hj
      exact hg_nonneg (k j) (hk_gt j hj.1)
    have hIcc : Finset.Icc 1 J = insert 1 (Finset.Icc 2 J) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1not : (1 : ℕ) ∉ Finset.Icc 2 J := by simp
    have hL_ge :
        (1 / 4 : ℝ) * ((∑ j ∈ Finset.Icc 1 J, g (k j)) - g (k 1)) ≤
          ∑ j ∈ Finset.Icc 1 J,
            (2 : ℝ) ^ (-(k j : ℤ)) *
              Real.log (((L j : ℝ) / 8) / Real.sqrt ((L (j - 1) : ℝ) * (L j : ℝ))) := by
      rw [hIcc, Finset.sum_insert h1not, Finset.sum_insert h1not, add_sub_cancel_left,
        Finset.mul_sum]
      have h2 : ∑ j ∈ Finset.Icc 2 J, (1 / 4 : ℝ) * g (k j) ≤
          ∑ j ∈ Finset.Icc 2 J,
            (2 : ℝ) ^ (-(k j : ℤ)) *
              Real.log (((L j : ℝ) / 8) / Real.sqrt ((L (j - 1) : ℝ) * (L j : ℝ))) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        exact h_log_term_ge j hj.1
      linarith
    linarith
  exact ⟨{
    k_init := k_init
    hk_init_ge := hk_init_ge
    hk_init_w := hk_init_w
    k := k
    hk_gt := hk_gt
    hk_mono := hk_mono
    L := L
    hL0 := rfl
    hL_pos := hL_pos
    hL_dvd := hL_dvd
    hL_ratio := hL_ratio
    hL_w := hL_w
    h_div_series := h_div_series
  }⟩

end AlmostPeriodicLipschitzFailure
