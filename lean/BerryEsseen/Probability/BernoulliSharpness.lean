module

public import BerryEsseen.Analysis.BinomialCentralAsymptotics
public import BerryEsseen.Probability.PositiveReduction

/-!
# Fixed Bernoulli Asymptotic Sharpness and Unconditional Lower Bounds (`j:external:limit`)

This module instantiates the central binomial CDF asymptotic at Esseen's extremal
Bernoulli parameter `pstar = (4 - √10) / 2` (`Proposition j:external:limit`,
`main.tex` lines 253–274) and connects it to the actual standardized product-law
probabilities of `Pstar = standardizedBernoulli pstar pstar_mem_Ioo`:

1. **Exact parameter bounds and radical identities (Milestone 1):**
   - `0 < pstar < 1 / 2`, `pstar ∈ Set.Ioo 0 1`, `Pstar_standardized`, and
     `(Pstar (Set.Ioi 0) : ℝ) = pstar` (preserving the positive-atom probability `p`
     convention).
   - `(2 - pstar) / (3 * √(2π) * (pstar^2 + qstar^2)) = esseenConstant` and division
     by `rhoB pstar`.
   - Floor admissibility `⌊n * pstar⌋ < n` for `0 < n`, threshold convergence
     `bernoulliSumAtom pstar n ⌊n * pstar⌋ → 0`, and identification of the binomial
     sum with `closedCDF (normalizedSumLaw Pstar n)`.
2. **Unconditional signed-score limit (Milestone 2 & 3):**
   - `tendsto_positiveCdfScore_Pstar_floor`:
     `Tendsto (fun n => positiveCdfScore Pstar n (bernoulliSumAtom pstar n ⌊n * pstar⌋)) atTop (nhds esseenConstant)`.
3. **Unconditional actual-law lower bounds (Milestone 3):**
   Without assuming `SharpUpperBound`, `positiveCdfScore ≤ normalizedScore ≤ optimalConstant`
   yields:
   - `∀ ε > 0, ∀ᶠ n in atTop, esseenConstant - ε ≤ optimalConstant n`.
   - Every coefficient `c < esseenConstant` is strictly exceeded by
     `normalizedScore Pstar n` (and already by the single closed-event threshold
     `bernoulliSumAtom pstar n ⌊n * pstar⌋`) for all sufficiently large `n`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open BerryEsseen.Mixture
open scoped BigOperators

namespace BerryEsseen

/-! ## 1. Esseen's extremal Bernoulli parameter and exact radical identities -/

/-- Positive-atom probability `p_* = (4 - √10) / 2` of Esseen's extremal Bernoulli law. -/
def pstar : ℝ := (4 - Real.sqrt 10) / 2

/-- Complementary negative-atom probability `q_* = 1 - p_* = (√10 - 2) / 2`. -/
def qstar : ℝ := 1 - pstar

private theorem three_lt_sqrt_ten_and_lt_four :
    3 < Real.sqrt 10 ∧ Real.sqrt 10 < 4 := by
  have hsq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  constructor <;> nlinarith

/-- Strict positivity `0 < pstar`. -/
theorem pstar_pos : 0 < pstar := by
  unfold pstar
  linarith [three_lt_sqrt_ten_and_lt_four.2]

/-- Asymmetry bound `pstar < 1 / 2`. -/
theorem pstar_lt_half : pstar < 1 / 2 := by
  unfold pstar
  linarith [three_lt_sqrt_ten_and_lt_four.1]

/-- Domain membership `pstar ∈ (0, 1)`. -/
theorem pstar_mem_Ioo : pstar ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨pstar_pos, pstar_lt_half.trans (by norm_num)⟩

/-- Strict positivity `0 < qstar`. -/
theorem qstar_pos : 0 < qstar := by
  unfold qstar
  linarith [pstar_lt_half]

/-- Domain membership `qstar ∈ (0, 1)`. -/
theorem qstar_mem_Ioo : qstar ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨qstar_pos, by unfold qstar; linarith [pstar_pos]⟩

/-- The standardized Bernoulli law `P_* = Law((B - p_*) / √(p_* q_*))` with
positive-atom probability `p_*`. -/
def Pstar : ProbabilityMeasure ℝ :=
  standardizedBernoulli pstar pstar_mem_Ioo

/-- `Pstar` is a genuine standardized Borel probability measure (mean `0`, second moment `1`,
finite third absolute moment). -/
theorem Pstar_standardized : StandardizedLaw Pstar :=
  standardizedBernoulli_standardized pstar pstar_mem_Ioo

/-- `Pstar` assigns probability `pstar` to the positive half-line `(0, ∞)`. -/
theorem Pstar_positive_mass : (Pstar (Set.Ioi 0) : ℝ) = pstar :=
  standardizedBernoulli_positive_mass pstar pstar_mem_Ioo

/-- Algebraic equivalence `rhoB p = (p^2 + (1 - p)^2) / √(p (1 - p))`. -/
theorem rhoB_eq_sq_add_sq_div_sqrt (p : ℝ) :
    rhoB p = (p ^ 2 + (1 - p) ^ 2) / Real.sqrt (p * (1 - p)) := by
  unfold rhoB
  congr 1
  ring

/-- Third absolute moment of `Pstar` in terms of `pstar` and `qstar`. -/
theorem thirdAbsoluteMoment_Pstar :
    thirdAbsoluteMoment Pstar = rhoB pstar :=
  thirdAbsoluteMoment_standardizedBernoulli pstar pstar_mem_Ioo

/-- Explicit `(pstar^2 + qstar^2) / √(pstar * qstar)` form of `thirdAbsoluteMoment Pstar`
(`main.tex`, eq. 268). -/
theorem thirdAbsoluteMoment_Pstar_eq_sq_add_sq :
    thirdAbsoluteMoment Pstar =
      (pstar ^ 2 + qstar ^ 2) / Real.sqrt (pstar * qstar) := by
  rw [thirdAbsoluteMoment_Pstar, rhoB_eq_sq_add_sq_div_sqrt]
  rfl

/-- Decomposition of `(2 - p) / 3` into the lattice jump correction `1 / 2` and
skewness correction `(1 - 2 p) / 6`. -/
theorem lattice_add_skewness_coeff (p : ℝ) :
    (1 / 2 + (1 - 2 * p) / 6) / Real.sqrt (2 * Real.pi * (p * (1 - p))) =
      (2 - p) / (3 * Real.sqrt (2 * Real.pi * (p * (1 - p)))) := by
  have hnum : (1 / 2 : ℝ) + (1 - 2 * p) / 6 = (2 - p) / 3 := by ring
  rw [hnum, div_div]

/-- Exact radical identity `(2 - p_*) / (3 √(2π) (p_*^2 + q_*^2)) = C_E`. -/
theorem pstar_ratio_eq_esseenConstant :
    (2 - pstar) / (3 * Real.sqrt (2 * Real.pi) * (pstar ^ 2 + qstar ^ 2)) =
      esseenConstant := by
  have hsq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpq_eq : pstar ^ 2 + qstar ^ 2 = 10 - 3 * Real.sqrt 10 := by
    unfold qstar
    unfold pstar
    nlinarith only [hsq]
  have hden_ne : 10 - 3 * Real.sqrt 10 ≠ 0 := by
    intro h0
    nlinarith only [hsq, h0]
  rw [hpq_eq]
  unfold esseenConstant pstar
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) h2pi_ne) hden_ne)
    (mul_ne_zero (by norm_num) h2pi_ne)]
  have hnum : (2 - (4 - Real.sqrt 10) / 2) * 6 =
      (3 + Real.sqrt 10) * (3 * (10 - 3 * Real.sqrt 10)) := by
    nlinarith only [hsq]
  calc (2 - (4 - Real.sqrt 10) / 2) * (6 * Real.sqrt (2 * Real.pi))
      = ((2 - (4 - Real.sqrt 10) / 2) * 6) * Real.sqrt (2 * Real.pi) := by ring
    _ = ((3 + Real.sqrt 10) * (3 * (10 - 3 * Real.sqrt 10))) * Real.sqrt (2 * Real.pi) := by
          rw [hnum]
    _ = (3 + Real.sqrt 10) * (3 * Real.sqrt (2 * Real.pi) * (10 - 3 * Real.sqrt 10)) := by ring

/-- Manuscript form `(3 + q_* - p_*) / (6 √(2π) (p_*^2 + q_*^2)) = C_E`
(`main.tex`, eq. 269). -/
theorem manuscript_pstar_ratio_eq_esseenConstant :
    (3 + qstar - pstar) / (6 * Real.sqrt (2 * Real.pi) * (pstar ^ 2 + qstar ^ 2)) =
      esseenConstant := by
  rw [← pstar_ratio_eq_esseenConstant]
  have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpq_sq_pos : 0 < pstar ^ 2 + qstar ^ 2 := by
    have hp_pos : 0 < pstar := pstar_pos
    positivity
  field_simp [h2pi_ne, hpq_sq_pos.ne']
  unfold qstar
  ring

/-- Dividing the central binomial asymptotic constant at `pstar` by `rhoB pstar`
gives `esseenConstant` (`C_E`). -/
theorem pstar_asymptotic_div_rhoB_eq_esseenConstant :
    ((2 - pstar) / (3 * Real.sqrt (2 * Real.pi * (pstar * (1 - pstar))))) / rhoB pstar =
      esseenConstant := by
  have hpq_pos : 0 < pstar * (1 - pstar) := mul_one_sub_pos_of_mem_Ioo pstar_mem_Ioo
  have hσ_ne : Real.sqrt (pstar * (1 - pstar)) ≠ 0 := (Real.sqrt_pos.mpr hpq_pos).ne'
  have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [← pstar_ratio_eq_esseenConstant, rhoB_eq_sq_add_sq_div_sqrt,
    Real.sqrt_mul (by positivity)]
  have hpq_sq_pos : 0 < pstar ^ 2 + (1 - pstar) ^ 2 := by
    have hp_pos : 0 < pstar := pstar_pos
    positivity
  change ((2 - pstar) / (3 * (Real.sqrt (2 * Real.pi) * Real.sqrt (pstar * (1 - pstar))))) /
      ((pstar ^ 2 + (1 - pstar) ^ 2) / Real.sqrt (pstar * (1 - pstar))) =
    (2 - pstar) / (3 * Real.sqrt (2 * Real.pi) * (pstar ^ 2 + qstar ^ 2))
  unfold qstar
  field_simp [hσ_ne, h2pi_ne, hpq_sq_pos.ne']

/-- Contrast check: the lattice half-jump term `1 / 2` alone (omitting the positive skewness
correction `(1 - 2 pstar) / 6`) gives a normalized coefficient strictly below `esseenConstant`. -/
theorem half_jump_div_rhoB_pstar_lt_esseenConstant :
    ((1 / 2 : ℝ) / Real.sqrt (2 * Real.pi * (pstar * qstar))) / rhoB pstar <
      esseenConstant := by
  rw [← pstar_asymptotic_div_rhoB_eq_esseenConstant, ← lattice_add_skewness_coeff]
  have hpq_pos : 0 < pstar * (1 - pstar) := mul_one_sub_pos_of_mem_Ioo pstar_mem_Ioo
  have hden_pos : 0 < Real.sqrt (2 * Real.pi * (pstar * (1 - pstar))) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) hpq_pos)
  have hrho_pos : 0 < rhoB pstar := rhoB_pos_of_mem_Ioo pstar_mem_Ioo
  have hskew_pos : 0 < (1 - 2 * pstar) / 6 := by linarith [pstar_lt_half]
  unfold qstar
  exact div_lt_div_of_pos_right (div_lt_div_of_pos_right (by linarith) hden_pos) hrho_pos

/-! ## 2. Floor admissibility, threshold convergence, and closed-CDF identification -/

/-- For `p ∈ (0, 1)` and `0 < n`, the central floor count `⌊n p⌋` is strictly below `n`. -/
theorem floor_mul_lt_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) :
    Nat.floor ((n : ℝ) * p) < n := by
  have hnR_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_le : (Nat.floor ((n : ℝ) * p) : ℝ) ≤ (n : ℝ) * p :=
    Nat.floor_le (mul_nonneg hnR_pos.le hp.1.le)
  exact (Nat.cast_lt (α := ℝ)).mp (by nlinarith [hp.2, hnR_pos, hk_le])

/-- For `p ∈ (0, 1)` and any `n : ℕ` (including `n = 0`), `⌊n p⌋ ≤ n`. -/
theorem floor_mul_le_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    Nat.floor ((n : ℝ) * p) ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (floor_mul_lt_of_mem_Ioo hp hn).le

/-- Strict floor count bound `⌊n * pstar⌋ < n` for every positive `n`. -/
theorem floor_mul_pstar_lt {n : ℕ} (hn : 0 < n) :
    Nat.floor ((n : ℝ) * pstar) < n :=
  floor_mul_lt_of_mem_Ioo pstar_mem_Ioo hn

/-- Non-strict floor count bound `⌊n * pstar⌋ ≤ n` for all `n : ℕ`. -/
theorem floor_mul_pstar_le (n : ℕ) :
    Nat.floor ((n : ℝ) * pstar) ≤ n :=
  floor_mul_le_of_mem_Ioo pstar_mem_Ioo n

/-- The normalized central threshold `x_n = bernoulliSumAtom pstar n ⌊n * pstar⌋`
converges to `0` as `n → ∞`. -/
theorem tendsto_bernoulliSumAtom_pstar_floor_zero :
    Tendsto
      (fun n : ℕ => bernoulliSumAtom pstar n (Nat.floor ((n : ℝ) * pstar)))
      atTop (nhds 0) :=
  tendsto_bernoulliSumAtom_floor_zero pstar_mem_Ioo

/-- Exact identification of the closed CDF of `normalizedSumLaw Pstar n` at the central
floor atom with the finite binomial sum, retaining the mass at `k_n = ⌊n * pstar⌋`. -/
theorem closedCDF_Pstar_floor {n : ℕ} (hn : 0 < n) :
    closedCDF (normalizedSumLaw Pstar n)
        (bernoulliSumAtom pstar n (Nat.floor ((n : ℝ) * pstar))) =
      ∑ j ∈ Finset.range (Nat.floor ((n : ℝ) * pstar) + 1), bernoulliSumMass pstar n j :=
  closedCDF_standardizedBernoulli_sum pstar pstar_mem_Ioo n hn _ (floor_mul_pstar_le n)

/-- Exact jump between the closed CDF and strict left-limit CDF of `normalizedSumLaw Pstar n`
at the central floor atom `x_n = bernoulliSumAtom pstar n ⌊n * pstar⌋`. -/
theorem cdfJump_Pstar_floor {n : ℕ} (hn : 0 < n) :
    closedCDF (normalizedSumLaw Pstar n)
        (bernoulliSumAtom pstar n (Nat.floor ((n : ℝ) * pstar))) -
      (normalizedSumLaw Pstar n).real
        (Set.Iio (bernoulliSumAtom pstar n (Nat.floor ((n : ℝ) * pstar)))) =
      bernoulliSumMass pstar n (Nat.floor ((n : ℝ) * pstar)) :=
  cdfJump_standardizedBernoulli_sum pstar pstar_mem_Ioo n hn _ (floor_mul_pstar_le n)

private theorem sub_mul_choose_eq_mul_pred_choose {n k : ℕ} (hk : k < n) :
    (n - k) * n.choose k = n * (n - 1).choose k := by
  have hn_pos : 0 < n := by omega
  have hk_le_pred : k ≤ n - 1 := by omega
  have hk_le_n : k ≤ n := hk.le
  have hsub_succ : n - k = (n - 1 - k) + 1 := by omega
  have hpos : 0 < k.factorial * (n - 1 - k).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.mul_right_cancel hpos
  have lhs_eq :
      (n - k) * n.choose k * (k.factorial * (n - 1 - k).factorial) = n.factorial := by
    calc
      (n - k) * n.choose k * (k.factorial * (n - 1 - k).factorial) =
          n.choose k * k.factorial * ((n - k) * (n - 1 - k).factorial) := by ring
      _ = n.choose k * k.factorial * (n - k).factorial := by
          rw [hsub_succ, ← Nat.factorial_succ]
      _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hk_le_n
  have rhs_eq :
      n * (n - 1).choose k * (k.factorial * (n - 1 - k).factorial) = n.factorial := by
    calc
      n * (n - 1).choose k * (k.factorial * (n - 1 - k).factorial) =
          n * ((n - 1).choose k * k.factorial * (n - 1 - k).factorial) := by ring
      _ = n * (n - 1).factorial := by rw [Nat.choose_mul_factorial_mul_factorial hk_le_pred]
      _ = n.factorial := Nat.mul_factorial_pred hn_pos.ne'
  exact lhs_eq.trans rhs_eq.symm

/-- Local central limit for the individual binomial jump mass at `k_n = ⌊n p⌋`:
`√n * bernoulliSumMass p n ⌊n p⌋ → 1 / √(2 π p (1 - p))`. -/
theorem tendsto_sqrt_mul_bernoulliSumMass_floor {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun n : ℕ => Real.sqrt (n : ℝ) * bernoulliSumMass p n (Nat.floor ((n : ℝ) * p)))
      atTop (nhds (1 / Real.sqrt (2 * Real.pi * (p * (1 - p))))) := by
  have hp_pos : 0 < p := hp.1
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hpq_pos : 0 < p * (1 - p) := mul_one_sub_pos_of_mem_Ioo hp
  have hA := tendsto_binomialBetaPrefactor hp
  have hratio_inv :
      Tendsto
        (fun n : ℕ =>
          ((n : ℝ) - (Nat.floor ((n : ℝ) * p) : ℝ)) / ((n : ℝ) * (1 - p)))
        atTop (nhds 1) := by
    have hdiff :
        Tendsto
          (fun n : ℕ =>
            ((n : ℝ) - (Nat.floor ((n : ℝ) * p) : ℝ)) / ((n : ℝ) * (1 - p)) - 1)
          atTop (nhds 0) := by
      have hzero : Tendsto (fun n : ℕ => (1 / (1 - p)) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hnR_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hk_le : (Nat.floor ((n : ℝ) * p) : ℝ) ≤ (n : ℝ) * p :=
        Nat.floor_le (by positivity)
      have hlt_k1 : (n : ℝ) * p < (Nat.floor ((n : ℝ) * p) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hsub_eq :
          ((n : ℝ) - (Nat.floor ((n : ℝ) * p) : ℝ)) / ((n : ℝ) * (1 - p)) - 1 =
            ((n : ℝ) * p - (Nat.floor ((n : ℝ) * p) : ℝ)) / ((n : ℝ) * (1 - p)) := by
        field_simp [hnR_pos.ne', hq_pos.ne']
        ring
      rw [Real.norm_eq_abs, hsub_eq,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr hk_le) (mul_nonneg hnR_pos.le hq_pos.le))]
      have hnum_le : (n : ℝ) * p - (Nat.floor ((n : ℝ) * p) : ℝ) ≤ 1 := by linarith
      calc
        ((n : ℝ) * p - (Nat.floor ((n : ℝ) * p) : ℝ)) / ((n : ℝ) * (1 - p)) ≤
            1 / ((n : ℝ) * (1 - p)) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = (1 / (1 - p)) / (n : ℝ) := by field_simp [hnR_pos.ne', hq_pos.ne']
    simpa using hdiff.add_const (1 : ℝ)
  have hratio :
      Tendsto
        (fun n : ℕ =>
          ((n : ℝ) * (1 - p)) / ((n : ℝ) - (Nat.floor ((n : ℝ) * p) : ℝ)))
        atTop (nhds 1) := by
    have h := hratio_inv.inv₀ one_ne_zero
    rw [inv_one] at h
    refine h.congr fun n => ?_
    simp [inv_div]
  have hprod := (hA.mul hratio).mul_const (1 / Real.sqrt (2 * Real.pi * (p * (1 - p))))
  rw [mul_one, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  set k : ℕ := Nat.floor ((n : ℝ) * p)
  have hk_lt_n : k < n := floor_mul_lt_of_mem_Ioo hp hn
  have hnR_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_sqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
  have hσ_pos : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr hpq_pos
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hnk_pos : 0 < (n : ℝ) - (k : ℝ) := by
    have hkR_lt : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk_lt_n
    linarith
  have hchoose_id :
      ((n : ℝ) - (k : ℝ)) * (n.choose k : ℝ) = (n : ℝ) * ((n - 1).choose k : ℝ) := by
    have hnat := sub_mul_choose_eq_mul_pred_choose hk_lt_n
    have hcast : (((n - k) * n.choose k : ℕ) : ℝ) = ((n * (n - 1).choose k : ℕ) : ℝ) := by
      rw [hnat]
    rw [Nat.cast_mul, Nat.cast_sub hk_lt_n.le, Nat.cast_mul] at hcast
    exact hcast
  have hpow_q : (1 - p) ^ (n - k) = (1 - p) ^ (n - 1 - k) * (1 - p) := by
    have hsub : n - k = (n - 1 - k) + 1 := by omega
    rw [hsub, pow_succ]
  unfold bernoulliSumMass binomialBetaPrefactor
  rw [← hchoose_id, hpow_q, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  field_simp [hn_sqrt_pos.ne', hσ_pos.ne', h2pi_pos.ne', hnk_pos.ne']
  rw [Real.sq_sqrt hnR_pos.le]
  ring

/-- Formula for `positiveCdfScore` of `standardizedBernoulli p hp` at `⌊n p⌋` for `0 < n`. -/
theorem positiveCdfScore_standardizedBernoulli_floor
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) :
    positiveCdfScore (standardizedBernoulli p hp) n
        (bernoulliSumAtom p n (Nat.floor ((n : ℝ) * p))) =
      Real.sqrt (n : ℝ) *
        ((∑ j ∈ Finset.range (Nat.floor ((n : ℝ) * p) + 1), bernoulliSumMass p n j) -
          gaussianCDF (bernoulliSumAtom p n (Nat.floor ((n : ℝ) * p)))) /
        rhoB p := by
  unfold positiveCdfScore
  rw [closedCDF_standardizedBernoulli_sum p hp n hn _ (floor_mul_le_of_mem_Ioo hp n),
    thirdAbsoluteMoment_standardizedBernoulli p hp]
  ring

/-! ## 3. Unconditional signed-score limits and actual-law lower bounds -/

/-- Full-sequence central binomial CDF limit specialized to `pstar`. -/
theorem tendsto_sqrt_mul_binomialCDF_sub_gaussianCDF_pstar :
    Tendsto
      (fun n : ℕ =>
        Real.sqrt (n : ℝ) *
          ((∑ j ∈ Finset.range (Nat.floor ((n : ℝ) * pstar) + 1), bernoulliSumMass pstar n j) -
            gaussianCDF (bernoulliSumAtom pstar n (Nat.floor ((n : ℝ) * pstar)))))
      atTop
      (nhds ((2 - pstar) / (3 * Real.sqrt (2 * Real.pi * (pstar * qstar))))) := by
  simpa only [qstar] using tendsto_sqrt_mul_binomialCDF_sub_gaussianCDF pstar_mem_Ioo

/-- Contrast check: replacing the closed CDF (`Iic x_n`) by the strict left-limit CDF (`Iio x_n`)
drops the jump mass at `k_n = ⌊n * pstar⌋` and yields the strictly negative limit
`-(1 + pstar) / (3 * √(2 π pstar qstar)) < 0` instead of a positive multiple of `C_E`. -/
theorem tendsto_sqrt_mul_strictCDF_sub_gaussianCDF_Pstar_floor :
    Tendsto
      (fun n : ℕ =>
        Real.sqrt (n : ℝ) *
          ((normalizedSumLaw Pstar n).real
              (Set.Iio (bernoulliSumAtom pstar n (Nat.floor ((n : ℝ) * pstar)))) -
            gaussianCDF (bernoulliSumAtom pstar n (Nat.floor ((n : ℝ) * pstar)))))
      atTop
      (nhds (-(1 + pstar) / (3 * Real.sqrt (2 * Real.pi * (pstar * qstar))))) := by
  have hclosed := tendsto_sqrt_mul_binomialCDF_sub_gaussianCDF_pstar
  have hjump :
      Tendsto
        (fun n : ℕ =>
          Real.sqrt (n : ℝ) * bernoulliSumMass pstar n (Nat.floor ((n : ℝ) * pstar)))
        atTop (nhds (1 / Real.sqrt (2 * Real.pi * (pstar * qstar)))) := by
    simpa only [qstar] using tendsto_sqrt_mul_bernoulliSumMass_floor pstar_mem_Ioo
  have hdiff := hclosed.sub hjump
  have hlim_eq :
      (2 - pstar) / (3 * Real.sqrt (2 * Real.pi * (pstar * qstar))) -
          1 / Real.sqrt (2 * Real.pi * (pstar * qstar)) =
        -(1 + pstar) / (3 * Real.sqrt (2 * Real.pi * (pstar * qstar))) := by
    have hden_ne : Real.sqrt (2 * Real.pi * (pstar * qstar)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (by positivity) (mul_pos pstar_pos qstar_pos))).ne'
    field_simp [hden_ne]
    ring
  rw [hlim_eq] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc := closedCDF_Pstar_floor hn
  have hj := cdfJump_Pstar_floor hn
  rw [← hc]
  linarith [congrArg (fun x : ℝ => Real.sqrt (n : ℝ) * x) hj]

/-- General-`p` signed-score limit at the central floor atom `⌊n p⌋`. -/
theorem tendsto_positiveCdfScore_standardizedBernoulli_floor
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun n : ℕ =>
        positiveCdfScore (standardizedBernoulli p hp) n
          (bernoulliSumAtom p n (Nat.floor ((n : ℝ) * p))))
      atTop
      (nhds (((2 - p) / (3 * Real.sqrt (2 * Real.pi * (p * (1 - p))))) / rhoB p)) := by
  have hlim :=
    (tendsto_sqrt_mul_binomialCDF_sub_gaussianCDF hp).div_const (rhoB p)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (positiveCdfScore_standardizedBernoulli_floor hp hn).symm

/-- **Central unconditional sharpness limit (`Proposition j:external:limit`):**
The positive closed-CDF score of the fixed standardized Bernoulli law `Pstar` at the
central floor threshold `bernoulliSumAtom pstar n ⌊n * pstar⌋` converges along the
entire sequence `n → ∞` to `esseenConstant`. -/
theorem tendsto_positiveCdfScore_Pstar_floor :
    Tendsto
      (fun n : ℕ =>
        positiveCdfScore Pstar n
          (bernoulliSumAtom pstar n (Nat.floor ((n : ℝ) * pstar))))
      atTop (nhds esseenConstant) := by
  rw [← pstar_asymptotic_div_rhoB_eq_esseenConstant]
  exact tendsto_positiveCdfScore_standardizedBernoulli_floor pstar_mem_Ioo

/-- Unconditional lower witness at the single closed-event threshold: every `c < esseenConstant`
is eventually strictly exceeded by `positiveCdfScore Pstar n (bernoulliSumAtom pstar n ⌊n * pstar⌋)`. -/
theorem eventually_lt_positiveCdfScore_Pstar_floor {c : ℝ} (hc : c < esseenConstant) :
    ∀ᶠ n : ℕ in atTop,
      c < positiveCdfScore Pstar n (bernoulliSumAtom pstar n (Nat.floor ((n : ℝ) * pstar))) :=
  (tendsto_order.mp tendsto_positiveCdfScore_Pstar_floor).1 c hc

/-- **Unconditional fixed-law witness statement:** every coefficient `c < esseenConstant`
is strictly exceeded by `normalizedScore Pstar n` for every sufficiently large `n`. -/
theorem eventually_lt_normalizedScore_Pstar_of_lt_esseenConstant
    {c : ℝ} (hc : c < esseenConstant) :
    ∀ᶠ n : ℕ in atTop, c < normalizedScore Pstar n := by
  filter_upwards [eventually_lt_positiveCdfScore_Pstar_floor hc] with n hn
  exact hn.trans_le (positiveCdfScore_le_normalizedScore Pstar Pstar_standardized n _)

/-- Explicit `∃ N > 0, ∀ n ≥ N` witness form of `eventually_lt_normalizedScore_Pstar_of_lt_esseenConstant`. -/
theorem exists_forall_ge_lt_normalizedScore_Pstar {c : ℝ} (hc : c < esseenConstant) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → c < normalizedScore Pstar n := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_normalizedScore_Pstar_of_lt_esseenConstant hc)
  refine ⟨max N₀ 1, by positivity, fun n hn => hN₀ n ((le_max_left _ _).trans hn)⟩

/-- Unconditional epsilon-form lower bound on `normalizedScore Pstar n`. -/
theorem eventually_esseenConstant_sub_le_normalizedScore_Pstar
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, esseenConstant - ε ≤ normalizedScore Pstar n := by
  filter_upwards [eventually_lt_normalizedScore_Pstar_of_lt_esseenConstant
    (sub_lt_self esseenConstant hε)] with n hn
  exact hn.le

/-- Direct closed-CDF form of the unconditional fixed-law counterexample: for every
`c < esseenConstant`, for all sufficiently large `n`, `Pstar` violates the positive
closed-CDF inequality with constant `c` at `x_n = bernoulliSumAtom pstar n ⌊n * pstar⌋`. -/
theorem eventually_mul_div_sqrt_lt_closedCDF_sub_gaussianCDF_Pstar
    {c : ℝ} (hc : c < esseenConstant) :
    ∀ᶠ n : ℕ in atTop,
      c * thirdAbsoluteMoment Pstar / Real.sqrt (n : ℝ) <
        closedCDF (normalizedSumLaw Pstar n)
          (bernoulliSumAtom pstar n (Nat.floor ((n : ℝ) * pstar))) -
        gaussianCDF (bernoulliSumAtom pstar n (Nat.floor ((n : ℝ) * pstar))) := by
  filter_upwards [eventually_lt_positiveCdfScore_Pstar_floor hc, eventually_gt_atTop 0] with n hscore hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hrho_pos : 0 < thirdAbsoluteMoment Pstar := Pstar_standardized.thirdAbsoluteMoment_pos
  unfold positiveCdfScore at hscore
  rw [div_lt_iff₀ hsqrt_pos]
  rw [div_mul_eq_mul_div, lt_div_iff₀ hrho_pos] at hscore
  nlinarith

/-- Direct Kolmogorov-distance form (`main.tex`, line 271): every coefficient `c < esseenConstant`
fails for `kolmogorovDistance Pstar n` for all sufficiently large `n`. -/
theorem eventually_mul_div_sqrt_lt_kolmogorovDistance_Pstar
    {c : ℝ} (hc : c < esseenConstant) :
    ∀ᶠ n : ℕ in atTop,
      c * thirdAbsoluteMoment Pstar / Real.sqrt (n : ℝ) < kolmogorovDistance Pstar n := by
  filter_upwards [eventually_lt_normalizedScore_Pstar_of_lt_esseenConstant hc,
    eventually_gt_atTop 0] with n hscore hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hrho_pos : 0 < thirdAbsoluteMoment Pstar := Pstar_standardized.thirdAbsoluteMoment_pos
  unfold normalizedScore at hscore
  rw [div_lt_iff₀ hsqrt_pos]
  rw [lt_div_iff₀ hrho_pos] at hscore
  nlinarith

/-- Unconditional strict lower bound on `optimalConstant n` for any `c < esseenConstant`. -/
theorem eventually_lt_optimalConstant_of_lt_esseenConstant
    {c : ℝ} (hc : c < esseenConstant) :
    ∀ᶠ n : ℕ in atTop, c < optimalConstant n := by
  filter_upwards [eventually_lt_normalizedScore_Pstar_of_lt_esseenConstant hc] with n hn
  exact hn.trans_le (normalizedScore_le_optimalConstant Pstar_standardized n)

/-- **Unconditional asymptotic lower bound on `optimalConstant n` (Milestone 3):**
without assuming `SharpUpperBound`,
`∀ ε > 0, ∀ᶠ n in atTop, esseenConstant - ε ≤ optimalConstant n`. -/
theorem eventually_esseenConstant_sub_le_optimalConstant :
    ∀ ε > 0, ∀ᶠ n in atTop, esseenConstant - ε ≤ optimalConstant n := by
  intro ε hε
  filter_upwards [eventually_lt_optimalConstant_of_lt_esseenConstant
    (sub_lt_self esseenConstant hε)] with n hn
  exact hn.le

end BerryEsseen
