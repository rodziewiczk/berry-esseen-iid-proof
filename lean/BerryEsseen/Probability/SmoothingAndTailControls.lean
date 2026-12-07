module

public import BerryEsseen.Analysis.ScalarNormalizations
public import BerryEsseen.Probability.SmoothingRecurrence

/-!
# Positive Sanity Checks and Corrupted-Hypothesis Refutations (`SmoothingAndTailControls`)

In accordance with the repository's trust and falsification discipline (`AGENTS.md`,
`docs/TRUST.md`), this module provides kernel-checked positive end-to-end instantiations
and corrupted-hypothesis refutations across the four formalized sections:

1. **Positive controls:**
   - `pstar_mem_central_row_418_420`: `pstar ∈ (418 / 1000, 420 / 1000)` inside the 19
     retained central rows (`[398 / 1000, 436 / 1000]`, `main.tex` line 4290).
   - `centralTail_pstar_row_exclusion`: end-to-end physical exclusion on the actual
     `pstar` row `[418 / 1000, 420 / 1000]` for every `n ≥ 1000` with zero free
     auxiliary constants — chaining `sqrt_mul_bernoulliSumMass_stirling_tilt`,
     `abs_log_deriv_gaussianPhase_le`, `sqrt_mul_bernoulliSumMass_ge_tail_m`,
     `bernoulliSumMass_le_tail_R0`, `centralTail_variance_band_19_rows`, and
     `tail_ratio_repair_le` directly into `centralTail_positiveCdfScore_lt_of_pos_noise`.
   - `bernoulli_extremizer_zero_defects`: `bernoulliDefectProfile pstar = 0` and
     `quarticTailLoss a c R₀ A 0 0 = 0` at zero noise and zero phase.
2. **Corrupted-hypothesis refutations:**
   - `smoothing_entry_refuted_at_n2`: the `n ≥ 40` scaled excess cap `< 3 / 10` in
     `smoothing_entry_from_40` is strictly false at `n = 2`.
   - `phase_coeff_wrong_direction_on_neg_phase_refuted`: using a positive-phase lower
     slope bound `f₀ ≤ a_φ / √w_+` on a negative phase `u < 0` in `phase_increment_ge_coeff`
     (`eq. dc:phase-coeff`, `main.tex` lines 4172–4173) strictly fails.
   - `staircase_missing_step_interval_refuted`: omitting an interior step interval
     `[-(j + 1) c, -j c]` in `quartic_dominates_staircase_of_step_intervals`
     (`eq. dc:global-tests`) strictly fails even when `0 < p₄`, `[0, ∞)`, `[-c, 0]`,
     and `(-∞, -2 c]` all hold.
   - `endpoint_16_test_drop_chi_hi_refuted`: dropping the upper multiplier `χ_hi` in
     `finite_cell_comparison_32_tests` when the cubic bracket is negative (`main.tex`
     line 4190) strictly fails.
   - `target_score_replace_fixed_T_by_C_refuted`: replacing the fixed target `T` by a
     larger score `C > T` in `T * (ρ - ρ_B)` when `ρ < ρ_B` (`TargetScore.lean`) strictly
     reverses the valid inequality.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Positive controls and end-to-end instantiation on the `pstar` central row -/

/-- Exact placement of `pstar = (4 - √10) / 2` inside the central row
`[418 / 1000, 420 / 1000] ⊂ [398 / 1000, 436 / 1000]` (`main.tex`, lines 4276–4290). -/
theorem pstar_mem_central_row_418_420 :
    (418 / 1000 : ℝ) < pstar ∧ pstar < (420 / 1000 : ℝ) := by
  unfold pstar
  exact ⟨by linarith [certConstSqrt10_upper], by linarith [certConstSqrt10_lower]⟩

/-- Zero-defect sanity check at the extremal Bernoulli parameter `pstar` and zero noise/phase. -/
theorem bernoulli_extremizer_zero_defects (a c R₀ A : ℝ) :
    bernoulliDefectProfile pstar = 0 ∧ quarticTailLoss a c R₀ A 0 0 = 0 := by
  refine ⟨(bernoulliDefectProfile_eq_zero_iff pstar_mem_Ioo).mpr rfl, ?_⟩
  unfold quarticTailLoss
  ring

/-- **End-to-end uniform tail exclusion on the `pstar` central row `[418 / 1000, 420 / 1000]`
for all `n ≥ 1000` (`Section dc:tail` + `Section j:appendix:scalars`):**
every scalar intermediate (`Z`, `B`, `aLow`, `aHigh`, `m`, `R₀`, `J`, `κ`, `t`-band, and
`centralTailRepair`) is computed and verified internally from the physical law assumptions
alone, with zero free certificate parameters. -/
theorem centralTail_pstar_row_exclusion
    (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    {n k : ℕ} (hn : 1000 ≤ n) (hk : k ≤ n)
    {a₀ a₁ u T : ℝ}
    (hp_row : (P (Set.Ioi 0) : ℝ) ∈ Icc (418 / 1000 : ℝ) (420 / 1000 : ℝ))
    (hδ : |(k : ℝ) - (n : ℝ) * (P (Set.Ioi 0) : ℝ)| ≤ 1)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hinward : a₀ + a₁ ≤ 13 / 20000)
    (hBound₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, x ≤ a₀)
    (hBound₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a₁ ≤ x)
    (hAbs₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, |x| ≤ 11 / 20)
    (hAbs₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, |x| ≤ 11 / 20)
    (hlam_hi : (n : ℝ) * Mixture.signNoiseBudget P ≤ 2 / 25)
    (hs_pos : 0 < Mixture.signNoiseBudget P)
    (hu : u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hbin_le : Mixture.binomialReferenceScore P n k ≤ T)
    (hT_ge : (2 / 5 : ℝ) ≤ T) :
    Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) < T := by
  by_cases hC_low : Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) < 2 / 5
  · exact hC_low.trans_le hT_ge
  · have hC_ge : (2 / 5 : ℝ) ≤
        Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) := not_lt.mp hC_low
    set p : ℝ := (P (Set.Ioi 0) : ℝ)
    have hp_ioo : p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp_row.1], by linarith [hp_row.2]⟩
    set l : ℝ := 418 / 1000
    set h : ℝ := 420 / 1000
    set v_lo : ℝ := l * (1 - l)
    set v_hi : ℝ := h * (1 - h)
    set r_lo : ℝ := l - 1 / (1000 : ℝ)
    set v₀ : ℝ := r_lo * (1 - r_lo)
    set Z : ℝ := (1 - 2 * r_lo) * 1 / (2 * v₀) + 1 / (12 * v₀) +
      (1 - 2 * r_lo) * 1 ^ 3 / (6 * (1000 : ℝ) * v₀ ^ 2)
    set B : ℝ := (2 / 25 : ℝ) / (2 * v_lo) + 1 ^ 2 * (2 / 25 : ℝ) / (2 * (1000 : ℝ) * v_lo ^ 2) +
      (1 + 1 / 4) / (2 * v_lo) + Z
    -- 1. Stirling Gaussian-tilt enclosure on `[418/1000, 420/1000]`.
    obtain ⟨ζ, htilt, hζ⟩ := sqrt_mul_bernoulliSumMass_stirling_tilt
      (N := 1000) (by decide) hn hk (l := l) (h := h) (p := p) (Δ := 1)
      hp_row one_pos
      (by dsimp [l]; norm_num)
      (by dsimp [h]; norm_num)
      (by dsimp [l]; norm_num)
      hδ
    have hp_ge : (418 / 1000 : ℝ) ≤ p := hp_row.1
    have hp_le : p ≤ 420 / 1000 := hp_row.2
    have hv_ge : v_lo ≤ p * (1 - p) := by
      have hid : p * (1 - p) - v_lo = (p - l) * (1 - p - l) := by dsimp [v_lo]; ring
      have hnn : 0 ≤ (p - l) * (1 - p - l) :=
        mul_nonneg (by dsimp [l]; linarith) (by dsimp [l]; linarith)
      linarith
    have hv_le : p * (1 - p) ≤ v_hi := by
      have hid : v_hi - p * (1 - p) = (h - p) * (1 - h - p) := by dsimp [v_hi]; ring
      have hnn : 0 ≤ (h - p) * (1 - h - p) :=
        mul_nonneg (by dsimp [h]; linarith) (by dsimp [h]; linarith)
      linarith
    -- 2. Phase slope bounds on `[-1/2, 1/2]`.
    have hB_lt : B < 1000 := by dsimp [B, Z, v₀, r_lo, v_lo, l]; norm_num
    have hZ_nn : 0 ≤ Z := by dsimp [Z, v₀, r_lo, l]; norm_num
    have haLow_ok : centralTailSlopeLower ≤ 1 - B / 1000 := by
      unfold centralTailSlopeLower
      dsimp [B, Z, v₀, r_lo, v_lo, l]
      norm_num
    have haHigh_ok : (1 - B / 1000)⁻¹ ≤ centralTailSlopeUpper := by
      unfold centralTailSlopeUpper centralTailSlopeLower
      dsimp [B, Z, v₀, r_lo, v_lo, l]
      norm_num
    have haLe : 1 - B / 1000 ≤ (1 - B / 1000)⁻¹ := by
      dsimp [B, Z, v₀, r_lo, v_lo, l]
      norm_num
    have hw_eq : Mixture.signTotalVariance P = p * (1 - p) + Mixture.signNoiseBudget P := by
      have hw_p : (P (Set.Ioi 0)ᶜ : ℝ) + p = 1 := by
        dsimp [p]
        exact_mod_cast Mixture.partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
      have hqc : (P (Set.Ioi 0)ᶜ : ℝ) = 1 - p := by linarith
      unfold Mixture.signTotalVariance
      dsimp [p]
      rw [hqc]
    have hderiv_bounds : ∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
        1 - B / 1000 ≤
          deriv (gaussianPhase ((k : ℝ) - (n : ℝ) * p)
            (Real.sqrt ((n : ℝ) * Mixture.signTotalVariance P))
            (Mixture.signCountMass P n k)) x ∧
        deriv (gaussianPhase ((k : ℝ) - (n : ℝ) * p)
            (Real.sqrt ((n : ℝ) * Mixture.signTotalVariance P))
            (Mixture.signCountMass P n k)) x ≤ (1 - B / 1000)⁻¹ := by
      intro x hx
      rw [hw_eq, Mixture.signCountMass_eq_bernoulliSumMass]
      exact (abs_log_deriv_gaussianPhase_le (N := 1000) (by decide) hn hk
        hp_ioo (by dsimp [v_lo, l]; norm_num) hv_ge
        (Mixture.signNoiseBudget_nonneg P) hlam_hi zero_le_one hδ
        (abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩) hZ_nn hζ htilt le_rfl).2 hB_lt
    -- 3. Lower bound `b_k ≥ 4011 / 5000`.
    have hsq_v_hi : Real.sqrt (p * (1 - p)) ≤ 49356 / 100000 := by
      rw [Real.sqrt_le_left (by norm_num)]
      exact hv_le.trans (by dsimp [v_hi, h]; norm_num)
    have hbk_raw := sqrt_mul_bernoulliSumMass_ge_tail_m (N := 1000) (by decide) hn
      hp_ioo (by dsimp [v_lo, l]; norm_num) hv_ge (by norm_num) hsq_v_hi
      hδ hZ_nn hζ (by dsimp [Z, v₀, r_lo, v_lo, l]; norm_num) htilt
    have hbk : (4011 / 5000 : ℝ) ≤ Real.sqrt (n : ℝ) * Mixture.signCountMass P n k := by
      rw [Mixture.signCountMass_eq_bernoulliSumMass]
      refine le_trans ?_ hbk_raw
      dsimp [Z, v₀, r_lo, v_lo, l]
      norm_num
    -- 4. Step-ratio bound `R₀ ≤ 20039 / 20000`.
    have hratio_raw := bernoulliSumMass_le_tail_R0 (N := 1000) (by decide) hn
      (l := l) (h := h) (p := p) (Δ := 1)
      (by dsimp [l]; norm_num) (by dsimp [h]; norm_num) hp_row
      le_rfl (by dsimp [h]; norm_num) (by dsimp [l]; norm_num) hδ
    dsimp only at hratio_raw
    have hR₀_le :
        1 + max 0 (h + 1 - 1) / ((1000 : ℝ) * (l * (1 - l)) * (1 - (1 - 1) / ((1000 : ℝ) * l))) ≤
          20039 / 20000 := by
      dsimp [l, h]
      norm_num
    have hratio : ∀ j : ℕ, k < j → j ≤ n →
        Mixture.signCountMass P n j ≤ (20039 / 20000 : ℝ) * Mixture.signCountMass P n k := by
      intro j hkj hjn
      rw [Mixture.signCountMass_eq_bernoulliSumMass, Mixture.signCountMass_eq_bernoulliSumMass]
      exact (hratio_raw j hkj hjn).trans
        (mul_le_mul_of_nonneg_right hR₀_le
          (bernoulliSumMass_nonneg_of_mem_Icc ⟨hp_ioo.1.le, hp_ioo.2.le⟩ n k))
    -- 5. Variance band `(1 ± 1067 / 398000) * lam`.
    obtain ⟨ht_lo, ht_hi⟩ := centralTail_variance_band_19_rows P hP hn hk
      (l := l) (Δ := 1) (by dsimp [l]; norm_num) hp_row.1
      (by dsimp [h] at hp_row; linarith [hp_row.2])
      zero_le_one (by norm_num) hδ
    -- 6. Ratio repair `centralTailRepair ≤ (52 / 125) * lam / n`.
    have hsq_v_lo : (49323 / 100000 : ℝ) ≤ Real.sqrt v_lo := by
      rw [Real.le_sqrt (by norm_num) (by dsimp [v_lo, l]; norm_num)]
      dsimp [v_lo, l]
      norm_num
    have hsq_w_hi : Real.sqrt (v_hi + (2 / 25 : ℝ) / 1000) ≤ 49364 / 100000 := by
      rw [Real.sqrt_le_left (by norm_num)]
      dsimp [v_hi, h]
      norm_num
    have hrep_raw := tail_ratio_repair_le P hP (N := 1000) (by decide) hn
      (l := l) (h := h) (d_star := 13 / 20000) (Δ := 1) (U := 2 / 25) (u := u)
      (sq_v_lo := 49323 / 100000) (sq_w_hi := 49364 / 100000)
      (by dsimp [l]; norm_num) (by dsimp [h]; norm_num) hp_row
      ha₀ ha₁ hinward hBound₀ hBound₁ zero_le_one hδ hlam_hi
      (by norm_num) hsq_v_lo (by norm_num) hsq_w_hi
      (by dsimp [l]; norm_num) hC_ge
    dsimp only at hrep_raw
    have hκ_le :
        (2 / 5 : ℝ) * 1 / (2 * (l * (1 - l)) * (49323 / 100000)) -
          (2 / 5 : ℝ) * (6 * l - 3 * l ^ 2 - 3 / 2 - 13 / 20000 -
            3 * (1 - 2 * (l * (1 - l))) * (2 / 25) / (8 * (l * (1 - l)) * 1000)) /
            ((h * (1 - h) + (2 / 25) / 1000) * (49364 / 100000)) ≤
          52 / 125 := by
      dsimp [l, h]
      norm_num
    have hlam_nn : 0 ≤ (n : ℝ) * Mixture.signNoiseBudget P :=
      mul_nonneg (Nat.cast_nonneg n) (Mixture.signNoiseBudget_nonneg P)
    have hrep : centralTailRepair P n k u ≤
        52 * ((n : ℝ) * Mixture.signNoiseBudget P) / (125 * (n : ℝ)) := by
      refine hrep_raw.trans ?_
      have h1 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hκ_le hlam_nn) (Nat.cast_nonneg n)
      refine h1.trans_eq ?_
      ring
    -- 7. Conclude via `centralTail_positiveCdfScore_lt_of_pos_noise`.
    have hu' : u ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hu.1], hu.2⟩
    exact centralTail_positiveCdfScore_lt_of_pos_noise P hP hn hk
      (c := 19987 / 20000) (d₀ := 13 / 20000) (R₀ := 20039 / 20000) (A := 11 / 20)
      (aLow := 1 - B / 1000) (aHigh := (1 - B / 1000)⁻¹)
      le_rfl hinward (by norm_num) (by norm_num) le_rfl hratio
      hBound₀ hBound₁ (by norm_num) le_rfl hAbs₀ hAbs₁
      haLow_ok haLe haHigh_ok hderiv_bounds hu' hs_pos hlam_hi ht_lo ht_hi hbk hrep hbin_le

/-! ## 2. Corrupted-hypothesis refutations -/

/-- **Rejection control 1 (`SmoothingRecurrence`):** the `n ≥ 40` scaled excess cap `< 3 / 10`
in `smoothing_entry_from_40` is strictly false at `n = 2`. -/
theorem smoothing_entry_refuted_at_n2 :
    (3 / 10 : ℝ) <
      2 * (Real.sqrt (2 / 1 : ℝ) * esseenConstant +
        Real.sqrt 2 / (15 * (1 : ℝ) * Real.sqrt 1) +
        2 * Real.sqrt 2 / (25 * (1 : ℝ) ^ 2) - esseenConstant) := by
  rw [div_one, Real.sqrt_one]
  have hsq2 : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hce := certConstCE_lower
  nlinarith

/-- **Rejection control 2 (`ScalarNormalizations / eq. dc:phase-coeff`):** using a positive-phase
lower slope bound `f₀ ≤ a_φ / √w_+` when `u < 0` reverses the required inequality
(`main.tex`, lines 4172–4173). -/
theorem phase_coeff_wrong_direction_on_neg_phase_refuted :
    ∃ (n : ℕ) (δ u v_lo w w_hi M φ_lo f₀ : ℝ),
      0 < n ∧ 0 < v_lo ∧ v_lo ≤ w ∧ w ≤ w_hi ∧
      0 < φ_lo ∧ φ_lo ≤ gaussianPDFReal 0 1 0 ∧
      0 ≤ φ_lo * (1 - M ^ 2 / (2 * (n : ℝ) * v_lo)) ∧
      (∀ t ∈ uIcc (0 : ℝ) u, |δ + t| ≤ M) ∧
      u < 0 ∧
      f₀ ≤ (φ_lo * (1 - M ^ 2 / (2 * (n : ℝ) * v_lo))) / Real.sqrt w_hi ∧
      Real.sqrt (n : ℝ) *
        (gaussianCDF ((δ + u) / Real.sqrt ((n : ℝ) * w)) -
          gaussianCDF (δ / Real.sqrt ((n : ℝ) * w))) < f₀ * u := by
  refine ⟨1, 0, -1, 1, 1, 1, 1, 39886 / 100000, 1 / 10,
    by decide, zero_lt_one, le_rfl, le_rfl, by norm_num, certConstPhi0_lower.le,
    by norm_num, ?_, by norm_num, ?_, ?_⟩
  · intro t ht
    rw [uIcc_of_ge (by norm_num : (-1 : ℝ) ≤ 0)] at ht
    rw [zero_add, abs_le]
    exact ⟨ht.1, ht.2.trans zero_le_one⟩
  · rw [Real.sqrt_one]
    norm_num
  · simp only [Nat.cast_one, one_mul, Real.sqrt_one, div_one, zero_add]
    -- Show `gaussianCDF 0 - gaussianCDF (-1) > 1 / 10` via MVT on `[-1, 0]`.
    have hslope : ∀ x ∈ Icc (-1 : ℝ) 0, (19943 / 100000 : ℝ) ≤ gaussianPDFReal 0 1 x := by
      intro x hx
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      calc
        (19943 / 100000 : ℝ) = (39886 / 100000 : ℝ) * (1 - 1 / 2) := by norm_num
        _ ≤ gaussianPDFReal 0 1 0 * (1 - 1 / 2) :=
          mul_le_mul_of_nonneg_right certConstPhi0_lower.le (by norm_num)
        _ ≤ gaussianPDFReal 0 1 0 * (1 - x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (gaussianPDFReal_pos 0 1 0 (by norm_num)).le
        _ ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_ge_one_sub_half_sq x
    have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (-1 : ℝ) 0)
      (fun x _ => (hasDerivAt_gaussianCDF x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_gaussianCDF x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hasDerivAt_gaussianCDF x).deriv]; exact hslope x (interior_subset hx))
      (-1) (left_mem_Icc.mpr (by norm_num)) 0 (right_mem_Icc.mpr (by norm_num)) (by norm_num)
    linarith

/-- **Rejection control 3 (`CoupledCountEndpointTest / eq. dc:global-tests`):**
omitting step `j = 1` (`[-2 c, -c]`) in `quartic_dominates_staircase_of_step_intervals`
strictly fails global domination at `z = -3 / 2`, even with `p₄ = 1 > 0` and valid `[0, ∞)`,
`[-c, 0]` (`j = 0`), and `(-∞, -2 c]` ray bounds. -/
theorem staircase_missing_step_interval_refuted :
    ∃ (p₀ p₁ p₂ p₃ p₄ c R₀ : ℝ),
      0 < c ∧ 0 ≤ R₀ ∧ 0 < p₄ ∧
      (∀ z : ℝ, 0 ≤ z → 0 ≤ quarticPolyEval p₀ p₁ p₂ p₃ p₄ z + 1) ∧
      (∀ z : ℝ, -c ≤ z ∧ z ≤ 0 → 0 ≤ quarticPolyEval p₀ p₁ p₂ p₃ p₄ z) ∧
      (∀ z : ℝ, z ≤ -2 * c → 0 ≤ quarticPolyEval p₀ p₁ p₂ p₃ p₄ z + R₀ * z / c) ∧
      ∃ z : ℝ,
        quarticPolyEval p₀ p₁ p₂ p₃ p₄ z <
          -(if 0 < z then (1 : ℝ) else 0) + incomingFloorReward c R₀ z := by
  -- `P(z) = (z + 3/2)^4 + 8 (z + 3/2)^2 + 1/2 = 377/16 + (75/2) z + (43/2) z^2 + 6 z^3 + z^4`.
  refine ⟨377 / 16, 75 / 2, 43 / 2, 6, 1, 1, 1,
    one_pos, zero_le_one, one_pos, ?_, ?_, ?_, -3 / 2, ?_⟩
  · intro z _hz
    have hid : quarticPolyEval (377 / 16) (75 / 2) (43 / 2) 6 1 z + 1 =
        (z + 3 / 2) ^ 4 + 8 * (z + 3 / 2) ^ 2 + 3 / 2 := by
      unfold quarticPolyEval; ring
    rw [hid]
    positivity
  · intro z _hz
    have hid : quarticPolyEval (377 / 16) (75 / 2) (43 / 2) 6 1 z =
        (z + 3 / 2) ^ 4 + 8 * (z + 3 / 2) ^ 2 + 1 / 2 := by
      unfold quarticPolyEval; ring
    rw [hid]
    positivity
  · intro z hz
    have hid : quarticPolyEval (377 / 16) (75 / 2) (43 / 2) 6 1 z + 1 * z / 1 =
        (z + 3 / 2) ^ 4 + 8 * (z + 2) ^ 2 + 7 * (-2 - z) + 1 / 2 := by
      unfold quarticPolyEval; ring
    rw [hid]
    have h1 : 0 ≤ (z + 3 / 2) ^ 4 + 8 * (z + 2) ^ 2 := by positivity
    linarith
  · have hval : quarticPolyEval (377 / 16) (75 / 2) (43 / 2) 6 1 (-3 / 2) = 1 / 2 := by
      unfold quarticPolyEval; norm_num
    have hfl : Int.floor (-(-3 / 2 : ℝ) / 1) = 1 := by
      rw [Int.floor_eq_iff]
      norm_num
    unfold incomingFloorReward
    rw [hval, hfl]
    norm_num

/-- **Rejection control 4 (`CoupledCountEndpointTest / Theorem dc:finite-test32`):**
dropping the upper multiplier `χ_hi` (`16` tests instead of `32`) fails when the cubic
bracket is negative (`main.tex`, line 4190). -/
theorem endpoint_16_test_drop_chi_hi_refuted :
    ∃ (n : ℕ) (g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V γ J₄ G lam b χ_lo χ_hi : ℝ),
      0 < n ∧ p ∈ Ioo (0 : ℝ) 1 ∧ 0 ≤ p₄ ∧ 0 < b ∧ 0 < χ_lo ∧ χ_lo < χ_hi ∧ 0 < lam ∧
      0 < endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V γ J₄ G lam b χ_lo ∧
      endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V γ J₄ G lam b χ_hi < 0 := by
  refine ⟨1, 1, 0, 0, 0, 0, 0, 0, 0, 1 / 4, 0, 1, 0, 0, -2, 1, 1, 1 / 10, 2,
    by decide, ⟨by norm_num, by norm_num⟩, le_rfl, one_pos, by norm_num, by norm_num, one_pos,
    ?_, ?_⟩ <;>
  · unfold endpointGateValue quarticShiftedMoments
    norm_num

/-- **Rejection control 5 (`TargetScore`):** replacing the fixed target `T` by a larger
hypothetical score `C > T` in `T * (ρ - ρ_B)` when `ρ < ρ_B` reverses the valid inequality. -/
theorem target_score_replace_fixed_T_by_C_refuted :
    ∃ (T C ρ ρ_B : ℝ),
      0 < T ∧ T < C ∧ 0 < ρ ∧ ρ < ρ_B ∧
      C * (ρ - ρ_B) < T * (ρ - ρ_B) := by
  refine ⟨2 / 5, 1 / 2, 1, 6 / 5, by norm_num, by norm_num, one_pos, by norm_num, ?_⟩
  norm_num

end BerryEsseen
