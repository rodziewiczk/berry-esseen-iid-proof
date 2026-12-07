module

public import BerryEsseen.Analysis.GaussianTailBounds
public import BerryEsseen.Analysis.SignMassAndInwardBounds
public import BerryEsseen.Probability.FiniteSupportFourier
public import BerryEsseen.Probability.SmoothingRecurrence

/-!
# Entry Bounds and Universal Localization for Finite Indices `30 ≤ n ≤ 39`

Establishes shared mathematical entry lemmas across `30 ≤ n ≤ 39`:
1. `esseenConstant_gt_409732183701_div_1000000000000` (`0.409732183701 < C_E`), clearing
   every archived count-forest score cap across `30 ≤ n ≤ 39` (tightest: `0.409732182179`),
   and `esseenConstant_add_charge39_lt_41449_div_100000` (`C_E + 19/4000 < 0.41449`).
2. Universal positive-half-line probability enclosures `(P : Measure ℝ).real (Ioi 0)`
   under `thirdAbsoluteMoment P ≤ 11 / 10` (`B0`) and `thirdAbsoluteMoment P ≤ 6 / 5`
   (`B1` and `[1, 6/5]`), retaining arbitrary zero atoms `P {0} ≥ 0`.
3. Immediate-predecessor smoothing entry bounds:
   - `smoothing_score_cap_from_25`: `C_n < 41 / 100 + 4177 / (13824 * n)` and zero
     predecessor loss `q = 0` for `n ≥ 25` under `C_{n-1} ≤ C_E ≤ C_n`;
   - `smoothing_entry_at_39`: `39 * (C_39 - C_E) < 55887 / 190000 < 3 / 10`,
     `C_39 < 79333 / 190000 < 4226 / 10000`, and zero predecessor loss `q = 0`
     at `n = 39` from `C_38 ≤ C_E ≤ C_39` alone.
4. Optimizer moment and probability localization `finite25_to_39_attainer_rho_and_prob`
   combining `n25_to_39_thirdAbsoluteMoment_lt_six_fifths` with Lemma `j:local:sign-mass`(i).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Sharp `10⁻¹²` Enclosures for `√10` and `esseenConstant` -/

/-- Strict `10⁻¹²` rational lower bound for `√10`. -/
theorem sqrt10_gt_3162277660168_div_1000000000000 :
    (3162277660168 / 1000000000000 : ℝ) < Real.sqrt 10 := by
  have hsq : ((3162277660168 / 1000000000000 : ℝ)) ^ 2 < 10 := by norm_num
  have h10 : Real.sqrt 10 ^ 2 = (10 : ℝ) := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg (10 : ℝ)]

/-- Sharp `10⁻¹²` rational lower bound `409732183701 / 1000000000000 < esseenConstant`,
discharging `scoreCap < esseenConstant` for every `30 ≤ n ≤ 39` count certificate. -/
theorem esseenConstant_gt_409732183701_div_1000000000000 :
    (409732183701 / 1000000000000 : ℝ) < esseenConstant := by
  rw [esseenConstant_eq_phi0]
  have hφ : (398942280401 / 1000000000000 : ℝ) < gaussianPDFReal 0 1 0 := by
    simpa [phi0RatLo] using phi0RatLo_lt
  have h10 := sqrt10_gt_3162277660168_div_1000000000000
  have hprod :
      (3 + (3162277660168 / 1000000000000 : ℝ)) * (398942280401 / 1000000000000 : ℝ) <
        (3 + Real.sqrt 10) * gaussianPDFReal 0 1 0 := by
    calc
      (3 + (3162277660168 / 1000000000000 : ℝ)) * (398942280401 / 1000000000000 : ℝ) <
          (3 + Real.sqrt 10) * (398942280401 / 1000000000000 : ℝ) :=
        mul_lt_mul_of_pos_right (by linarith only [h10]) (by norm_num)
      _ ≤ (3 + Real.sqrt 10) * gaussianPDFReal 0 1 0 :=
        mul_le_mul_of_nonneg_left hφ.le (by positivity)
  have hrat :
      (409732183701 / 1000000000000 : ℝ) * 6 <
        (3 + (3162277660168 / 1000000000000 : ℝ)) * (398942280401 / 1000000000000 : ℝ) := by
    norm_num
  linarith only [hprod, hrat]

/-- Upper bound `esseenConstant + 19 / 4000 < 41449 / 100000` converting the charged
`n = 39` target `C_E + 741 / (4000 * 39) = C_E + 19 / 4000` into `C_39 < 0.41449`. -/
theorem esseenConstant_add_charge39_lt_41449_div_100000 :
    esseenConstant + (19 / 4000 : ℝ) < (41449 / 100000 : ℝ) := by
  linarith only [certConstCE_upper]

/-! ## 2. Universal Sign-Mass Enclosures Retaining Arbitrary Zero Atoms -/

private theorem neg_add_pos_prob_le_one (P : ProbabilityMeasure ℝ) :
    (P : Measure ℝ).real (Iio 0) + (P : Measure ℝ).real (Ioi 0) ≤ 1 := by
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => lt_asymm hx1 hx2
  have hunion :
      (P : Measure ℝ).real (Iio 0 ∪ Ioi 0) =
        (P : Measure ℝ).real (Iio 0) + (P : Measure ℝ).real (Ioi 0) :=
    measureReal_union hdisj measurableSet_Ioi
  have hle : (P : Measure ℝ).real (Iio 0 ∪ Ioi 0) ≤ (P : Measure ℝ).real univ :=
    measureReal_mono (subset_univ _)
  rw [probReal_univ] at hle
  linarith only [hunion, hle]

/-- Universal positive-mass localization under `thirdAbsoluteMoment P ≤ 11 / 10` (`B0`),
with no support, gap, or atom-free assumption:
`(P : Measure ℝ).real (Ioi 0) ∈ (11261 / 30250, 18989 / 30250)`. -/
theorem StandardizedLaw.pos_prob_mem_Ioo_of_rho_le_eleven_tenths
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ)) :
    (P : Measure ℝ).real (Ioi 0) ∈ Ioo (11261 / 30250 : ℝ) (18989 / 30250) := by
  have hρ_nn : 0 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos.le
  have hρ_sq : (thirdAbsoluteMoment P) ^ 2 ≤ (121 / 100 : ℝ) := by
    have h1 : (thirdAbsoluteMoment P) ^ 2 ≤ (11 / 10 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hρ_nn hρ 2
    linarith only [h1]
  have hp_nn : 0 ≤ (P : Measure ℝ).real (Ioi 0) := measureReal_nonneg
  have hq_nn : 0 ≤ (P : Measure ℝ).real (Iio 0) := measureReal_nonneg
  have hpos := hP.pos_prob_mul_rho_sq_gt_rational
  have hneg := hP.neg_prob_mul_rho_sq_gt_rational
  have hsum := neg_add_pos_prob_le_one P
  have hp_gt : (11261 / 30250 : ℝ) < (P : Measure ℝ).real (Ioi 0) := by
    have hmul : (thirdAbsoluteMoment P) ^ 2 * (P : Measure ℝ).real (Ioi 0) ≤
        (121 / 100 : ℝ) * (P : Measure ℝ).real (Ioi 0) :=
      mul_le_mul_of_nonneg_right hρ_sq hp_nn
    linarith only [hpos, hmul]
  have hq_gt : (11261 / 30250 : ℝ) < (P : Measure ℝ).real (Iio 0) := by
    have hmul : (thirdAbsoluteMoment P) ^ 2 * (P : Measure ℝ).real (Iio 0) ≤
        (121 / 100 : ℝ) * (P : Measure ℝ).real (Iio 0) :=
      mul_le_mul_of_nonneg_right hρ_sq hq_nn
    linarith only [hneg, hmul]
  exact ⟨hp_gt, by linarith only [hq_gt, hsum]⟩

/-- Coarse `(37 / 100, 63 / 100)` positive-mass localization on `B0` (`ρ ≤ 11 / 10`). -/
theorem StandardizedLaw.pos_prob_mem_Ioo_37_63_of_rho_le_eleven_tenths
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ)) :
    (P : Measure ℝ).real (Ioi 0) ∈ Ioo (37 / 100 : ℝ) (63 / 100) := by
  obtain ⟨hlo, hhi⟩ := hP.pos_prob_mem_Ioo_of_rho_le_eleven_tenths hρ
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Universal positive-mass localization under `thirdAbsoluteMoment P ≤ 6 / 5`,
with no support, gap, or atom-free assumption:
`(P : Measure ℝ).real (Ioi 0) ∈ (11261 / 36000, 24739 / 36000)`. -/
theorem StandardizedLaw.pos_prob_mem_Ioo_of_rho_le_six_fifths
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ≤ (6 / 5 : ℝ)) :
    (P : Measure ℝ).real (Ioi 0) ∈ Ioo (11261 / 36000 : ℝ) (24739 / 36000) := by
  have hρ_nn : 0 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos.le
  have hρ_sq : (thirdAbsoluteMoment P) ^ 2 ≤ (36 / 25 : ℝ) := by
    have h1 : (thirdAbsoluteMoment P) ^ 2 ≤ (6 / 5 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hρ_nn hρ 2
    linarith only [h1]
  have hp_nn : 0 ≤ (P : Measure ℝ).real (Ioi 0) := measureReal_nonneg
  have hq_nn : 0 ≤ (P : Measure ℝ).real (Iio 0) := measureReal_nonneg
  have hpos := hP.pos_prob_mul_rho_sq_gt_rational
  have hneg := hP.neg_prob_mul_rho_sq_gt_rational
  have hsum := neg_add_pos_prob_le_one P
  have hp_gt : (11261 / 36000 : ℝ) < (P : Measure ℝ).real (Ioi 0) := by
    have hmul : (thirdAbsoluteMoment P) ^ 2 * (P : Measure ℝ).real (Ioi 0) ≤
        (36 / 25 : ℝ) * (P : Measure ℝ).real (Ioi 0) :=
      mul_le_mul_of_nonneg_right hρ_sq hp_nn
    linarith only [hpos, hmul]
  have hq_gt : (11261 / 36000 : ℝ) < (P : Measure ℝ).real (Iio 0) := by
    have hmul : (thirdAbsoluteMoment P) ^ 2 * (P : Measure ℝ).real (Iio 0) ≤
        (36 / 25 : ℝ) * (P : Measure ℝ).real (Iio 0) :=
      mul_le_mul_of_nonneg_right hρ_sq hq_nn
    linarith only [hneg, hmul]
  exact ⟨hp_gt, by linarith only [hq_gt, hsum]⟩

/-- Coarse `(31 / 100, 69 / 100)` positive-mass localization under `ρ ≤ 6 / 5`. -/
theorem StandardizedLaw.pos_prob_mem_Ioo_31_69_of_rho_le_six_fifths
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ≤ (6 / 5 : ℝ)) :
    (P : Measure ℝ).real (Ioi 0) ∈ Ioo (31 / 100 : ℝ) (69 / 100) := by
  obtain ⟨hlo, hhi⟩ := hP.pos_prob_mem_Ioo_of_rho_le_six_fifths hρ
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-! ## 3. Immediate-Predecessor Smoothing Entry Bounds (`25 ≤ n ≤ 38` and `n = 39`) -/

/-- Immediate-predecessor smoothing entry cap for `n ≥ 25` (`main.tex`, `j:smoothing:entry25`):
gives the index-dependent score cap `optimalConstant n < 41 / 100 + 4177 / (13824 * n)`
used on `35 ≤ n ≤ 38` together with zero predecessor loss `q = 0`. -/
theorem smoothing_score_cap_from_25
    {n : ℕ} (hn : 25 ≤ n)
    (hpred : optimalConstant (n - 1) ≤ esseenConstant)
    (hge : esseenConstant ≤ optimalConstant n) :
    0 ≤ (n : ℝ) * (optimalConstant n - esseenConstant) ∧
      (n : ℝ) * (optimalConstant n - esseenConstant) < 4177 / 13824 ∧
      optimalConstant n < (41 / 100 : ℝ) + 4177 / (13824 * (n : ℝ)) ∧
      (n : ℝ) * max 0 (optimalConstant (n - 1) - optimalConstant n) = 0 ∧
      (∀ P : ProbabilityMeasure ℝ, StandardizedLaw P →
        (n : ℝ) * max 0 (normalizedScore P (n - 1) - optimalConstant n) = 0) := by
  obtain ⟨hexc, _, _, _, hlossP⟩ := smoothing_entry_from_25 hn hpred hge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_lt : optimalConstant n - esseenConstant < 4177 / (13824 * (n : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [hexc]
  refine ⟨mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hge), hexc,
    by linarith only [hdiff_lt, esseenConstant_lt_41_div_100], ?_, hlossP⟩
  rw [max_eq_left (by linarith only [hpred, hge]), mul_zero]

/-- Sharp single-predecessor smoothing entry bound at `n = 39`:
assuming only `optimalConstant 38 ≤ esseenConstant ≤ optimalConstant 39` (with `v = 38 > 36`
and `39 / 38 < (51 / 50)^2`), yields `39 * (C_39 - C_E) < 55887 / 190000 < 3 / 10`,
`C_39 < 79333 / 190000 < 4226 / 10000`, and zero predecessor loss `q = 0`. -/
theorem smoothing_entry_at_39
    (hpred : optimalConstant 38 ≤ esseenConstant)
    (hge : esseenConstant ≤ optimalConstant 39) :
    0 ≤ (39 : ℝ) * (optimalConstant 39 - esseenConstant) ∧
      (39 : ℝ) * (optimalConstant 39 - esseenConstant) < 55887 / 190000 ∧
      (39 : ℝ) * (optimalConstant 39 - esseenConstant) < 3 / 10 ∧
      optimalConstant 39 < 79333 / 190000 ∧
      optimalConstant 39 < 4226 / 10000 ∧
      (39 : ℝ) * max 0 (optimalConstant 38 - optimalConstant 39) = 0 ∧
      (∀ P : ProbabilityMeasure ℝ, StandardizedLaw P →
        (39 : ℝ) * max 0 (normalizedScore P 38 - optimalConstant 39) = 0) := by
  have hexc_le :=
    scaled_excess_le_of_pred_le_esseenConstant (n := 39) (by omega : 2 ≤ 39) (by simpa using hpred)
  dsimp only at hexc_le
  set v : ℝ := ((38 : ℕ) : ℝ)
  set s : ℝ := Real.sqrt (((39 : ℕ) : ℝ) / v)
  have hv_eq : v = 38 := by norm_num [v]
  have hv_pos : 0 < v := by linarith only [hv_eq]
  have hv_sqrt_gt : (6 : ℝ) < Real.sqrt v := by
    have h36 : (6 : ℝ) ^ 2 < v := by linarith only [hv_eq]
    have hv_sq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
    nlinarith [Real.sqrt_nonneg v]
  have hs_gt_one : 1 < s := by
    dsimp [s]
    have hgt : 1 < ((39 : ℕ) : ℝ) / v := by
      rw [one_lt_div hv_pos]
      norm_num [v]
    have hs_sq : Real.sqrt (((39 : ℕ) : ℝ) / v) ^ 2 = ((39 : ℕ) : ℝ) / v :=
      Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (((39 : ℕ) : ℝ) / v)]
  have hs_lt : s < 51 / 50 := by
    dsimp [s]
    have hlt_sq : ((39 : ℕ) : ℝ) / v < (51 / 50 : ℝ) ^ 2 := by norm_num [v]
    have hs_sq : Real.sqrt (((39 : ℕ) : ℝ) / v) ^ 2 = ((39 : ℕ) : ℝ) / v :=
      Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (((39 : ℕ) : ℝ) / v)]
  have ht1 : esseenConstant / (s + 1) < 41 / 200 := by
    have hs2 : 2 < s + 1 := by linarith only [hs_gt_one]
    calc
      esseenConstant / (s + 1) < (41 / 100 : ℝ) / (s + 1) :=
        div_lt_div_of_pos_right esseenConstant_lt_41_div_100 (by linarith only [hs2])
      _ < (41 / 100 : ℝ) / 2 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hs2
      _ = 41 / 200 := by norm_num
  have ht2 : s / 15 < 51 / 750 := by linarith only [hs_lt]
  have ht3 : 2 * s / (25 * Real.sqrt v) < 51 / 3750 := by
    have hden_pos : 0 < 25 * Real.sqrt v := by positivity
    rw [div_lt_iff₀ hden_pos]
    calc
      2 * s < 2 * (51 / 50 : ℝ) := mul_lt_mul_of_pos_left hs_lt (by norm_num)
      _ = (51 / 3750 : ℝ) * (25 * 6) := by norm_num
      _ < (51 / 3750 : ℝ) * (25 * Real.sqrt v) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hv_sqrt_gt (by norm_num)) (by norm_num)
  have hbrace_lt :
      esseenConstant / (s + 1) + s / 15 + 2 * s / (25 * Real.sqrt v) <
        41 / 200 + 51 / 750 + 51 / 3750 := by linarith only [ht1, ht2, ht3]
  have hexc_lt : (39 : ℝ) * (optimalConstant 39 - esseenConstant) < 55887 / 190000 := by
    have hexc_le' :
        (39 : ℝ) * (optimalConstant 39 - esseenConstant) ≤
          (39 / 38 : ℝ) * (esseenConstant / (s + 1) + s / 15 + 2 * s / (25 * Real.sqrt v)) := by
      simpa [v, s] using hexc_le
    calc
      (39 : ℝ) * (optimalConstant 39 - esseenConstant) ≤
          (39 / 38 : ℝ) * (esseenConstant / (s + 1) + s / 15 + 2 * s / (25 * Real.sqrt v)) :=
        hexc_le'
      _ < (39 / 38 : ℝ) * (41 / 200 + 51 / 750 + 51 / 3750) :=
        mul_lt_mul_of_pos_left hbrace_lt (by norm_num)
      _ = 55887 / 190000 := by norm_num
  have hC39_lt : optimalConstant 39 < 79333 / 190000 := by
    have hdiff : optimalConstant 39 - esseenConstant < 1433 / 190000 := by linarith only [hexc_lt]
    linarith only [hdiff, esseenConstant_lt_41_div_100]
  refine ⟨by linarith only [hge], hexc_lt, by linarith only [hexc_lt],
    hC39_lt, by linarith only [hC39_lt], ?_, ?_⟩
  · rw [max_eq_left (by linarith only [hpred, hge]), mul_zero]
  · intro P hP
    have hscore_le : normalizedScore P 38 ≤ optimalConstant 39 :=
      (normalizedScore_le_optimalConstant hP 38).trans (hpred.trans hge)
    rw [max_eq_left (by linarith only [hscore_le]), mul_zero]

/-! ## 4. Optimizer Moment and Positive-Mass Localization on `25 ≤ n ≤ 39` -/

/-- Every attaining standardized pair `(P, H)` on `25 ≤ n ≤ 39` under
`optimalConstant (n - 1) ≤ esseenConstant < optimalConstant n` satisfies
`thirdAbsoluteMoment P < 6 / 5` and
`(P : Measure ℝ).real (Ioi 0) ∈ (11261 / 36000, 24739 / 36000)`. -/
theorem finite25_to_39_attainer_rho_and_prob
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn25 : 25 ≤ n) (hn39 : n ≤ 39)
    (hpred : optimalConstant (n - 1) ≤ esseenConstant)
    (hfail : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    thirdAbsoluteMoment P < (6 / 5 : ℝ) ∧
      (P : Measure ℝ).real (Ioi 0) ∈ Ioo (11261 / 36000 : ℝ) (24739 / 36000) := by
  have hρ := n25_to_39_thirdAbsoluteMoment_lt_six_fifths hP hn25 hn39 hpred hfail hmax
  exact ⟨hρ, hP.pos_prob_mem_Ioo_of_rho_le_six_fifths hρ.le⟩

end BerryEsseen

end
