module

public import BerryEsseen.Analysis.Floor42FourierLow
public import BerryEsseen.Analysis.Floor42FourierHigh
public import BerryEsseen.Analysis.FourierModulusProfile
public import BerryEsseen.Probability.AcquisitionGapClearance
public import BerryEsseen.Probability.AcquisitionPhaseLocation

/-!
# Floor-40 Fourier remainder, `pearsonZr`, gap-width `d`, and clearance bounds (`40 ≤ n`)

Provides all exact rational Fourier, moment, gap-width, relative-remainder,
central-gap clearance, and Gaussian phase-smoothing bounds at index floor `N = 40`
(covering `40 ≤ n ≤ 42` and all `40 ≤ n`):

1. **Low-frequency scale and `InitialBox40` (`N = 40`, `R = 4`, `M = 6`, `g = 37/20`):**
   - `lowLambda 40 ≤ 651 / 500` and `lowLambda N ≤ 4 / 3 ≤ 3 / 2` for all `40 ≤ N`.
   - `StandardizedLaw.initialBox40_fourierRemainder_le_rational`:
     `|fourierRemainderE P n H| ≤ 49 / 4 + (1 / 4) * |H|` for all `40 ≤ n`.

2. **`AcquisitionFourier40` (`40 ≤ N ≤ n`, `|x| ≤ 4`, `M ≤ 6`, `|γ| ≤ g ≤ 37/20`):**
   - `StandardizedLaw.fourierRemainder_le_acquisitionPrice_of_40` using the existing
     `acquisitionFourierK` and `acquisitionFourierS`.
   - Whole box `(6, 37/20)` at `N = 40`: `K ≤ 31 / 10`, `S ≤ 2 / 9`.
   - `Floor40Entry` box `(56407/27125, 6/5)` at `N = 40`: `K ≤ 3 / 2`, `S ≤ 3 / 25`.

3. **Radius-sensitive `Floor40Fourier` (`R = 96/25`, `N = 40`, `40 ≤ n`):**
   - `Floor40Fourier.actual_event40`, `Floor40Fourier.actual_universal40`,
     and `Floor40Fourier.actual_radial40` with certified prices at
     `r ∈ {21/20, 11/10, 23/20, 6/5, 37/20}`.
   - Opposite-sign gap Fourier bounds `Floor40Fourier.actual_gap_event40`,
     `Floor40Fourier.actual_gap_radial40`, and `Floor40Fourier.actual_gap_table40`
     (`r ∈ {21/20, 11/10, 23/20, 6/5}`, `D ∈ {3/2, 1, 3/4, 1/2}`), including
     `actual_gap_rho120_D1`: `|fourierRemainderE P n H| ≤ 410 / 1000 + (89 / 1000) * |H|`.

4. **`pearsonZr`, `d` (`oppositeMass`, `gapWidth`), `AcquisitionGapClearance`, and smoothing:**
   - Exact `Floor40Entry` moment/Pearson bounds (`|β| < 177/500`, `|γ| ≤ 19/25`,
     `M₅ ≤ 557/100`, `|a| ≤ 1/12`, `pearsonZr ≤ 681/100`, `|z| ≤ 227/4000`).
   - `N = 40` signed-grid relative remainder (`< (47/5) * ρ` on `ρ < 37/20`;
     `< (24/5) * ρ` and `< (23/5) * ρ` on `ρ < 6/5`), defect price (`40 ≤ n`),
     central-gap existence and symmetric clearances (`7/100`, `1/5`, `1/4`),
     raw threshold bounds (`|H| < 83/10`, `|H| < 53/10`, `|H| < 26/5`),
     and phase-smoothing bounds (`conservation_feedback_values_of_attains` at `N = 40`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Low-frequency scale `lowLambda` and `InitialBox40` (`N = 40`, `R = 4`, `M = 6`, `g = 37/20`) -/

private theorem exp_neg_le_grid_power_40 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + x / 256) ^ 256 := by
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    (1 + x / 256) ^ 256 ≤ (Real.exp (x / 256)) ^ 256 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (x / 256)]) 256
    _ = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- Exact decimal square-root enclosure `6.32 ≤ √40 ≤ 6.33`. -/
theorem sqrt40_bounds : (158 / 25 : ℝ) ≤ Real.sqrt 40 ∧ Real.sqrt 40 ≤ 633 / 100 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

/-- Exact rational upper bound `lowLambda 40 ≤ 651 / 500` (`1.302`). -/
theorem lowLambda_40_le : lowLambda 40 ≤ 651 / 500 := by
  unfold lowLambda
  have hpow : (((40 : ℝ) / (40 - 1)) ^ ((3 : ℝ) / 2)) ^ 2 = ((40 : ℝ) / (40 - 1)) ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), hpow]
  have hpi : Real.pi < 355 / 113 := certConstPi_upper
  linarith only [hpi]

/-- Uniform extension of `lowLambda N ≤ 4 / 3` down to `40 ≤ N`. -/
theorem lowLambda_le_four_thirds_of_40 {N : ℕ} (hN : 40 ≤ N) : lowLambda N ≤ 4 / 3 := by
  have h : (40 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : (N : ℝ) / ((N : ℝ) - 1) ≤ 40 / 39 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h1 : 1 ≤ (N : ℝ) / ((N : ℝ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hp : ((N : ℝ) / ((N : ℝ) - 1)) ^ ((3 : ℝ) / 2) ≤ ((N : ℝ) / ((N : ℝ) - 1)) ^ 2 := by
    rw [← Real.rpow_natCast _ 2]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  unfold lowLambda
  exact (mul_le_mul certFourierConstSqrtPi2_upper.le
    (hp.trans (pow_le_pow_left₀ (by linarith) hr 2))
    (Real.rpow_nonneg (by linarith) _) (by norm_num)).trans (by norm_num)

/-- Coarser uniform bound `lowLambda N ≤ 3 / 2` for `40 ≤ N`. -/
theorem lowLambda_le_three_halves_of_40 {N : ℕ} (hN : 40 ≤ N) : lowLambda N ≤ 3 / 2 :=
  (lowLambda_le_four_thirds_of_40 hN).trans (by norm_num)

/-- Constant and threshold slope from the fixed `InitialBox40` Fourier floor (`N = 40`). -/
def initialBox40FourierConstant : ℝ :=
  (16 / 25) * (triangleLowL0 (lowLambda 40) (lowLambda 40 / 2) (3 / 8) (1 / 8) (37 / 20) +
    highBasicSum 6 (separatedPairMassLower 6 1) 1 (1 / 4) (2 / separatedPairMassLower 6 1) 40 +
    pairedLowL2 (1 / 8) (3 / 8) 96 (37 / 20) (1 / 4) (1 / 4) / Real.sqrt 40)

/-- Threshold slope from the fixed `InitialBox40` Fourier floor (`N = 40`). -/
def initialBox40FourierSlope : ℝ :=
  (16 / 25) * triangleLowLH (lowLambda 40) (1 / 8) (37 / 20)

theorem StandardizedLaw.initialBox40_fourierRemainder_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 4) (hM : fourthMoment P ≤ 6)
    (hr : thirdAbsoluteMoment P ≤ 37 / 20) :
    |fourierRemainderE P n H| ≤ initialBox40FourierConstant + initialBox40FourierSlope * |H| := by
  obtain ⟨h5, h6⟩ := initialBox_fifth_sixth_moment_le hR hM
  have hg := (abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hr
  have hA : |fourierCoeffA P| ≤ 1 / 8 := by
    rw [fourierCoeffA, abs_le]
    have hm0 : 0 ≤ fourthMoment P := integral_nonneg fun x => by positivity
    constructor <;> linarith
  have hZ : |fourierCoeffZ P| ≤ 3 / 8 := by
    rw [fourierCoeffZ, abs_le]
    rw [abs_le] at hg h5
    constructor <;> linarith [hg.1, hg.2, h5.1, h5.2]
  have hint := integrable_sixth_of_ae_abs_le hR
  have h4 := integrable_fourth_of_sixth hint
  have hd : (1 : ℝ) ^ 2 < 2 := by norm_num
  have h := hP.abs_fourierRemainderE_le_uniform_triangle_basic_16_25 hint
    (N := 40) (by norm_num) (by exact_mod_cast hn) H hA hZ hM h6 hg le_rfl le_rfl le_rfl
    (a₀ := 1 / 4) (by norm_num) (by norm_num)
    (b₀ := 1 / 4) (by norm_num) (by norm_num)
    (measurableSet_separatedPairEvent 1) (hP.separatedPairMassLower_pos h4 hM hd)
    (hP.separatedPairEvent_mass_lower h4 hM hd) (by norm_num)
    (ae_separation_separatedPairEvent P 1) (r := 1 / 4) (by norm_num) le_rfl
    (hP.pairCondSqDist_separatedPairEvent_le h4 hM hd)
    (by norm_num [highCStar, highQuadC, min_def])
    (by norm_num [separatedPairMassLower, highCoreSineSlope])
    (by norm_num [separatedPairMassLower]) (by norm_num)
  unfold initialBox40FourierConstant initialBox40FourierSlope
  linarith only [h]

private theorem initialBox40_series_bounds :
    highSeriesS3 ≤ 1203 / 1000 ∧ highSeriesS5 (1 / 4) ≤ 429 / 100 := by
  have hset : Finset.Icc (1 : ℕ) 20 =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20} := by decide
  norm_num [highSeriesS3, highSeriesS5, hset]

private theorem initialBox40_high_core_le : highTerm2 (1 / 18) (1 / 4) 36 40 ≤ 472 / 100 := by
  obtain ⟨h3, h5⟩ := initialBox40_series_bounds
  have hs : (2357 / 10000 : ℝ) ≤ Real.sqrt (1 / 18) := Real.le_sqrt_of_sq_le (by norm_num)
  have hp : (111 / 20 : ℝ) ≤ Real.pi ^ ((3 : ℝ) / 2) := by
    rw [pi_rpow_three_halves]
    have hpi : (157 / 50 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
    have hh := mul_le_mul hpi certFourierConstSqrtPi_lower.le
      (by norm_num : (0 : ℝ) ≤ 4431 / 2500) Real.pi_pos.le
    linarith
  have hh : (2818 / 1000 : ℝ) ≤ highCoreSineSlope (1 / 4) := by norm_num [highCoreSineSlope]
  have hd : (4 * (111 / 20) * (2818 / 1000) * (2357 / 10000) : ℝ) ≤
      4 * Real.pi ^ ((3 : ℝ) / 2) * highCoreSineSlope (1 / 4) * Real.sqrt (1 / 18) :=
    mul_le_mul (mul_le_mul (by linarith) hh (by norm_num) (by positivity)) hs (by norm_num)
      (by positivity)
  unfold highTerm2
  dsimp only
  have hc := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 36) (by norm_num) hd
  have he : highSeriesS3 + 3 * highSeriesS5 (1 / 4) / (40 * (1 / 18) * highCoreSineSlope (1 / 4) ^ 2) ≤
      1933 / 1000 := by
    unfold highCoreSineSlope
    norm_num
    linarith only [h3, h5]
  have hpos := highSeriesS5_pos (r := (1 / 4 : ℝ)) le_rfl
  have hs3 := highSeriesS3_pos
  have hnonneg :
      0 ≤ highSeriesS3 + 3 * highSeriesS5 (1 / 4) / (40 * (1 / 18) * highCoreSineSlope (1 / 4) ^ 2) :=
    add_nonneg hs3.le (div_nonneg (mul_nonneg (by norm_num) hpos.le) (by positivity))
  exact (mul_le_mul hc he hnonneg (by norm_num)).trans (by norm_num)

private theorem initialBox40_high_sum_le :
    highBasicSum 6 (1 / 18) 1 (1 / 4) 36 40 ≤ 1746 / 100 := by
  obtain ⟨hsL, hsU⟩ := sqrt40_bounds
  have hπ2 : ((157 / 50 : ℝ) ^ 2) ≤ Real.pi ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_d6]) 2
  have h₁ : highTerm1 6 40 ≤ 23 / 100 := by
    unfold highTerm1
    rw [neg_mul, show (40 : ℝ) * highCStar 6 = 65 / 16 by norm_num [highCStar, highQuadC, min_def]]
    have he := exp_neg_le_grid_power_40 (by norm_num : (0 : ℝ) ≤ 65 / 16)
    exact (mul_le_mul (by linarith : 2 * Real.sqrt 40 ≤ 2 * (633 / 100)) he
      (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have h₃ : highTerm3 (1 / 18) (1 / 4) 36 40 ≤ 385 / 100 := by
    unfold highTerm3
    dsimp only
    have hfac : 36 * Real.sqrt 40 / (2 * Real.pi ^ 2) ≤ (36 * (633 / 100)) / (2 * (157 / 50) ^ 2) :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) (by linarith)
    simp only [neg_mul]
    apply (mul_le_mul hfac (exp_neg_le_grid_power_40 (by positivity)) (Real.exp_pos _).le
      (by norm_num)).trans
    norm_num [highCoreSineSlope]
  have h₄ : highTerm4 (1 / 18) 1 40 ≤ 626 / 100 := by
    unfold highTerm4 highHalfPeriodKappa highCutoffB
    dsimp only
    have hexp : -(40 : ℝ) * (1 / 18 * (23 / 48) ^ 2 * 1 ^ 2) * (9 / 10) ^ 2 = -(529 / 1280) := by
      norm_num
    have hden : 2 * (9 / 10 : ℝ) ^ 4 * (1 / 18 * (23 / 48) ^ 2 * 1 ^ 2) * Real.sqrt 40 =
        (42849 / 2560000 : ℝ) * Real.sqrt 40 := by ring
    rw [hexp, hden]
    have he : Real.exp (-(529 / 1280 : ℝ)) ≤ 1 / (1 + (529 / 1280 : ℝ) / 256) ^ 256 :=
      exp_neg_le_grid_power_40 (by norm_num)
    exact (div_le_div₀ (by positivity) he (by positivity)
      (mul_le_mul_of_nonneg_left hsL (by norm_num))).trans (by norm_num)
  have h₅ : highTerm5 (1 / 18) 40 ≤ 235 / 100 := by
    unfold highTerm5 highCutoffB
    have hexp : -(40 : ℝ) * (1 / 18) * (23 / 48) ^ 2 = -(2645 / 5184) := by norm_num
    have hden : Real.sqrt 40 / (2 * (9 / 10 : ℝ) ^ 2) = Real.sqrt 40 / (81 / 50 : ℝ) := by norm_num
    rw [hexp, hden]
    have he : Real.exp (-(2645 / 5184 : ℝ)) ≤ 1 / (1 + (2645 / 5184 : ℝ) / 256) ^ 256 :=
      exp_neg_le_grid_power_40 (by norm_num)
    exact (mul_le_mul (div_le_div_of_nonneg_right hsU (by norm_num)) he
      (Real.exp_pos _).le (by positivity)).trans (by norm_num)
  have h₆ : highTerm6 6 40 ≤ 5 / 100 := by
    norm_num [highTerm6, highTailRationalL]
    have hs : Real.sqrt 5 ≤ 9 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have he := exp_neg_le_grid_power_40 (by norm_num : (0 : ℝ) ≤ 5)
    apply (mul_le_mul (mul_le_mul hsU he (Real.exp_pos _).le (by norm_num))
      (show _ ≤ 14 / 47 + (9 / 4 : ℝ) / 3 by linarith only [hs]) (by positivity) (by positivity)).trans
    norm_num
  unfold highBasicSum
  linarith only [h₁, initialBox40_high_core_le, h₃, h₄, h₅, h₆]

/-- Certified rational bounds for `InitialBox40` (`N = 40`): `K ≤ 49 / 4` and `S ≤ 1 / 4`. -/
theorem initialBox40Fourier_rational_bounds :
    initialBox40FourierConstant ≤ 49 / 4 ∧ initialBox40FourierSlope ≤ 1 / 4 := by
  have hh : highBasicSum 6 (separatedPairMassLower 6 1) 1 (1 / 4)
      (2 / separatedPairMassLower 6 1) 40 ≤ 1746 / 100 := by
    convert initialBox40_high_sum_le using 1
    norm_num [separatedPairMassLower]
  have hL : pairedLowL2 (1 / 8) (3 / 8) 96 (37 / 20) (1 / 4) (1 / 4) ≤ 594 / 100 := by
    norm_num [pairedLowL2, pairedLowB, pairedLowE]
  have hL' : pairedLowL2 (1 / 8) (3 / 8) 96 (37 / 20) (1 / 4) (1 / 4) / Real.sqrt 40 ≤ 94 / 100 := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
    linarith only [hL, sqrt40_bounds.1]
  unfold initialBox40FourierConstant initialBox40FourierSlope triangleLowLH triangleLowL0
  constructor <;> linarith only [hh, lowLambda_40_le, hL']

/-- Rational `InitialBox40` Fourier remainder bound (`40 ≤ n`, `R = 4`, `M = 6`, `g = 37/20`). -/
theorem StandardizedLaw.initialBox40_fourierRemainder_le_rational {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 4) (hM : fourthMoment P ≤ 6)
    (hr : thirdAbsoluteMoment P ≤ 37 / 20) :
    |fourierRemainderE P n H| ≤ 49 / 4 + (1 / 4) * |H| :=
  (hP.initialBox40_fourierRemainder_le hn H hR hM hr).trans
    (add_le_add initialBox40Fourier_rational_bounds.1
      (mul_le_mul_of_nonneg_right initialBox40Fourier_rational_bounds.2 (abs_nonneg H)))

/-! ## 2. `AcquisitionFourier40` (`40 ≤ N ≤ n`, whole box `(6, 37/20)` & `Floor40Entry` box `(56407/27125, 6/5)`) -/

private theorem exp_price_40 {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ acquisitionExpPrice x := by
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    (1 + x / 32) ^ 32 ≤ (Real.exp (x / 32)) ^ 32 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (x / 32)]) 32
    _ = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- Strict positivity of `acquisitionSqrtLo N` for `40 ≤ N`. -/
theorem acquisitionSqrtLo_pos_of_40 {N : ℕ} (hN : 40 ≤ N) : 0 < acquisitionSqrtLo N := by
  have h : 1 ≤ Nat.sqrt (10000 * N) := Nat.le_sqrt'.mpr (by omega)
  unfold acquisitionSqrtLo
  positivity

private theorem sqrt_mass_lower_40 {M : ℝ} (hM : 1 ≤ M) :
    7 / (M + 11) ≤ Real.sqrt (acquisitionPairMass M) := by
  apply Real.le_sqrt_of_sq_le
  unfold acquisitionPairMass separatedPairMassLower
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]
  nlinarith only [sq_nonneg (M - 5)]

private theorem high_core_price_40 {M : ℝ} (hM : 1 ≤ M) (N : ℕ) :
    highTerm2 (acquisitionPairMass M) (1 / 4) (2 / acquisitionPairMass M) N ≤
      (2 / acquisitionPairMass M) / (4 * (111 / 20) * highCoreSineSlope (1 / 4) * (7 / (M + 11))) *
        (1203 / 1000 + 3 * (429 / 100) / ((N : ℝ) * acquisitionPairMass M * (highCoreSineSlope (1 / 4)) ^ 2)) := by
  have ha : 0 < acquisitionPairMass M := by
    unfold acquisitionPairMass separatedPairMassLower
    exact div_pos (by norm_num) (by linarith)
  have hp : (111 / 20 : ℝ) ≤ Real.pi ^ ((3 : ℝ) / 2) := by
    rw [pi_rpow_three_halves]
    have hpi : (157 / 50 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
    have hh := mul_le_mul hpi certFourierConstSqrtPi_lower.le
      (by norm_num : (0 : ℝ) ≤ 4431 / 2500) Real.pi_pos.le
    linarith
  have hh : 0 < highCoreSineSlope (1 / 4) := by norm_num [highCoreSineSlope]
  have hr : (0 : ℝ) < 7 / (M + 11) := div_pos (by norm_num) (by linarith)
  have hd : 4 * (111 / 20) * highCoreSineSlope (1 / 4) * (7 / (M + 11)) ≤
      4 * Real.pi ^ ((3 : ℝ) / 2) * highCoreSineSlope (1 / 4) * Real.sqrt (acquisitionPairMass M) := by
    gcongr
    exact sqrt_mass_lower_40 hM
  have hs := highSeriesS5_pos (r := (1 / 4 : ℝ)) le_rfl
  obtain ⟨h3, h5⟩ := initialBox40_series_bounds
  unfold highTerm2
  dsimp only
  apply mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hd) _
    (by positivity [highSeriesS3_pos]) (by positivity)
  exact add_le_add h3 (div_le_div_of_nonneg_right (by linarith only [h5]) (by positivity))

/-- Extension of `highRefinedSum_le_acquisitionHighPrice` to all `N ≥ 40`. -/
theorem highRefinedSum_le_acquisitionHighPrice_of_40 {N : ℕ} (_hN : 40 ≤ N) {M : ℝ}
    (hM : 1 ≤ M) (h6 : M ≤ 6) :
    highRefinedSum M (acquisitionPairMass M) (1 / 2) (1 / 4) (2 / acquisitionPairMass M) N ≤
      acquisitionHighPrice N M := by
  let a := acquisitionPairMass M
  let s := acquisitionSqrtHi N
  let h := highCoreSineSlope (1 / 4)
  let k := highHalfPeriodKappa a (1 / 2) * highCutoffB ^ 2
  have ha : 0 < a := (by norm_num : (0 : ℝ) < 1 / 6).trans_le (acquisitionPairMass_ge_sixth hM h6)
  have hh : 0 < h := by norm_num [h, highCoreSineSlope]
  have hk : 0 ≤ k := by
    dsimp [k, highHalfPeriodKappa, highCutoffB]
    positivity
  have hs := (acquisitionSqrt_bounds N).2
  have hs0 : 0 ≤ s := (Real.sqrt_nonneg _).trans hs
  have hNN : 0 ≤ (N : ℝ) := by positivity
  have hc : 0 ≤ highChordCq M := by unfold highChordCq; linarith
  have hslope : 0 < highChordSlope M := by unfold highChordSlope; linarith
  have hu₁ : highTerm1Opt M N ≤ 2 * s * acquisitionExpPrice ((N : ℝ) * highChordCq M) *
      highTailRationalL ((N : ℝ) * highChordSlope M / 4) := by
    unfold highTerm1Opt
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by dsimp [s]; linarith) (exp_price_40 (mul_nonneg hNN hc)) (Real.exp_pos _).le
        (by positivity)) (highTailRationalL_pos (by positivity)).le
  have hπ : ((157 / 50 : ℝ) ^ 2) ≤ Real.pi ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_d6]) 2
  have hu₃ : highTerm3 a (1 / 4) (2 / a) N ≤ (2 / a) * s / (2 * (157 / 50) ^ 2) *
      acquisitionExpPrice ((N : ℝ) * a * h ^ 2 * (1 / 4) ^ 2) := by
    unfold highTerm3
    dsimp only
    simp only [neg_mul]
    apply mul_le_mul _ (exp_price_40 (by positivity)) (Real.exp_pos _).le (by positivity)
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hs (by positivity))
      (by norm_num) (by linarith only [hπ])
  have hu₄ : highTerm4Opt a (1 / 2) N ≤
      s * acquisitionExpPrice ((N : ℝ) * k) * highTailRationalL ((N : ℝ) * k) / (2 * highCutoffB ^ 2) := by
    unfold highTerm4Opt
    dsimp only
    rw [show -(N : ℝ) * highHalfPeriodKappa a (1 / 2) * highCutoffB ^ 2 = -((N : ℝ) * k) by
        dsimp [k]; ring,
      show (N : ℝ) * highHalfPeriodKappa a (1 / 2) * highCutoffB ^ 2 = (N : ℝ) * k by
        dsimp [k]; ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul hs (exp_price_40 (by positivity)) (Real.exp_pos _).le hs0)
        (highTailRationalL_pos (by positivity)).le) (by positivity)
  have hu₅ : highTerm5 a N ≤ s / (2 * highCutoffB ^ 2) * acquisitionExpPrice ((N : ℝ) * a * (23 / 48) ^ 2) := by
    unfold highTerm5
    simp only [neg_mul]
    exact mul_le_mul (div_le_div_of_nonneg_right hs (by positivity)) (exp_price_40 (by positivity))
      (Real.exp_pos _).le (by positivity)
  have hu₆ : highTerm6 M N ≤ s * acquisitionExpPrice ((N : ℝ) / 8) *
      (2 * highTailRationalL ((N : ℝ) / 8) + 9 / 4 / 3) := by
    have sq5 : Real.sqrt (M - 1) ≤ 9 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hp := highTailRationalL_pos (by positivity : (0 : ℝ) ≤ (N : ℝ) / 8)
    unfold highTerm6
    rw [neg_div]
    apply mul_le_mul (mul_le_mul hs (exp_price_40 (by positivity)) (Real.exp_pos _).le hs0) _
      (by positivity) _
    · linarith
    · exact mul_nonneg hs0 ((Real.exp_pos _).le.trans (exp_price_40 (by positivity)))
  have ht₁ : (if 0 < highChordSlope M then min (highTerm1 M N) (highTerm1Opt M N)
      else highTerm1 M N) ≤ highTerm1Opt M N := by simp [hslope]
  unfold highRefinedSum acquisitionHighPrice
  dsimp only
  linarith only [ht₁.trans hu₁, high_core_price_40 hM N, hu₃,
    (min_le_right (highTerm4 a (1 / 2) N) _).trans hu₄, hu₅, hu₆]

private theorem moments_le_four_40 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 4) {M g : ℝ} (hM : fourthMoment P ≤ M)
    (hg : |thirdSignedMoment P| ≤ g) :
    |fourierCoeffA P| ≤ acquisitionLowA M ∧ |fourierCoeffZ P| ≤ acquisitionLowZ M g ∧
      sixthMoment P ≤ 16 * M := by
  have h6 := integrable_sixth_of_ae_abs_le hR
  have h4 := integrable_fourth_of_sixth h6
  have _h41 := hP.one_le_fourthMoment h4
  have hf : fifthAbsoluteMoment P ≤ 4 * fourthMoment P := by
    unfold fifthAbsoluteMoment fourthMoment
    rw [← integral_const_mul]
    apply integral_mono_ae (integrable_abs_pow_of_ae_abs_le hR 5) (h4.const_mul _)
    filter_upwards [hR] with x hx
    rw [pow_succ, pow_abs, abs_of_nonneg (show 0 ≤ x ^ 4 by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have hs : sixthMoment P ≤ 16 * fourthMoment P := by
    unfold sixthMoment fourthMoment
    rw [← integral_const_mul]
    apply integral_mono_ae h6 (h4.const_mul _)
    filter_upwards [hR] with x hx
    have hx2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at hx2
    calc
      x ^ 6 = x ^ 2 * x ^ 4 := by ring
      _ ≤ 16 * x ^ 4 := mul_le_mul_of_nonneg_right (by norm_num at hx2; exact hx2) (by positivity)
  constructor
  · rw [fourierCoeffA, acquisitionLowA, abs_le]
    constructor <;> linarith [le_max_left (2 : ℝ) (M - 3), le_max_right (2 : ℝ) (M - 3)]
  constructor
  · rw [fourierCoeffZ, acquisitionLowZ, abs_le]
    have h5 := abs_le.mp (abs_fifthSignedMoment_le_fifthAbsoluteMoment P)
    have hγ := abs_le.mp hg
    constructor <;> linarith [h5.1, h5.2, hγ.1, hγ.2]
  · linarith

/-- Uniform `AcquisitionFourier` price valid from floor `N ≥ 40` (`N ≤ n`). -/
theorem StandardizedLaw.fourierRemainder_le_acquisitionPrice_of_40 {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {N n : ℕ} (hN : 40 ≤ N) (hn : N ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 4) {M g : ℝ} (hM : fourthMoment P ≤ M)
    (h6 : M ≤ 6) (hg : |thirdSignedMoment P| ≤ g) (hgu : g ≤ 37 / 20) :
    |fourierRemainderE P n H| ≤ acquisitionFourierK N M g + acquisitionFourierS M g * |H| := by
  have hint := integrable_sixth_of_ae_abs_le hR
  have h4 := integrable_fourth_of_sixth hint
  have h1 : 1 ≤ M := (hP.one_le_fourthMoment h4).trans hM
  have h40 : (40 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  obtain ⟨hA, hZ, hS⟩ := moments_le_four_40 hP hR hM hg
  have ha := acquisitionPairMass_ge_sixth h1 h6
  have hstar : (13 / 128 : ℝ) ≤ highCStar M := by
    unfold highCStar highQuadC
    apply le_min <;> linarith
  have h3 : 1 ≤ 2 * (N : ℝ) * (acquisitionPairMass M * highCoreSineSlope (1 / 4) ^ 2 * (1 / 4) ^ 2) := by
    have h := mul_le_mul h40 ha (by norm_num) hNpos.le
    norm_num [highCoreSineSlope]
    nlinarith only [h]
  have h5 : 1 ≤ 2 * (N : ℝ) * (acquisitionPairMass M * (23 / 48) ^ 2) := by
    nlinarith only [mul_le_mul h40 ha (by norm_num) hNpos.le]
  have hgate : (1 / 4 : ℝ) ≤ (N : ℝ) * highHalfPeriodKappa (acquisitionPairMass M) (1 / 2) * highCutoffB ^ 2 := by
    unfold highHalfPeriodKappa highCutoffB
    nlinarith only [mul_le_mul h40 ha (by norm_num) hNpos.le]
  have hfreq := lowLambda_le_four_thirds_of_40 hN
  have hb : (3 / 8 : ℝ) ≤ (45 - M) * (1 - 2 / (N : ℝ)) / 96 := by
    have hh : 1 - 2 / (40 : ℝ) ≤ 1 - 2 / (N : ℝ) :=
      sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h40) 1
    have hprod := mul_le_mul (by linarith : (39 : ℝ) ≤ 45 - M) hh (by norm_num) (by linarith)
    linarith
  have hraw := hP.abs_fourierRemainderE_le_uniform_triangle_refined_16_25 hint
    (N := (N : ℝ)) (by linarith) (by exact_mod_cast hn) H hA hZ hM hS hg hgu hfreq
    (c₁ := 2 / 3) (by linarith) (a₀ := 12 / 25) (by norm_num)
    (by rw [le_div_iff₀ (by positivity)]; linarith) (b₀ := 3 / 8) (by norm_num) hb
    (measurableSet_separatedPairEvent (1 / 2))
    (hP.separatedPairMassLower_pos h4 hM (by norm_num : (1 / 2 : ℝ) ^ 2 < 2))
    (hP.separatedPairEvent_mass_lower h4 hM (by norm_num)) (by norm_num)
    (ae_separation_separatedPairEvent P (1 / 2)) (r := 1 / 4) (by norm_num) le_rfl
    (hP.pairCondSqDist_separatedPairEvent_le h4 hM (by norm_num))
    (by nlinarith only [mul_le_mul h40 hstar (by norm_num) hNpos.le]) h3 h5 (by linarith)
    (by intro _; unfold highChordCq
        have hp := mul_le_mul h40 (show (13 / 128 : ℝ) ≤ (1 / 8 - (M + 3) / 384) by linarith)
          (by norm_num) hNpos.le
        nlinarith only [hp])
    hgate
  have hL := pairedLowL2_nonneg_of_M6 (acquisitionLowA M) (acquisitionLowZ M g)
    (show 0 ≤ 16 * M by linarith) g (by norm_num : (0 : ℝ) < 12 / 25) (by norm_num : (0 : ℝ) < 3 / 8)
  have hdiv := div_le_div_of_nonneg_left hL (acquisitionSqrtLo_pos_of_40 hN) (acquisitionSqrt_bounds N).1
  have hhigh := highRefinedSum_le_acquisitionHighPrice_of_40 hN h1 h6
  unfold acquisitionFourierK acquisitionFourierS
  change _ ≤ (16 / 25) * (_ + highRefinedSum M (acquisitionPairMass M) (1 / 2) (1 / 4)
    (2 / acquisitionPairMass M) (N : ℝ) + _ + _) at hraw
  linarith only [hraw, hhigh, hdiv]

/-- Verified `AcquisitionFourier40` prices on the whole box `(6, 37/20)` and the
`Floor40Entry` box `(56407/27125, 6/5)` at `N = 40`. -/
theorem acquisitionFourier40_box_prices :
    (acquisitionFourierK 40 6 (37 / 20) ≤ 31 / 10 ∧ acquisitionFourierS 6 (37 / 20) ≤ 2 / 9) ∧
    (acquisitionFourierK 40 (56407 / 27125) (6 / 5) ≤ 3 / 2 ∧
      acquisitionFourierS (56407 / 27125) (6 / 5) ≤ 3 / 25) := by
  norm_num
    [acquisitionFourierK, acquisitionFourierS, acquisitionHighPrice, acquisitionLowZ,
     acquisitionLowA, acquisitionSqrtHi, acquisitionSqrtLo, acquisitionPairMass,
     separatedPairMassLower, highHalfPeriodKappa, highCoreSineSlope, highCutoffB,
     highChordSlope, highChordCq, highTailRationalL, acquisitionExpPrice,
     triangleLowL0, triangleLowLH, pairedLowL2, pairedLowB, pairedLowE,
     show Nat.sqrt (10000 * 40) = 632 by symm; exact Nat.eq_sqrt.mpr (by decide),
     show Nat.sqrt 400000 = 632 by symm; exact Nat.eq_sqrt.mpr (by decide)]

/-- `AcquisitionFourier40` on the whole box `(R = 4, M = 6, g = 37/20)` for `40 ≤ n`. -/
theorem StandardizedLaw.acquisition40_fourier_le_thirtyOneTenths {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 4) (hM : fourthMoment P ≤ 6)
    (hr : thirdAbsoluteMoment P ≤ 37 / 20) :
    |fourierRemainderE P n H| ≤ 31 / 10 + (2 / 9) * |H| :=
  (hP.fourierRemainder_le_acquisitionPrice_of_40 (by decide : 40 ≤ 40) hn H hR hM le_rfl
    ((abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hr) le_rfl).trans
    (add_le_add acquisitionFourier40_box_prices.1.1
      (mul_le_mul_of_nonneg_right acquisitionFourier40_box_prices.1.2 (abs_nonneg H)))

/-- Quarter-slope wrapper of `acquisition40_fourier_le_thirtyOneTenths` (`40 ≤ n`). -/
theorem StandardizedLaw.acquisition40_fourier_le_thirtyOneTenths_quarter {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 4) (hM : fourthMoment P ≤ 6)
    (hr : thirdAbsoluteMoment P ≤ 37 / 20) :
    |fourierRemainderE P n H| ≤ 31 / 10 + (1 / 4) * |H| :=
  (hP.acquisition40_fourier_le_thirtyOneTenths hn H hR hM hr).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg H)))

/-- `AcquisitionFourier40` on the `Floor40Entry` box `(M = 56407/27125, g = 6/5)` for `40 ≤ n`. -/
theorem StandardizedLaw.acquisition40_entry_fourier_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 4)
    (hM : fourthMoment P ≤ 56407 / 27125)
    (hr : thirdAbsoluteMoment P ≤ 6 / 5) :
    |fourierRemainderE P n H| ≤ 3 / 2 + (3 / 25) * |H| :=
  (hP.fourierRemainder_le_acquisitionPrice_of_40 (by decide : 40 ≤ 40) hn H hR hM (by norm_num)
    ((abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hr) (by norm_num)).trans
    (add_le_add acquisitionFourier40_box_prices.2.1
      (mul_le_mul_of_nonneg_right acquisitionFourier40_box_prices.2.2 (abs_nonneg H)))

/-- Quarter-slope wrapper of `acquisition40_entry_fourier_le` (`40 ≤ n`). -/
theorem StandardizedLaw.acquisition40_entry_fourier_le_quarter {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 4)
    (hM : fourthMoment P ≤ 56407 / 27125)
    (hr : thirdAbsoluteMoment P ≤ 6 / 5) :
    |fourierRemainderE P n H| ≤ 3 / 2 + (1 / 4) * |H| :=
  (hP.acquisition40_entry_fourier_le hn H hR hM hr).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg H)))

/-! ## 3. Radius-sensitive `Floor40Fourier` (`R = 96/25`, `N = 40`, `40 ≤ n`) -/

namespace Floor40Fourier

open Floor42Fourier

/-- Six-piece high-frequency rational price at `N = 40`. -/
def highPrice40 (M a d r m : ℚ) : ℚ :=
  let t := rootHi 40
  let h := sineSlope r
  let b := (9 / 10 : ℚ)
  let k := kappa a d
  let first := min (2 * t * expUpper (40 * cStar M))
    (2 * t * expUpper (40 * chord M) * rationalTail (40 * rate M / 4))
  let core := m / (4 * (333 / 106) * (4431 / 2500) * h * rootLo a) *
    (S3 + 3 * S5 r / (40 * a * h ^ 2))
  let wings := m * t / (2 * (333 / 106 : ℚ) ^ 2) * expUpper (40 * a * h ^ 2 * r ^ 2)
  let half := min (expUpper (40 * k * b ^ 2) / (2 * b ^ 4 * k * rootLo 40))
    (t * expUpper (40 * k * b ^ 2) * rationalTail (40 * k * b ^ 2) / (2 * b ^ 2))
  first + core + wings + half + t / (2 * b ^ 2) * expUpper (40 * a * (23 / 48 : ℚ) ^ 2)
    + t * expUpper (40 / 8) * (2 * rationalTail (40 / 8) + rootHi (M - 1) / 3)

/-- Universal separated-pair high-frequency price at `N = 40`. -/
def universalHigh40 (M w : ℚ) : ℚ :=
  highPrice40 M (universalMass M) (3 / 5) w (2 / universalMass M)

/-- High-frequency floor monotonicity tests at `N = 40`. -/
def guards40 (M a d w : ℚ) : Prop :=
  1 ≤ M ∧ M ≤ 6 ∧ 0 < rootLo a ∧ 0 < a ∧ 0 < d ∧ 0 < w ∧ w ≤ 1 / 4 ∧
  1 ≤ 80 * cStar M ∧ 1 ≤ 80 * (a * sineSlope w ^ 2 * w ^ 2) ∧
  1 ≤ 80 * (a * (23 / 48 : ℚ) ^ 2) ∧ 1 / 4 ≤ 40 * kappa a d * (9 / 10 : ℚ) ^ 2

instance (M a d w : ℚ) : Decidable (guards40 M a d w) := by
  unfold guards40
  infer_instance

/-- Radius-sensitive affine threshold slope at `N = 40`. -/
def slope40 (M g : ℚ) : ℚ :=
  (16 / 25) * ((651 / 500) * lowA M + 251 * g ^ 2 / 4800)

/-- Radius-sensitive affine intercept at `N = 40` (`R = 96/25`). -/
def intercept40 (M g eta high : ℚ) : ℚ :=
  let A := lowA M
  let Z := lowZ M g eta
  let L := (651 / 500) * Z + (651 / 1000) * A * g + 251 * g ^ 3 / 17280
  let E := radius * eta / 720 + g ^ 2 / 72 + (1 / 2 + g ^ 2 / 144) ^ 3 / 5
  let B := A + Z / 2 + E / 4
  let b := (45 - M) * (1 - 2 / 40) / 96
  (16 / 25) * (L + high + (E / (2 * (39 / 80) ^ 2) + B ^ 2 / (2 * b ^ 3)) / rootLo 40)

theorem lowLambda_floor40 : lowLambda 40 ≤ 651 / 500 :=
  BerryEsseen.lowLambda_40_le

private theorem cast_rate (M : ℚ) : (rate M : ℝ) = highChordSlope M := by
  simp [rate, highChordSlope]
private theorem cast_chord (M : ℚ) : (chord M : ℝ) = highChordCq M := by
  simp [chord, highChordCq]
private theorem cast_cStar (M : ℚ) : (cStar M : ℝ) = highCStar M := by
  simp [cStar, highCStar, highQuadC]
private theorem cast_sine (r : ℚ) : (sineSlope r : ℝ) = highCoreSineSlope r := by
  simp [sineSlope, highCoreSineSlope]
private theorem cast_kappa (a d : ℚ) : (kappa a d : ℝ) = highHalfPeriodKappa a d := by
  simp [kappa, highHalfPeriodKappa]
private theorem cast_tail (x : ℚ) : (rationalTail x : ℝ) = highTailRationalL x := by
  simp [rationalTail, highTailRationalL]
private theorem cast_S3 : (S3 : ℝ) = highSeriesS3 := by simp [S3, highSeriesS3]
private theorem cast_S5 (r : ℚ) : (S5 r : ℝ) = highSeriesS5 r := by simp [S5, highSeriesS5]

/-- Real cast of `guards40` checks for the `N = 40` refined HIGH bound. -/
theorem guards40_real {M a d r : ℚ} (h : guards40 M a d r) :
    0 < (a : ℝ) ∧ 0 < (d : ℝ) ∧ 0 < (r : ℝ) ∧ (r : ℝ) ≤ 1 / 4 ∧
    1 ≤ 2 * 40 * highCStar M ∧ 1 ≤ 2 * 40 * ((a : ℝ) * highCoreSineSlope r ^ 2 * (r : ℝ) ^ 2) ∧
    1 ≤ 2 * 40 * ((a : ℝ) * (23 / 48 : ℝ) ^ 2) ∧
    (0 < highChordSlope M → 1 ≤ 2 * 40 * highChordCq M) ∧
    1 / 4 ≤ 40 * highHalfPeriodKappa a d * highCutoffB ^ 2 := by
  obtain ⟨_, hM, _, ha, hd, hr, hr', h1, h3, h5, h4⟩ := h
  refine ⟨by exact_mod_cast ha, by exact_mod_cast hd, by exact_mod_cast hr,
    by simpa using (Rat.cast_le (K := ℝ)).2 hr', ?_, ?_, ?_, ?_, ?_⟩
  · simpa [show (2 : ℝ) * 40 = 80 by norm_num, ← cast_cStar] using (Rat.cast_le (K := ℝ)).2 h1
  · simpa [show (2 : ℝ) * 40 = 80 by norm_num, ← cast_sine] using (Rat.cast_le (K := ℝ)).2 h3
  · simpa [show (2 : ℝ) * 40 = 80 by norm_num] using (Rat.cast_le (K := ℝ)).2 h5
  · intro _
    unfold highChordCq
    have hM' : (M : ℝ) ≤ 6 := by exact_mod_cast hM
    linarith
  · simpa [← cast_kappa, highCutoffB] using (Rat.cast_le (K := ℝ)).2 h4

/-- Certified rational upper bound `highRefinedSum M a d r m 40 ≤ highPrice40 M a d r m`. -/
theorem high40_le {M a d r m : ℚ} (h : guards40 M a d r) (hm : 0 ≤ m) :
    highRefinedSum M a d r m 40 ≤ (highPrice40 M a d r m : ℝ) := by
  obtain ⟨h1, h6, hlo, ha, _, hr, hr', hcs, _, _, _⟩ := h
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have hroot : 0 < (rootLo a : ℝ) := by exact_mod_cast hlo
  obtain ⟨_, hsl, _⟩ := root_bounds ha.le
  obtain ⟨_, hslo, hshi⟩ := root_bounds (x := 40) (by decide)
  norm_num only [Rat.cast_ofNat] at hslo hshi
  have h40' : 0 ≤ (rootHi 40 : ℝ) := (Real.sqrt_nonneg _).trans hshi
  have hS := highCoreSineSlope_pos (by exact_mod_cast hr : (0 : ℝ) < r)
    (by simpa using (Rat.cast_le (K := ℝ)).2 hr')
  have hSq : 0 < sineSlope r := by exact_mod_cast (cast_sine r ▸ hS)
  have h6' : (M : ℝ) ≤ 6 := by exact_mod_cast h6
  have hrq : 0 < rate M := by unfold rate; linarith
  have hsr : 0 < highChordSlope M := by rw [← cast_rate]; exact_mod_cast hrq
  have hcq : 0 ≤ chord M := by unfold chord; linarith
  have hca : 0 ≤ cStar M := by linarith only [hcs]
  have hk : 0 < kappa a d := by unfold kappa; positivity
  have hkr : 0 < highHalfPeriodKappa a d := by rw [← cast_kappa]; exact_mod_cast hk
  have exp1 := exp_bound (x := 40 * cStar M) (by positivity)
  have exp1' := exp_bound (x := 40 * chord M) (by positivity)
  have exp3 := exp_bound (x := 40 * a * sineSlope r ^ 2 * r ^ 2) (by positivity)
  have exp4 := exp_bound (x := 40 * kappa a d * (9 / 10) ^ 2) (by positivity)
  have exp5 := exp_bound (x := 40 * a * (23 / 48) ^ 2) (by positivity)
  have exp6 := exp_bound (x := 40 / 8) (by norm_num)
  push_cast at exp1 exp1' exp3 exp4 exp5 exp6
  simp only [cast_cStar, cast_chord, cast_sine, cast_kappa] at exp1 exp1' exp3 exp4
  have hπsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 333 / 106) certConstPi_lower.le 2
  have hπ : (333 / 106 : ℝ) * (4431 / 2500) ≤ Real.pi ^ ((3 : ℝ) / 2) := by
    rw [pi_rpow_three_halves]
    exact mul_le_mul certConstPi_lower.le certFourierConstSqrtPi_lower.le (by norm_num) Real.pi_pos.le
  have hrootM := (root_bounds (x := M - 1) (by linarith only [h1])).2.2
  push_cast at hrootM
  unfold highPrice40
  push_cast
  simp only [cast_sine, cast_kappa, cast_S3, cast_S5, cast_tail]
  push_cast
  simp only [cast_rate, cast_kappa]
  unfold highRefinedSum
  rw [show (if 0 < highChordSlope M then min (highTerm1 M 40) (highTerm1Opt M 40)
      else highTerm1 M 40) = min (highTerm1 M 40) (highTerm1Opt M 40) from ite_eq_left hsr]
  have hp : 0 ≤ highTailRationalL (40 * highChordSlope M / 4) := (highTailRationalL_pos (by positivity)).le
  have h4p : 0 ≤ highTailRationalL (40 * highHalfPeriodKappa a d * (9 / 10 : ℝ) ^ 2) :=
    (highTailRationalL_pos (by positivity)).le
  have h5p := highSeriesS5_pos (by simpa using (Rat.cast_le (K := ℝ)).2 hr')
  have h6p : 0 ≤ highTailRationalL (40 / 8 : ℝ) := (highTailRationalL_pos (by norm_num)).le
  have hterm2 : highTerm2 a r m 40 ≤ (m : ℝ) / (4 * (333 / 106) * (4431 / 2500) *
      highCoreSineSlope r * (rootLo a : ℝ)) *
      (highSeriesS3 + 3 * highSeriesS5 r / (40 * (a : ℝ) * highCoreSineSlope r ^ 2)) := by
    unfold highTerm2
    apply mul_le_mul_of_nonneg_right _ (by positivity [highSeriesS3_pos])
    apply div_le_div_of_nonneg_left hm' (by positivity)
    rw [mul_assoc (4 : ℝ) (333 / 106)]
    gcongr
  apply add_le_add
  · apply add_le_add
    · apply add_le_add
      · apply add_le_add
        · apply add_le_add
          · apply min_le_min
            · unfold highTerm1
              rw [neg_mul]
              gcongr
            · unfold highTerm1Opt
              rw [neg_mul]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (by gcongr) exp1' (Real.exp_pos _).le (by positivity)) hp
          · exact hterm2
        · unfold highTerm3
          dsimp only
          simp only [neg_mul]
          apply mul_le_mul _ exp3 (Real.exp_pos _).le (by positivity)
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hshi hm') (by norm_num)
            (mul_le_mul_of_nonneg_left hπsq (by norm_num))
      · apply min_le_min
        · unfold highTerm4 highCutoffB
          dsimp only
          simp only [neg_mul]
          have h40lo : 0 < (rootLo 40 : ℝ) := by
            exact_mod_cast (show 0 < rootLo 40 by decide +kernel)
          exact div_le_div₀ ((Real.exp_pos _).le.trans exp4) exp4 (by positivity [hkr, h40lo])
            (mul_le_mul_of_nonneg_left hslo (by positivity))
        · unfold highTerm4Opt highCutoffB
          simp only [neg_mul]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul hshi exp4 (Real.exp_pos _).le h40') h4p
    · unfold highTerm5 highCutoffB
      simp only [neg_mul]
      exact mul_le_mul (div_le_div_of_nonneg_right hshi (by positivity)) exp5 (Real.exp_pos _).le
        (by positivity)
  · unfold highTerm6
    rw [neg_div]
    apply mul_le_mul (mul_le_mul hshi exp6 (Real.exp_pos _).le h40') _ (by positivity)
      (mul_nonneg h40' ((Real.exp_pos _).le.trans exp6))
    gcongr

/-- Radius-sensitive Fourier bound at `40 ≤ n` for an admissible pair-separation event `E`. -/
theorem actual_event40 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (radius : ℝ)) {M g eta a d w m : ℚ}
    (hM : fourthMoment P ≤ M) (hg : |thirdSignedMoment P| ≤ g) (hgu : g ≤ 37 / 20)
    (heta : fifthAbsoluteMoment P ≤ eta) (h : guards40 M a d w)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (ha : (a : ℝ) ≤ (pairLaw P).real E)
    (hd : ∀ᵐ p ∂(pairLaw P).restrict E, (d : ℝ) ≤ |p.1 - p.2|)
    (hm : pairCondSqDist P E ≤ (m : ℝ)) :
    |fourierRemainderE P n H| ≤ (intercept40 M g eta (highPrice40 M a d w m) : ℝ) +
      (slope40 M g : ℝ) * |H| := by
  obtain ⟨ha', hd', hw, hw', h1, h3, h5, h1', h4'⟩ := guards40_real h
  obtain ⟨hA, hZ, h6⟩ := low_prices hP hR hM hg hgu heta
  have hM' : (M : ℝ) ≤ 6 := by exact_mod_cast h.2.1
  have hb : 0 < (45 - (M : ℝ)) * (1 - 2 / 40) / 96 := by linarith
  have hη : 0 ≤ (eta : ℝ) := (integral_nonneg (fun x : ℝ => pow_nonneg (abs_nonneg x) 5)).trans heta
  have hRη : 0 ≤ (radius : ℝ) * eta := mul_nonneg (by norm_num [radius]) hη
  have hr := hP.abs_fourierRemainderE_le_uniform_triangle_refined_16_25
    (integrable_sixth_of_ae_abs_le hR) (N := 40) (by norm_num) (by exact_mod_cast hn) H
    hA hZ hM h6 hg (by simpa using (Rat.cast_le (K := ℝ)).2 hgu) lowLambda_floor40
    (c₁ := 651 / 1000) (by linarith only [lowLambda_floor40]) (a₀ := 39 / 80) (by norm_num)
    (by norm_num) hb (by ring_nf; rfl) hE ha' ha hd' hd hw hw' hm h1 h3 h5 (by norm_num) h1' h4'
  have hhi := high40_le h (by exact_mod_cast ((pairCondSqDist_nonneg P E).trans hm))
  have hzero : 0 < (rootLo 40 : ℝ) := by exact_mod_cast (show 0 < rootLo 40 by decide +kernel)
  have hs := (root_bounds (x := 40) (by decide)).2.1
  norm_num only [Rat.cast_ofNat] at hs
  have hL := div_le_div_of_nonneg_left
    (pairedLowL2_nonneg_of_M6 (lowA M : ℝ) (lowZ M g eta : ℝ) hRη (g : ℝ)
      (by norm_num : (0 : ℝ) < 39 / 80) hb)
    hzero hs
  unfold triangleLowL0 triangleLowLH at hr
  unfold intercept40 slope40
  push_cast
  unfold pairedLowL2 pairedLowE pairedLowB at hL hr
  unfold pairedLowE at hL hr
  linarith only [hr, hhi, hL]

theorem universal_guards40 {M w : ℚ} (h1 : 1 ≤ M) (h6 : M ≤ 6)
    (hw : 1 / 8 ≤ w) (hw' : w ≤ 1 / 4) : guards40 M (universalMass M) (3 / 5) w := by
  have ha : 7 / 50 ≤ universalMass M := by
    unfold universalMass
    rw [le_div_iff₀ (by linarith)]
    linarith
  have ha0 : 0 < universalMass M := by linarith only [ha]
  have hh : 1 ≤ Nat.sqrt ⌊universalMass M * 10 ^ 16⌋₊ := by
    apply Nat.le_sqrt'.2
    exact (Nat.le_floor_iff (by positivity)).2 (by push_cast; linarith only [ha])
  have hsq : 0 < rootLo (universalMass M) := by unfold rootLo; positivity
  have hw0 : 0 < w := by linarith
  have hs : 14 / 5 ≤ sineSlope w := by
    unfold sineSlope
    nlinarith only [pow_le_pow_left₀ hw0.le hw' 2]
  have hsw := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 14 / 5) hs 2)
    (pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 1 / 8) hw 2) (sq_nonneg _) (sq_nonneg _)
  refine ⟨h1, h6, hsq, ha0, by norm_num, hw0, hw', ?_, ?_, ?_, ?_⟩
  · unfold cStar
    have hu : (1 / 80 : ℚ) ≤ min ((1 / 4) / 2 - (M + 3) * (1 / 4) ^ 2 / 24)
        ((81 / 100) / 2 - (M + 3) * (81 / 100) ^ 2 / 24) :=
      le_min (by linarith) (by linarith)
    linarith only [hu]
  · nlinarith only [mul_le_mul ha hsw (by norm_num) ha0.le]
  · linarith only [ha]
  · unfold kappa
    linarith only [ha]

/-- Universal separated-pair Fourier bound at `40 ≤ n` (`R = 96/25`). -/
theorem actual_universal40 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (radius : ℝ)) {M g eta w : ℚ}
    (hM : fourthMoment P ≤ M) (h6 : M ≤ 6)
    (hg : |thirdSignedMoment P| ≤ g) (hgu : g ≤ 37 / 20) (heta : fifthAbsoluteMoment P ≤ eta)
    (hw : 1 / 8 ≤ w) (hw' : w ≤ 1 / 4) :
    |fourierRemainderE P n H| ≤ (intercept40 M g eta (universalHigh40 M w) : ℝ) +
      (slope40 M g : ℝ) * |H| := by
  have h4 := integrable_fourth_of_ae_abs_le hR
  have h1 : 1 ≤ M := by exact_mod_cast (hP.one_le_fourthMoment h4).trans hM
  have hm : (universalMass M : ℝ) = separatedPairMassLower M (3 / 5) := by
    simp [universalMass, separatedPairMassLower]
  exact actual_event40 hP hn H hR hM hg hgu heta (universal_guards40 h1 h6 hw hw')
    (measurableSet_separatedPairEvent (3 / 5))
    (by rw [hm]; exact hP.separatedPairEvent_mass_lower h4 hM (by norm_num))
    (by simpa using ae_separation_separatedPairEvent P (3 / 5))
    (by simpa [hm] using hP.pairCondSqDist_separatedPairEvent_le h4 hM (by norm_num : (3 / 5 : ℝ) ^ 2 < 2))

/-- Radial fourth-moment upper bound over `ℚ` (`R = 96/25`). -/
def radialFourth (r : ℚ) : ℚ :=
  min (radius * r) (1 + (radius + 1) ^ 2 / (radius + 1 / 2) * (r - 1))

/-- Radial fifth-moment upper bound over `ℚ` (`R = 96/25`). -/
def radialFifth (r : ℚ) : ℚ :=
  min (radius * radialFourth r)
    (1 + (radius ^ 3 + 2 * radius ^ 2 + 3 * radius + 3 / 2) / (radius + 1 / 2) * (r - 1))

theorem radialFourth_cast (r : ℚ) :
    (radialFourth r : ℝ) = compensatedRadialM4 radius r := by
  simp [radialFourth, compensatedRadialM4]

theorem radialFifth_cast (r : ℚ) :
    (radialFifth r : ℝ) = compensatedRadialM5 radius r := by
  simp [radialFifth, compensatedRadialM5, radialFourth_cast]

/-- Anchor skewness cap from `thirdAbsoluteMoment P ≤ r`. -/
def radialSkew (r : ℚ) : ℚ := min r (rootHi ((r - 1) * (r + 5 / 3)))

/-- Decidable predicate certifying an affine Fourier price at `N = 40` from `rho ≤ r`. -/
def radialPrices40 (r w A B : ℚ) : Prop :=
  intercept40 (radialFourth r) (radialSkew r) (radialFifth r)
      (universalHigh40 (radialFourth r) w) ≤ A ∧ slope40 (radialFourth r) (radialSkew r) ≤ B

instance (r w A B : ℚ) : Decidable (radialPrices40 r w A B) := by
  unfold radialPrices40
  infer_instance

/-- Radial support moments and anchor skewness bound for `|x| ≤ 96/25`, `rho ≤ r ≤ 37/20`. -/
theorem radial_moments40 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (radius : ℝ)) {r : ℚ}
    (hr : thirdAbsoluteMoment P ≤ r) (hr' : r ≤ 37 / 20) :
    fourthMoment P ≤ (radialFourth r : ℝ) ∧ radialFourth r ≤ 6 ∧
    |thirdSignedMoment P| ≤ (radialSkew r : ℝ) ∧ radialSkew r ≤ 37 / 20 ∧
    fifthAbsoluteMoment P ≤ (radialFifth r : ℝ) := by
  have h1r : (1 : ℝ) ≤ r := hP.thirdAbsoluteMoment_ge_one.trans hr
  have hq : 0 ≤ (r - 1) * (r + 5 / 3) := by
    have : 1 ≤ r := by exact_mod_cast h1r
    exact mul_nonneg (by linarith) (by linarith)
  have hs := hP.thirdSignedMoment_sq_le_sub_one_mul_add_five_thirds
  have ht := hP.thirdAbsoluteMoment_ge_one
  have hm : (thirdAbsoluteMoment P - 1) * (thirdAbsoluteMoment P + 5 / 3) ≤
      ((r : ℝ) - 1) * (r + 5 / 3) :=
    mul_le_mul (by linarith only [hr]) (by linarith only [hr]) (by linarith only [ht]) (by linarith only [h1r])
  have hsq : |thirdSignedMoment P| ≤ Real.sqrt (((r : ℝ) - 1) * (r + 5 / 3)) :=
    Real.le_sqrt_of_sq_le (by simpa using hs.trans hm)
  have hs' : |thirdSignedMoment P| ≤ (rootHi ((r - 1) * (r + 5 / 3)) : ℝ) :=
    hsq.trans (by simpa using (root_bounds hq).2.2)
  have hg : |thirdSignedMoment P| ≤ (radialSkew r : ℝ) := by
    simp only [radialSkew, Rat.cast_min, le_min_iff]
    exact ⟨(abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hr, hs'⟩
  have h6 : radialFourth r ≤ 6 := by
    unfold radialFourth
    apply (min_le_right _ _).trans
    norm_num [radius]
    linarith only [hr']
  exact ⟨by rw [radialFourth_cast]; exact hP.fourthMoment_le_compensatedRadialM4 hR hr, h6, hg,
    (min_le_left _ _).trans hr',
    by rw [radialFifth_cast]; exact hP.fifthAbsoluteMoment_le_compensatedRadialM5 hR hr⟩

/-- Universal radial Fourier remainder bound at `40 ≤ n` (`R = 96/25`). -/
theorem actual_radial40 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (radius : ℝ)) {r w A B : ℚ}
    (hr : thirdAbsoluteMoment P ≤ r) (hr' : r ≤ 37 / 20)
    (hw : 1 / 8 ≤ w) (hw' : w ≤ 1 / 4) (hp : radialPrices40 r w A B) :
    |fourierRemainderE P n H| ≤ (A : ℝ) + (B : ℝ) * |H| := by
  obtain ⟨hM, h6, hg, hgu, hFifth⟩ := radial_moments40 hP hR hr hr'
  have hF := actual_universal40 hP hn H hR hM h6 hg hgu hFifth hw hw'
  exact hF.trans (add_le_add ((Rat.cast_le (K := ℝ)).2 hp.1)
    (mul_le_mul_of_nonneg_right ((Rat.cast_le (K := ℝ)).2 hp.2) (abs_nonneg _)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem radial_price_check40_105 :
    radialPrices40 (21 / 20) (11 / 50) (88 / 100) (74 / 1000) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem radial_price_check40_110 :
    radialPrices40 (11 / 10) (11 / 50) (99 / 100) (79 / 1000) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem radial_price_check40_115 :
    radialPrices40 (23 / 20) (11 / 50) (11 / 10) (84 / 1000) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem radial_price_check40_120 :
    radialPrices40 (6 / 5) (11 / 50) (6 / 5) (89 / 1000) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem radial_price_check40_185 :
    radialPrices40 (37 / 20) (1 / 4) (2632 / 1000) (19 / 100) := by decide +kernel

/-- Price checks for nested low-moment slabs (`1.05, 1.10, 1.15, 1.20`) and the full initial box (`1.85`) at `N = 40`. -/
theorem radial_price_checks40 :
    radialPrices40 (21 / 20) (11 / 50) (88 / 100) (74 / 1000) ∧
    radialPrices40 (11 / 10) (11 / 50) (99 / 100) (79 / 1000) ∧
    radialPrices40 (23 / 20) (11 / 50) (11 / 10) (84 / 1000) ∧
    radialPrices40 (6 / 5) (11 / 50) (6 / 5) (89 / 1000) ∧
    radialPrices40 (37 / 20) (1 / 4) (2632 / 1000) (19 / 100) :=
  ⟨radial_price_check40_105, radial_price_check40_110, radial_price_check40_115,
    radial_price_check40_120, radial_price_check40_185⟩

theorem actual_small_rho105 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (radius : ℝ))
    (hr : thirdAbsoluteMoment P ≤ 21 / 20) :
    |fourierRemainderE P n H| ≤ 88 / 100 + 74 / 1000 * |H| := by
  simpa using actual_radial40 hP hn H hR (r := 21 / 20) (by simpa using hr)
    (by norm_num) (by norm_num) (by norm_num) radial_price_checks40.1

theorem actual_small_rho110 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (radius : ℝ))
    (hr : thirdAbsoluteMoment P ≤ 11 / 10) :
    |fourierRemainderE P n H| ≤ 99 / 100 + 79 / 1000 * |H| := by
  simpa using actual_radial40 hP hn H hR (r := 11 / 10) (by simpa using hr)
    (by norm_num) (by norm_num) (by norm_num) radial_price_checks40.2.1

theorem actual_small_rho115 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (radius : ℝ))
    (hr : thirdAbsoluteMoment P ≤ 23 / 20) :
    |fourierRemainderE P n H| ≤ 11 / 10 + 84 / 1000 * |H| := by
  simpa using actual_radial40 hP hn H hR (r := 23 / 20) (by simpa using hr)
    (by norm_num) (by norm_num) (by norm_num) radial_price_checks40.2.2.1

theorem actual_small_rho120 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (radius : ℝ))
    (hr : thirdAbsoluteMoment P ≤ 6 / 5) :
    |fourierRemainderE P n H| ≤ 6 / 5 + 89 / 1000 * |H| := by
  simpa using actual_radial40 hP hn H hR (r := 6 / 5) (by simpa using hr)
    (by norm_num) (by norm_num) (by norm_num) radial_price_checks40.2.2.2.1

theorem actual_small_rho185 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (radius : ℝ))
    (hr : thirdAbsoluteMoment P ≤ 37 / 20) :
    |fourierRemainderE P n H| ≤ 2632 / 1000 + 19 / 100 * |H| := by
  simpa using actual_radial40 hP hn H hR (r := 37 / 20) (by simpa using hr)
    le_rfl (by norm_num) le_rfl radial_price_checks40.2.2.2.2

/-- Restricting the pair integral of the squared distance to an event costs at most `2 / a`. -/
theorem condSq_le {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {E : Set (ℝ × ℝ)}
    {a : ℝ} (ha : 0 < a) (hmass : a ≤ (pairLaw P).real E) : pairCondSqDist P E ≤ 2 / a := by
  unfold pairCondSqDist pairCondExpect
  refine (div_le_div_of_nonneg_right ?_ (ha.le.trans hmass)).trans
    (div_le_div_of_nonneg_left (by norm_num) ha hmass)
  rw [← hP.integral_pair_sub_sq]
  exact integral_mono_measure Measure.restrict_le_self
    (Filter.Eventually.of_forall (fun p => sq_nonneg _)) hP.integrable_pair_sub_sq

/-- Width of the actual complementary central gap from the unrounded defect `D`. -/
theorem width_sq {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (s : BoundedSupportGap P) (hL : s.left < 0) (hR : 0 < s.right) :
    thirdAbsoluteMoment P - supportGapDefect P / (Real.sqrt 10 - 1) ≤
      halfAbsMean P * (-s.left + s.right) ^ 2 := by
  let A := -s.left
  let B := s.right
  have hA : 0 < A := neg_pos.mpr hL
  have hgap : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A ∨ B ≤ x :=
    measure_Ioo_eq_zero_iff_ae_le_or_ge.mp (by simpa [A, B] using s.measure_gap)
  let outer := supportGapJ P - halfAbsMean P * (A + B) ^ 2
  have houter := ((boundedSupportGaps P).central_remainder_bounds hP (fun i => i.left_lt_right)
    s hL hR).2
  change outer ≤ (centralTPos P B - 2 * B * centralRPos P B) +
    (centralTNeg P A - 2 * A * centralRNeg P A) at houter
  have h := (hP.central_gap_quadratic_barriers hA hR hgap houter).1
  have hid : (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P -
      3 * (halfAbsMean P * (A + B) ^ 2 + outer) = supportGapDefect P := by
    change _ = (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * supportGapJ P
    dsimp [outer]
    ring
  rw [hid, div_le_iff₀ hP.halfAbsMean_pos] at h
  simpa only [mul_comm] using h

/-- Opposite-sign gap Fourier price at `40 ≤ n` (`R = 96/25`). -/
theorem actual_gap_event40 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (radius : ℝ)) {M g eta a d w : ℚ}
    (hM : fourthMoment P ≤ M) (hg : |thirdSignedMoment P| ≤ g) (hgu : g ≤ 37 / 20)
    (heta : fifthAbsoluteMoment P ≤ eta) (h : guards40 M a d w)
    (hD : supportGapDefect P < (Real.sqrt 10 - 1) * thirdAbsoluteMoment P)
    (ha : (a : ℝ) ≤ 2 * (halfAbsMean P) ^ 2)
    (hd : halfAbsMean P * (d : ℝ) ^ 2 ≤
      thirdAbsoluteMoment P - supportGapDefect P / (Real.sqrt 10 - 1)) :
    |fourierRemainderE P n H| ≤ (intercept40 M g eta (highPrice40 M a d w (2 / a)) : ℝ) +
      (slope40 M g : ℝ) * |H| := by
  obtain ⟨s, ⟨hL, hU⟩, _⟩ := hP.existsUnique_central_gap_of_small_supportGapDefect hD
  let E := {p : ℝ × ℝ | p.1 * p.2 < 0}
  have h0 := hP.measure_zero_atom_of_small_supportGapDefect hD
  obtain ⟨hmass, _, _⟩ := hP.pairCondSqDist_strict_oppSign_of_no_zero_atom h0
  have hmq := hP.halfAbsMean_sq_le_pos_mul_one_sub
  have hmass' : (a : ℝ) ≤ (pairLaw P).real E := by
    nlinarith only [ha, hmq.2.2.2.2.1, hmass]
  have hgap : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -(-s.left) ∨ s.right ≤ x :=
    measure_Ioo_eq_zero_iff_ae_le_or_ge.mp (by simpa using s.measure_gap)
  have hwidth := le_of_mul_le_mul_left (hd.trans (width_sq hP s hL hU)) hP.halfAbsMean_pos
  have hd' : (d : ℝ) ≤ -s.left + s.right := by nlinarith only [hwidth, hL, hU]
  exact actual_event40 hP hn H hR hM hg hgu heta h measurableSet_strict_oppSign hmass'
    ((ae_dist_ge_of_central_gap_strict_oppSign (neg_nonneg.mpr hL.le) hU.le hgap).mono
      fun _ hx => hd'.trans hx)
    (by simpa using condSq_le hP (by exact_mod_cast h.2.2.2.1) hmass')

/-- Opposite-sign event mass lower bound `1 / (2 r^2)` from `thirdAbsoluteMoment P ≤ r`. -/
def oppositeMass (r : ℚ) : ℚ := 1 / (2 * r ^ 2)

/-- Lower bound `d` on the central gap width `-g.left + g.right` from `supportGapDefect P ≤ D`. -/
def gapWidth (D : ℚ) : ℚ := rootLo (2 * (1 - D / (2162 / 1000)))

/-- Decidable predicate certifying opposite-sign gap Fourier prices at `N = 40`. -/
def gapPrices40 (r D w A B : ℚ) : Prop :=
  let a := oppositeMass r
  let d := gapWidth D
  guards40 (radialFourth r) a d w ∧
    intercept40 (radialFourth r) (radialSkew r) (radialFifth r)
      (highPrice40 (radialFourth r) a d w (2 / a)) ≤ A ∧ slope40 (radialFourth r) (radialSkew r) ≤ B

instance (r D w A B : ℚ) : Decidable (gapPrices40 r D w A B) := by
  unfold gapPrices40
  infer_instance

/-- Opposite-sign gap radial Fourier bound at `40 ≤ n` (`R = 96/25`). -/
theorem actual_gap_radial40 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ) (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (radius : ℝ))
    {r D w A B : ℚ} (hr : thirdAbsoluteMoment P ≤ r) (hr' : r ≤ 37 / 20)
    (hD : supportGapDefect P ≤ D) (hD' : D < 2162 / 1000) (hp : gapPrices40 r D w A B) :
    |fourierRemainderE P n H| ≤ (A : ℝ) + (B : ℝ) * |H| := by
  obtain ⟨hM, _, hg, hgu, hFifth⟩ := radial_moments40 hP hR hr hr'
  have hρ := hP.thirdAbsoluteMoment_ge_one
  have hσ : (3162 / 1000 : ℝ) ≤ Real.sqrt 10 := Real.le_sqrt_of_sq_le (by norm_num)
  have hDq : (D : ℝ) < 2162 / 1000 := by simpa using (Rat.cast_lt (K := ℝ)).2 hD'
  have hDpos := hP.supportGapDefect_nonneg.trans hD
  have hσp : 2162 / 1000 ≤ (Real.sqrt 10 - 1) * thirdAbsoluteMoment P := by
    have hmul := mul_le_mul_of_nonneg_left hρ (show 0 ≤ Real.sqrt 10 - 1 by linarith)
    linarith only [hmul, hσ]
  have hcost : supportGapDefect P / (Real.sqrt 10 - 1) ≤ (D : ℝ) / (2162 / 1000) :=
    div_le_div₀ hDpos hD (by norm_num) (by linarith only [hσ])
  have hroot : 0 ≤ (2 * (1 - D / (2162 / 1000))) := by linarith only [hD']
  obtain ⟨h0, hl, _⟩ := root_bounds hroot
  have hsq := pow_le_pow_left₀ h0 hl 2
  rw [Real.sq_sqrt (by exact_mod_cast hroot)] at hsq
  have hd : (gapWidth D : ℝ) ^ 2 ≤ 2 * (1 - (D : ℝ) / (2162 / 1000)) := by simpa [gapWidth] using hsq
  have _hm := hP.halfAbsMean_pos
  have hd' : halfAbsMean P * (gapWidth D : ℝ) ^ 2 ≤
      thirdAbsoluteMoment P - supportGapDefect P / (Real.sqrt 10 - 1) := by
    have hm' : halfAbsMean P ≤ 1 / 2 := by linarith only [hP.two_mul_halfAbsMean_le_one]
    have hu := mul_le_mul_of_nonneg_right hm' (sq_nonneg (gapWidth D : ℝ))
    linarith only [hd, hu, hρ, hcost]
  have hκ := (div_le_iff₀ (show 0 < 2 * thirdAbsoluteMoment P by positivity [hP.thirdAbsoluteMoment_pos])).1
    ((le_max_left _ _).trans hP.halfAbsMean_ge_max)
  have hm' := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * halfAbsMean P by positivity [hP.halfAbsMean_pos])
  have hb : 1 ≤ 2 * halfAbsMean P * (r : ℝ) := by
    nlinarith only [hκ, hm', sq_nonneg (signedSecondMoment P)]
  have hmass : (oppositeMass r : ℝ) ≤ 2 * halfAbsMean P ^ 2 := by
    have _hr0 : 0 < (r : ℝ) := lt_of_lt_of_le hP.thirdAbsoluteMoment_pos hr
    unfold oppositeMass
    push_cast
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [pow_le_pow_left₀ zero_le_one hb 2]
  have hF := actual_gap_event40 hP hn H hR hM hg hgu hFifth hp.1
    ((hD.trans_lt hDq).trans_le hσp) hmass hd'
  exact hF.trans (add_le_add ((Rat.cast_le (K := ℝ)).2 hp.2.1)
    (mul_le_mul_of_nonneg_right ((Rat.cast_le (K := ℝ)).2 hp.2.2) (abs_nonneg _)))

/-- Four moment caps (`21/20, 11/10, 23/20, 6/5`) and four defect caps (`3/2, 1, 3/4, 1/2`) at `N = 40`. -/
def gapRho40 (i : Fin 4) : ℚ := ![21 / 20, 11 / 10, 23 / 20, 6 / 5] i
def gapDefect40 (j : Fin 4) : ℚ := ![3 / 2, 1, 3 / 4, 1 / 2] j
def gapWindow40 (i : Fin 4) : ℚ := ![1 / 5, 21 / 100, 11 / 50, 11 / 50] i
def gapIntercept40 (i : Fin 4) (j : Fin 4) : ℚ :=
  ![![293 / 1000, 217 / 1000, 209 / 1000, 206 / 1000],
    ![371 / 1000, 277 / 1000, 266 / 1000, 262 / 1000],
    ![454 / 1000, 341 / 1000, 326 / 1000, 320 / 1000],
    ![544 / 1000, 410 / 1000, 391 / 1000, 382 / 1000]] i j
def gapSlope40 (i : Fin 4) : ℚ := ![74 / 1000, 79 / 1000, 84 / 1000, 89 / 1000] i

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem gap_price_checks40_row0 : ∀ (j : Fin 4),
    gapPrices40 (gapRho40 0) (gapDefect40 j) (gapWindow40 0) (gapIntercept40 0 j) (gapSlope40 0) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem gap_price_checks40_row1 : ∀ (j : Fin 4),
    gapPrices40 (gapRho40 1) (gapDefect40 j) (gapWindow40 1) (gapIntercept40 1 j) (gapSlope40 1) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem gap_price_checks40_row2 : ∀ (j : Fin 4),
    gapPrices40 (gapRho40 2) (gapDefect40 j) (gapWindow40 2) (gapIntercept40 2 j) (gapSlope40 2) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem gap_price_checks40_row3 : ∀ (j : Fin 4),
    gapPrices40 (gapRho40 3) (gapDefect40 j) (gapWindow40 3) (gapIntercept40 3 j) (gapSlope40 3) := by
  decide +kernel

theorem gap_price_checks40 : ∀ (i : Fin 4) (j : Fin 4),
    gapPrices40 (gapRho40 i) (gapDefect40 j) (gapWindow40 i) (gapIntercept40 i j) (gapSlope40 i) := by
  intro i j
  fin_cases i
  · exact gap_price_checks40_row0 j
  · exact gap_price_checks40_row1 j
  · exact gap_price_checks40_row2 j
  · exact gap_price_checks40_row3 j

theorem actual_gap_table40 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ) (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (radius : ℝ))
    (i : Fin 4) (j : Fin 4) (hr : thirdAbsoluteMoment P ≤ gapRho40 i)
    (hD : supportGapDefect P ≤ gapDefect40 j) :
    |fourierRemainderE P n H| ≤ (gapIntercept40 i j : ℝ) + (gapSlope40 i : ℝ) * |H| :=
  actual_gap_radial40 hP hn H hR hr ((by decide +kernel : ∀ t, gapRho40 t ≤ 37 / 20) i) hD
    ((by decide +kernel : ∀ t, gapDefect40 t < 2162 / 1000) j)
    (gap_price_checks40 i j)

/-- Sharp opposite-sign Fourier bound at `ρ ≤ 6/5` and `D ≤ 1` (`40 ≤ n`, `R = 96/25`). -/
theorem actual_gap_rho120_D1 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ) (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (radius : ℝ))
    (hr : thirdAbsoluteMoment P ≤ 6 / 5) (hD : supportGapDefect P ≤ 1) :
    |fourierRemainderE P n H| ≤ 410 / 1000 + (89 / 1000) * |H| := by
  simpa [gapIntercept40, gapSlope40] using actual_gap_table40 hP hn H hR 3 1
    (by simpa [gapRho40] using hr) (by simpa [gapDefect40] using hD)

end Floor40Fourier

/-! ## 4. `pearsonZr`, `d` (`oppositeMass`, `gapWidth`), `AcquisitionGapClearance`, and smoothing bounds (`40 ≤ n`) -/

private theorem cast_pearsonRadius (M g : ℚ) :
    (Floor42Fourier.pearsonRadius M g : ℝ) = pearsonZr Floor42Fourier.radius M g := by
  unfold Floor42Fourier.pearsonRadius pearsonZr
  by_cases hM : M ≤ 5
  · have hMr : (M : ℝ) ≤ 5 := by exact_mod_cast hM
    simp [hM, hMr]
  · have hMr : ¬ (M : ℝ) ≤ 5 := by exact_mod_cast hM
    simp [hM, hMr]

private theorem floor40_pearson_checks :
    Floor42Fourier.pearsonRadius (56407 / 27125) (6 / 5) ≤ 738 / 100 ∧
    Floor42Fourier.pearsonRadius (56407 / 27125) (Floor40Fourier.radialSkew (6 / 5)) ≤ 681 / 100 ∧
    Floor40Fourier.radialSkew (6 / 5) ≤ 19 / 25 ∧
    Floor40Fourier.radialFifth (6 / 5) ≤ 557 / 100 ∧
    Floor40Fourier.gapWidth (3 / 2) ≥ 39 / 50 ∧
    Floor40Fourier.gapWidth 1 ≥ 259 / 250 ∧
    Floor40Fourier.gapWidth (3 / 4) ≥ 57 / 50 ∧
    Floor40Fourier.gapWidth (1 / 2) ≥ 123 / 100 := by
  decide +kernel

/-- Exact `pearsonZr` upper bounds for the `Floor40Entry` box `(R = 96/25, M = 56407/27125)`. -/
theorem floor40_entry_pearsonZr_bounds :
    pearsonZr (96 / 25 : ℝ) (56407 / 27125) (6 / 5) ≤ 738 / 100 ∧
    pearsonZr (96 / 25 : ℝ) (56407 / 27125) (Floor40Fourier.radialSkew (6 / 5) : ℝ) ≤ 681 / 100 := by
  have h1 := (Rat.cast_le (K := ℝ)).2 floor40_pearson_checks.1
  have h2 := (Rat.cast_le (K := ℝ)).2 floor40_pearson_checks.2.1
  rw [cast_pearsonRadius] at h1 h2
  have hrad : (Floor42Fourier.radius : ℝ) = 96 / 25 := by norm_num [Floor42Fourier.radius]
  rw [hrad] at h1 h2
  push_cast at h1 h2
  exact ⟨h1, h2⟩

/-- Certified `Floor40Entry` moment, skewness, Pearson-Z, and Fourier-coefficient bounds
under `|X| ≤ 96/25` a.e. and `thirdAbsoluteMoment P ≤ 6/5`. -/
theorem floor40_entry_moment_bounds {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (96 / 25 : ℝ))
    (hr : thirdAbsoluteMoment P ≤ 6 / 5) :
    fourthMoment P ≤ 56407 / 27125 ∧
      |signedSecondMoment P| < 177 / 500 ∧
      |thirdSignedMoment P| ≤ 19 / 25 ∧
      fifthAbsoluteMoment P ≤ 557 / 100 ∧
      sixthMoment P ≤ (96 / 25) * fifthAbsoluteMoment P ∧
      |fourierCoeffA P| ≤ 1 / 12 ∧
      120 * |fourierCoeffZ P| ≤ 681 / 100 ∧
      |fourierCoeffZ P| ≤ 227 / 4000 := by
  have hR' : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (Floor42Fourier.radius : ℝ) := by
    simpa [Floor42Fourier.radius] using hR
  obtain ⟨hM, _, hg, _, hFifth⟩ := Floor40Fourier.radial_moments40 hP hR' (r := 6 / 5)
    (by simpa using hr) (by norm_num)
  have hM_num : fourthMoment P ≤ 56407 / 27125 := by
    have heq : (Floor40Fourier.radialFourth (6 / 5) : ℝ) = 56407 / 27125 := by
      norm_num [Floor40Fourier.radialFourth, Floor42Fourier.radius]
    linarith only [hM, heq]
  have hbeta : |signedSecondMoment P| < 177 / 500 :=
    hP.abs_signedSecondMoment_lt_of_rho_le hr (by norm_num) (by norm_num)
  have hg_num : |thirdSignedMoment P| ≤ 19 / 25 :=
    hg.trans (by simpa using (Rat.cast_le (K := ℝ)).2 floor40_pearson_checks.2.2.1)
  have h5_num : fifthAbsoluteMoment P ≤ 557 / 100 :=
    hFifth.trans (by simpa using (Rat.cast_le (K := ℝ)).2 floor40_pearson_checks.2.2.2.1)
  have h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ) := integrable_sixth_of_ae_abs_le hR
  have h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ) := integrable_abs_pow_of_ae_abs_le hR 5
  have hm6 : sixthMoment P ≤ (96 / 25) * fifthAbsoluteMoment P := by
    have hae : ∀ᵐ x ∂(P : Measure ℝ), x ^ 6 ≤ (96 / 25 : ℝ) * |x| ^ 5 := by
      filter_upwards [hR] with x hx
      have hx6 : x ^ 6 = |x| * |x| ^ 5 := by
        have hid : |x| * |x| ^ 5 = (|x| ^ 2) ^ 3 := by ring
        rw [hid, sq_abs]
        ring
      rw [hx6]
      exact mul_le_mul_of_nonneg_right hx (by positivity)
    calc
      sixthMoment P ≤ ∫ x : ℝ, (96 / 25 : ℝ) * |x| ^ 5 ∂(P : Measure ℝ) :=
        integral_mono_ae h6 (h5.const_mul (96 / 25 : ℝ)) hae
      _ = (96 / 25 : ℝ) * fifthAbsoluteMoment P := by rw [integral_const_mul]; rfl
  have htri := hP.one_hundred_twenty_abs_fourierCoeffZ_le_triangle hR (by norm_num) hM_num
    (le_refl (fifthAbsoluteMoment P)) hg (by
      have := (Rat.cast_le (K := ℝ)).2 floor40_pearson_checks.2.2.1
      push_cast at this
      linarith)
  have hA : |fourierCoeffA P| ≤ 1 / 12 := by
    have hmax : max (2 : ℝ) (56407 / 27125 - 3) / 24 = 1 / 12 := by norm_num
    linarith only [htri.2.1, hmax]
  have hz120 : 120 * |fourierCoeffZ P| ≤ 681 / 100 := by
    have hzr := (htri.1.trans (min_le_right _ _)).trans (min_le_right _ _)
    exact hzr.trans floor40_entry_pearsonZr_bounds.2
  have hz : |fourierCoeffZ P| ≤ 227 / 4000 := by linarith only [hz120]
  exact ⟨hM_num, hbeta, hg_num, h5_num, hm6, hA, hz120, hz⟩

/-- Certified opposite-sign event mass and gap-width `d` bounds under `thirdAbsoluteMoment P ≤ 6/5`
and `supportGapDefect P ≤ 1` (covering `finalStep.defect = 9361/10000`). -/
theorem floor40_opposite_mass_and_gapWidth {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hr : thirdAbsoluteMoment P ≤ 6 / 5) (hD : supportGapDefect P ≤ 1) :
    (25 / 72 : ℝ) ≤ (pairLaw P).real {q : ℝ × ℝ | q.1 * q.2 < 0} ∧
      ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
        (259 / 250 : ℝ) ≤ -g.left + g.right := by
  have hσ : (3162 / 1000 : ℝ) ≤ Real.sqrt 10 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsmall : supportGapDefect P < (Real.sqrt 10 - 1) * thirdAbsoluteMoment P := by
    have hmul := mul_le_mul_of_nonneg_left hP.thirdAbsoluteMoment_ge_one
      (show 0 ≤ Real.sqrt 10 - 1 by linarith)
    linarith only [hD, hσ, hmul]
  have h0 := hP.measure_zero_atom_of_small_supportGapDefect hsmall
  obtain ⟨hmass, _, _⟩ := hP.pairCondSqDist_strict_oppSign_of_no_zero_atom h0
  have hmq := hP.halfAbsMean_sq_le_pos_mul_one_sub
  have hκ := (div_le_iff₀ (show 0 < 2 * thirdAbsoluteMoment P by positivity [hP.thirdAbsoluteMoment_pos])).1
    ((le_max_left _ _).trans hP.halfAbsMean_ge_max)
  have hm' := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * halfAbsMean P by positivity [hP.halfAbsMean_pos])
  have hb : 1 ≤ 2 * halfAbsMean P * (6 / 5 : ℝ) := by
    nlinarith only [hκ, hm', sq_nonneg (signedSecondMoment P)]
  have hmass_lb : (25 / 72 : ℝ) ≤ (pairLaw P).real {q : ℝ × ℝ | q.1 * q.2 < 0} := by
    have ha : (25 / 72 : ℝ) ≤ 2 * halfAbsMean P ^ 2 := by
      nlinarith only [pow_le_pow_left₀ zero_le_one hb 2]
    nlinarith only [ha, hmq.2.2.2.2.1, hmass]
  obtain ⟨g, ⟨hL, hR⟩, _⟩ := hP.existsUnique_central_gap_of_small_supportGapDefect hsmall
  have hwidth := Floor40Fourier.width_sq hP g hL hR
  have hm_pos := hP.halfAbsMean_pos
  have hm_ub : halfAbsMean P ≤ 1 / 2 := by linarith only [hP.two_mul_halfAbsMean_le_one]
  have hcost : supportGapDefect P / (Real.sqrt 10 - 1) ≤ (1 : ℝ) / (2162 / 1000) :=
    div_le_div₀ (by norm_num : (0 : ℝ) ≤ 1) hD (by norm_num) (by linarith only [hσ])
  obtain ⟨h0g, hlg, _⟩ := Floor42Fourier.root_bounds (x := 2 * (1 - (1 : ℚ) / (2162 / 1000))) (by norm_num)
  have hsq := pow_le_pow_left₀ h0g hlg 2
  rw [Real.sq_sqrt (by norm_num)] at hsq
  have hgw : (259 / 250 : ℝ) ≤ (Floor40Fourier.gapWidth 1 : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).2 floor40_pearson_checks.2.2.2.2.2.1
  have hgw_sq : (259 / 250 : ℝ) ^ 2 ≤ 2 * (1 - (1 : ℝ) / (2162 / 1000)) := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 259 / 250) hgw 2
    have heq : (Floor40Fourier.gapWidth 1 : ℝ) = (Floor42Fourier.rootLo (2 * (1 - 1 / (2162 / 1000))) : ℝ) := rfl
    rw [heq] at hpow
    exact hpow.trans (by simpa using hsq)
  have hprod : halfAbsMean P * (259 / 250 : ℝ) ^ 2 ≤ halfAbsMean P * (-g.left + g.right) ^ 2 := by
    have h1 : halfAbsMean P * (259 / 250 : ℝ) ^ 2 ≤ (1 / 2) * (259 / 250 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hm_ub (by norm_num)
    have h2 : (1 / 2 : ℝ) * (259 / 250 : ℝ) ^ 2 ≤ 1 - (1 : ℝ) / (2162 / 1000) := by linarith only [hgw_sq]
    linarith only [h1, h2, hP.thirdAbsoluteMoment_ge_one, hcost, hwidth]
  have hgap_sq := le_of_mul_le_mul_left hprod hm_pos
  refine ⟨hmass_lb, g, hL, hR, ?_⟩
  nlinarith only [hgap_sq, hL, hR]

/-! ### `N = 40` signed-grid relative remainder, defect price, central-gap clearance, and smoothing -/

namespace Floor40Grid

open AcquisitionSignedGrid

private def validAll40 (i : Fin 17) (j k : Fin 4) : Prop :=
  let l := lo i
  let u := hi i
  let d := betaCap u
  let b := left d j
  let B := right d j
  let g := left u k
  let G := right u k
  let U := qCap l u b B g G
  let scale := (40 : ℚ) * (997 / 2500) / 6
  U + 31 / 10 < (47 / 5) * l ∧
  U + 31 / 10 < (40 * (4097 / 10000)) * l ∧
  U + 31 / 10 < scale * ((3162 / 1000) * l - G)

private def validEntry40 (i : Fin 17) (j k : Fin 4) : Prop :=
  i.val < 4 →
    let l := lo i
    let u := hi i
    let d := betaCap u
    let b := left d j
    let B := right d j
    let g := left u k
    let G := right u k
    let U := qCap l u b B g G
    let scale := (40 : ℚ) * (997 / 2500) / 6
    let base := (3162 / 1000) * l - G
    U + 31 / 10 < scale * (base - 3 * (7 / 100) * (1 + B)) ∧
    U + 31 / 10 < scale * (base - 3 * (7 / 100) * (1 - b)) ∧
    U + 3 / 2 < (24 / 5) * l ∧
    U + 3 / 2 < scale * (base - 3 * (1 / 5) * (1 + B)) ∧
    U + 3 / 2 < scale * (base - 3 * (1 / 5) * (1 - b)) ∧
    U + 6 / 5 < (23 / 5) * l ∧
    U + 6 / 5 < scale * (base - 3 * (1 / 4) * (1 + B)) ∧
    U + 6 / 5 < scale * (base - 3 * (1 / 4) * (1 - b))

private instance (i : Fin 17) (j k : Fin 4) : Decidable (validAll40 i j k) := by
  unfold validAll40
  infer_instance

private instance (i : Fin 17) (j k : Fin 4) : Decidable (validEntry40 i j k) := by
  unfold validEntry40
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem checkedAll40 : ∀ (i : Fin 17) (j k : Fin 4), validAll40 i j k := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem checkedEntry40 : ∀ (i : Fin 17) (j k : Fin 4), validEntry40 i j k := by
  decide +kernel

private theorem lower_of_cell40 {D ρ γ J l G β B δ A T : ℝ}
    (h : T * D < T * ((3162 / 1000) * l - G - 3 * δ * (1 + B))) (hT : 0 ≤ T)
    (hid : D = (3 + Real.sqrt 10) * ρ - γ - 3 * J) (hσ : (3162 / 1000) * ρ ≤ Real.sqrt 10 * ρ)
    (hl : l ≤ ρ) (hg : γ ≤ G) (hβ : β ≤ B) (hδ : 0 ≤ δ) (hpos : 0 ≤ 1 + β)
    (he : J - ρ ≤ A * (1 + β)) : δ < A := by
  have hraw := lt_of_mul_lt_mul_left h hT
  have hdel := mul_le_mul_of_nonneg_left hβ hδ
  have hprice : δ * (1 + β) < A * (1 + β) := by
    linarith only [hraw, hid, hσ, hl, hg, hdel, he]
  exact lt_of_mul_lt_mul_right hprice hpos

end Floor40Grid

open AcquisitionSignedGrid Floor40Grid

/-- Uniform relative remainder bound on `ρ < 37/20` at `40 ≤ n` under `|E_n| ≤ 31/10 + |H|/4`. -/
theorem floor40_relative_remainder_lt {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (H c : ℝ)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 96 / 25)
    (hu : thirdAbsoluteMoment P < 37 / 20)
    (hc : c ∈ Icc (4097 / 10000) (167 / 400))
    (hE : |fourierRemainderE P n H| ≤ 31 / 10 + (1 / 4) * |H|) :
    conservationRemainder P n H c < (47 / 5) * thirdAbsoluteMoment P ∧
      conservationRemainder P n H c < (40 * (4097 / 10000)) * thirdAbsoluteMoment P := by
  obtain ⟨i, j, k, hrho, _, _, hbudget⟩ := hP.acquisition_grid_cell n H c hS hu hc hE
  obtain ⟨h47, hce, _⟩ := checkedAll40 i j k
  have h47r := (Rat.cast_lt (K := ℝ)).2 h47
  have hcer := (Rat.cast_lt (K := ℝ)).2 hce
  push_cast at h47r hcer
  exact ⟨by linarith only [hbudget, h47r, hrho.1], by linarith only [hbudget, hcer, hrho.1]⟩

/-- Sharper relative remainder bounds on `ρ < 6/5` (`Floor40Entry`) under `K = 3/2` or `K = 6/5`. -/
theorem floor40_entry_relative_remainder_lt {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (H c : ℝ) {K : ℝ}
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 96 / 25)
    (hr65 : thirdAbsoluteMoment P < 6 / 5)
    (hc : c ∈ Icc (4097 / 10000) (167 / 400))
    (hE : |fourierRemainderE P n H| ≤ K + (1 / 4) * |H|) :
    (K ≤ 3 / 2 → conservationRemainder P n H c < (24 / 5) * thirdAbsoluteMoment P) ∧
    (K ≤ 6 / 5 → conservationRemainder P n H c < (23 / 5) * thirdAbsoluteMoment P) := by
  have hu : thirdAbsoluteMoment P < 37 / 20 := by linarith
  obtain ⟨i, j, k, hrho, _, _, hbudget⟩ := hP.acquisition_grid_cell n H c hS hu hc hE
  have hi4 : i.val < 4 := by
    by_contra! hge
    have h4 : (4 : ℝ) ≤ i.val := by exact_mod_cast hge
    have hlo : (6 / 5 : ℝ) ≤ (lo i : ℝ) := by
      unfold lo
      push_cast
      linarith
    linarith [hrho.1, hlo, hr65]
  obtain ⟨_, _, h24, _, _, h23, _, _⟩ := checkedEntry40 i j k hi4
  have h24r := (Rat.cast_lt (K := ℝ)).2 h24
  have h23r := (Rat.cast_lt (K := ℝ)).2 h23
  push_cast at h24r h23r
  exact ⟨fun hK => by linarith only [hbudget, h24r, hrho.1, hK],
    fun hK => by linarith only [hbudget, h23r, hrho.1, hK]⟩

/-- Defect price `n * (997/2500) * D / 6 ≤ conservationRemainder` for all `40 ≤ n` (`ρ < 37/20`). -/
theorem floor40_defect_price_le_remainder {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n) (hC' : optimalConstant n ≤ 167 / 400)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 96 / 25)
    (hu : thirdAbsoluteMoment P < 37 / 20)
    (hE : |fourierRemainderE P n H| ≤ 31 / 10 + (1 / 4) * |H|) :
    (n : ℝ) * (997 / 2500) * supportGapDefect P / 6 ≤
      conservationRemainder P n H (optimalConstant n) := by
  have hn' : 0 ≤ (n : ℝ) := by positivity
  have h40 : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := certConstCE_lower.le.trans hC
  have hbase : (40 * (4097 / 10000) : ℝ) ≤ (n : ℝ) * optimalConstant n :=
    (mul_le_mul_of_nonneg_right h40 (by norm_num)).trans (mul_le_mul_of_nonneg_left hc hn')
  have hrel := (floor40_relative_remainder_lt hP n H (optimalConstant n) hS hu ⟨hc, hC'⟩ hE).2
  have hprice := conservation_phase_price_of_attains hP n (by omega) H hmax
    (hrel.trans_le (mul_le_mul_of_nonneg_right hbase hP.thirdAbsoluteMoment_pos.le))
  have hphi : (997 / 2500 : ℝ) ≤ gaussianPDFReal 0 1 0 := by linarith only [certConstPhi0_lower]
  have hD := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphi hn') hP.supportGapDefect_nonneg
  have hx : 0 ≤ (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P := by
    positivity [sub_nonneg.mpr hC, hP.thirdAbsoluteMoment_pos]
  have hL : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by
    positivity [hP.contactGapL_nonneg n H]
  linarith only [hprice, hD, hx, hL]

/-- Central-gap existence at `40 ≤ n` on `ρ < 37/20` under `|E_n| ≤ 31/10 + |H|/4`. -/
theorem floor40_central_gap_of_fourier {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n) (hC' : optimalConstant n ≤ 167 / 400)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 96 / 25)
    (hu : thirdAbsoluteMoment P < 37 / 20)
    (hE : |fourierRemainderE P n H| ≤ 31 / 10 + (1 / 4) * |H|) :
    supportGapDefect P < (3162 / 1000) * thirdAbsoluteMoment P - thirdSignedMoment P ∧
      0 < supportGapJ P - thirdAbsoluteMoment P ∧
      ∃! s : BoundedSupportGap P, s.left < 0 ∧ 0 < s.right := by
  have hc := certConstCE_lower.le.trans hC
  obtain ⟨i, j, k, hrho, _, hgamma, hbudget⟩ := hP.acquisition_grid_cell n H _ hS hu ⟨hc, hC'⟩ hE
  obtain ⟨_, _, hgap⟩ := checkedAll40 i j k
  have hgapr := (Rat.cast_lt (K := ℝ)).2 hgap
  push_cast at hgapr
  have hp := floor40_defect_price_le_remainder hP hn H hmax hC hC' hS hu hE
  have h40 : (40 : ℝ) * supportGapDefect P ≤ (n : ℝ) * supportGapDefect P :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hP.supportGapDefect_nonneg
  have hlow : (40 : ℝ) * (997 / 2500) / 6 * supportGapDefect P <
      (40 : ℝ) * (997 / 2500) / 6 * ((3162 / 1000) * (lo i : ℝ) - (right (hi i) k : ℝ)) := by
    linarith only [hbudget, hgapr, hp, h40]
  have hdef : supportGapDefect P < (3162 / 1000) * thirdAbsoluteMoment P - thirdSignedMoment P := by
    have hraw := lt_of_mul_lt_mul_left hlow (by norm_num)
    linarith only [hraw, hrho.1, hgamma.2]
  have hσ : (3162 / 1000 : ℝ) ≤ Real.sqrt 10 := Real.le_sqrt_of_sq_le (by norm_num)
  have hσρ := mul_le_mul_of_nonneg_right hσ hP.thirdAbsoluteMoment_pos.le
  have hid : supportGapDefect P =
      (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * supportGapJ P := rfl
  have hJ : 0 < supportGapJ P - thirdAbsoluteMoment P := by linarith only [hdef, hσρ, hid]
  refine ⟨hdef, hJ, hP.existsUnique_boundedSupportGap_at_zero fun hzero => ?_⟩
  linarith only [hJ, (hP.supportGapDefect_ge_of_zero_mem_support hzero).1]

private theorem floor40_entry_clearance_aux {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n) (hC' : optimalConstant n ≤ 167 / 400)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 96 / 25)
    (hr65 : thirdAbsoluteMoment P < 6 / 5)
    {K δ : ℚ} (hδ0 : 0 ≤ (δ : ℝ))
    (hE : |fourierRemainderE P n H| ≤ (K : ℝ) + (1 / 4) * |H|)
    (hK31 : (K : ℝ) ≤ 31 / 10)
    (hcell : ∀ (i : Fin 17) (j k : Fin 4), i.val < 4 →
      let l := lo i
      let u := hi i
      let d := betaCap u
      let b := left d j
      let B := right d j
      let G := right u k
      let U := qCap l u b B (left u k) G
      let T : ℚ := 40 * (997 / 2500) / 6
      U + K < T * ((3162 / 1000) * l - G - 3 * δ * (1 + B)) ∧
      U + K < T * ((3162 / 1000) * l - G - 3 * δ * (1 - b))) :
    ∃! s : BoundedSupportGap P, s.left < -(δ : ℝ) ∧ (δ : ℝ) < s.right := by
  have hu : thirdAbsoluteMoment P < 37 / 20 := by linarith
  have hE31 : |fourierRemainderE P n H| ≤ 31 / 10 + (1 / 4) * |H| :=
    hE.trans (add_le_add hK31 le_rfl)
  obtain ⟨_, _, s, hs, hunique⟩ := floor40_central_gap_of_fourier hP hn H hmax hC hC' hS hu hE31
  obtain ⟨_, heL, heR⟩ := hP.central_gap_excess_le_endpoints s hs.1 hs.2
  have hc := certConstCE_lower.le.trans hC
  obtain ⟨i, j, k, hrho, hbeta, hgamma, hbudget⟩ := hP.acquisition_grid_cell n H _ hS hu ⟨hc, hC'⟩ hE
  have hi4 : i.val < 4 := by
    by_contra! hge
    have h4 : (4 : ℝ) ≤ i.val := by exact_mod_cast hge
    have hlo : (6 / 5 : ℝ) ≤ (lo i : ℝ) := by
      unfold lo
      push_cast
      linarith
    linarith [hrho.1, hlo, hr65]
  obtain ⟨qL, qR⟩ := hcell i j k hi4
  let l := lo i
  let u := hi i
  let d := betaCap u
  let b := left d j
  let B := right d j
  let G := right u k
  let U := qCap l u b B (left u k) G
  let T : ℝ := (40 : ℝ) * (997 / 2500) / 6
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hp := floor40_defect_price_le_remainder hP hn H hmax hC hC' hS hu hE31
  have h40 : (40 : ℝ) * supportGapDefect P ≤ (n : ℝ) * supportGapDefect P :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hP.supportGapDefect_nonneg
  have hlow : T * supportGapDefect P ≤ (K : ℝ) + (U : ℝ) := by
    change _ ≤ (K : ℝ) + (U : ℝ) at hbudget
    dsimp only [T]
    linarith only [hbudget, hp, h40]
  have hσ := mul_le_mul_of_nonneg_right
    (Real.le_sqrt_of_sq_le (by norm_num) : (3162 / 1000 : ℝ) ≤ Real.sqrt 10)
    hP.thirdAbsoluteMoment_pos.le
  have hid : supportGapDefect P =
      (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * supportGapJ P := rfl
  have hL : (K : ℝ) + (U : ℝ) < T * ((3162 / 1000) * (l : ℝ) - (G : ℝ) - 3 * (δ : ℝ) * (1 + (B : ℝ))) := by
    simpa [U, T, l, u, d, b, B, G, add_comm] using (Rat.cast_lt (K := ℝ)).mpr qL
  have hR : (K : ℝ) + (U : ℝ) < T * ((3162 / 1000) * (l : ℝ) - (G : ℝ) - 3 * (δ : ℝ) * (1 + (-(b : ℝ)))) := by
    simpa [U, T, l, u, d, b, B, G, sub_eq_add_neg, add_comm] using (Rat.cast_lt (K := ℝ)).mpr qR
  obtain ⟨hβl, hβu⟩ := abs_lt.mp hP.abs_signedSecondMoment_lt_one
  have hSL := lower_of_cell40 (hlow.trans_lt hL) hT hid hσ hrho.1 hgamma.2 hbeta.2 hδ0
    (by linarith only [hβl]) heL
  have hSR := lower_of_cell40 (hlow.trans_lt hR) hT hid hσ hrho.1 hgamma.2 (neg_le_neg hbeta.1) hδ0
    (by linarith only [hβu]) (by simpa only [sub_eq_add_neg] using heR)
  exact ⟨s, ⟨by linarith only [hSL], hSR⟩,
    fun s' h => hunique s' ⟨by linarith only [h.1, hδ0], hδ0.trans_lt h.2⟩⟩

/-- Symmetric central-gap clearance `(-7/100, 7/100)` at `40 ≤ n` (`ρ < 6/5`, `K = 31/10`). -/
theorem floor40_central_gap_clearance_7_100 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n) (hC' : optimalConstant n ≤ 167 / 400)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 96 / 25)
    (hr65 : thirdAbsoluteMoment P < 6 / 5)
    (hE : |fourierRemainderE P n H| ≤ 31 / 10 + (1 / 4) * |H|) :
    ∃! s : BoundedSupportGap P, s.left < -(7 / 100 : ℝ) ∧ (7 / 100 : ℝ) < s.right := by
  simpa using floor40_entry_clearance_aux hP hn H hmax hC hC' hS hr65 (K := 31 / 10) (δ := 7 / 100)
    (by norm_num) (by simpa using hE) (by norm_num) fun i j k hi =>
    ⟨(checkedEntry40 i j k hi).1, (checkedEntry40 i j k hi).2.1⟩

/-- Symmetric central-gap clearance `(-1/5, 1/5)` at `40 ≤ n` (`ρ < 6/5`, `K = 3/2`). -/
theorem floor40_central_gap_clearance_1_5 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n) (hC' : optimalConstant n ≤ 167 / 400)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 96 / 25)
    (hr65 : thirdAbsoluteMoment P < 6 / 5)
    (hE : |fourierRemainderE P n H| ≤ 3 / 2 + (1 / 4) * |H|) :
    ∃! s : BoundedSupportGap P, s.left < -(1 / 5 : ℝ) ∧ (1 / 5 : ℝ) < s.right := by
  simpa using floor40_entry_clearance_aux hP hn H hmax hC hC' hS hr65 (K := 3 / 2) (δ := 1 / 5)
    (by norm_num) (by simpa using hE) (by norm_num) fun i j k hi =>
    ⟨(checkedEntry40 i j k hi).2.2.2.1, (checkedEntry40 i j k hi).2.2.2.2.1⟩

/-- Symmetric central-gap clearance `(-1/4, 1/4)` at `40 ≤ n` (`ρ < 6/5`, `K = 6/5`). -/
theorem floor40_central_gap_clearance_1_4 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n) (hC' : optimalConstant n ≤ 167 / 400)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 96 / 25)
    (hr65 : thirdAbsoluteMoment P < 6 / 5)
    (hE : |fourierRemainderE P n H| ≤ 6 / 5 + (1 / 4) * |H|) :
    ∃! s : BoundedSupportGap P, s.left < -(1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < s.right := by
  simpa using floor40_entry_clearance_aux hP hn H hmax hC hC' hS hr65 (K := 6 / 5) (δ := 1 / 4)
    (by norm_num) (by simpa using hE) (by norm_num) fun i j k hi =>
    ⟨(checkedEntry40 i j k hi).2.2.2.2.2.2.1, (checkedEntry40 i j k hi).2.2.2.2.2.2.2⟩

/-- Closed-interval nullity `(P : Measure ℝ) (Icc (-(1/4)) (1/4)) = 0` at `40 ≤ n` (`ρ < 6/5`, `K = 6/5`). -/
theorem floor40_closed_interval_null_1_4 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n) (hC' : optimalConstant n ≤ 167 / 400)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 96 / 25)
    (hr65 : thirdAbsoluteMoment P < 6 / 5)
    (hE : |fourierRemainderE P n H| ≤ 6 / 5 + (1 / 4) * |H|) :
    (P : Measure ℝ) (Icc (-(1 / 4 : ℝ)) (1 / 4)) = 0 := by
  obtain ⟨s, hs, _⟩ := floor40_central_gap_clearance_1_4 hP hn H hmax hC hC' hS hr65 hE
  apply measure_mono_null _ s.measure_gap
  exact fun _ hx => ⟨hs.1.trans_le hx.1, hx.2.trans_lt hs.2⟩

private theorem phaseGate_of_series_40 {T B : ℝ}
    (h : B ≤ (4097 / 10000) * 40 * (1 - 1 / (∑ i ∈ Finset.range 6, (T ^ 2 / (2 * 40)) ^ i / i.factorial))) :
    B ≤ (4097 / 10000) * 40 * (1 - Real.exp (-(T ^ 2 / (2 * 40)))) := by
  let x := T ^ 2 / (2 * 40)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have ht := Real.sum_le_exp_of_nonneg hx 6
  have hs : 0 < ∑ i ∈ Finset.range 6, x ^ i / i.factorial := by
    apply Finset.sum_pos'
    · intro _ _; positivity
    · exact ⟨0, by decide, by simp⟩
  have he : Real.exp (-x) ≤ 1 / (∑ i ∈ Finset.range 6, x ^ i / i.factorial) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hs ht
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) (by norm_num))

private theorem phaseGates40 :
    (47 / 5 : ℝ) ≤ (4097 / 10000) * 40 * (1 - Real.exp (-((83 / 10) ^ 2 / (2 * 40)))) ∧
    (24 / 5 : ℝ) ≤ (4097 / 10000) * 40 * (1 - Real.exp (-((53 / 10) ^ 2 / (2 * 40)))) ∧
    (23 / 5 : ℝ) ≤ (4097 / 10000) * 40 * (1 - Real.exp (-((26 / 5) ^ 2 / (2 * 40)))) := by
  refine ⟨phaseGate_of_series_40 ?_, phaseGate_of_series_40 ?_, phaseGate_of_series_40 ?_⟩ <;>
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Uniform raw-threshold bounds `|H| < 83/10` (`ρ < 37/20`), `|H| < 53/10` (`K = 3/2`, `ρ < 6/5`),
and `|H| < 26/5` (`K = 6/5`, `ρ < 6/5`) at `40 ≤ n`. -/
theorem floor40_abs_threshold_lt {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n) (hC' : optimalConstant n ≤ 167 / 400)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 96 / 25) :
    (thirdAbsoluteMoment P < 37 / 20 →
      |fourierRemainderE P n H| ≤ 31 / 10 + (1 / 4) * |H| → |H| < 83 / 10) ∧
    (thirdAbsoluteMoment P < 6 / 5 →
      |fourierRemainderE P n H| ≤ 3 / 2 + (1 / 4) * |H| → |H| < 53 / 10) ∧
    (thirdAbsoluteMoment P < 6 / 5 →
      |fourierRemainderE P n H| ≤ 6 / 5 + (1 / 4) * |H| → |H| < 26 / 5) := by
  have hc : (4097 / 10000 : ℝ) ≤ optimalConstant n := certConstCE_lower.le.trans hC
  have h40 : (40 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · intro hu hE
    have hrel := (floor40_relative_remainder_lt hP n H (optimalConstant n) hS hu ⟨hc, hC'⟩ hE).1
    exact optimizer_abs_threshold_lt_of_relative_phase_price hP n (by omega) H hmax hC
      hrel (by norm_num) h40 (by norm_num) phaseGates40.1
  · intro hr65 hE
    have hrel := (floor40_entry_relative_remainder_lt hP n H (optimalConstant n) hS hr65 ⟨hc, hC'⟩ hE).1 le_rfl
    exact optimizer_abs_threshold_lt_of_relative_phase_price hP n (by omega) H hmax hC
      hrel (by norm_num) h40 (by norm_num) phaseGates40.2.1
  · intro hr65 hE
    have hrel := (floor40_entry_relative_remainder_lt hP n H (optimalConstant n) hS hr65 ⟨hc, hC'⟩ hE).2 le_rfl
    exact optimizer_abs_threshold_lt_of_relative_phase_price hP n (by omega) H hmax hC
      hrel (by norm_num) h40 (by norm_num) phaseGates40.2.2

/-- Floor-40 (`N = 40`) defect and Gaussian phase-smoothing bounds from any strict conservation cap `T ≤ 16`. -/
theorem floor40_smoothing_phase_density_bounds {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n) {T : ℝ}
    (hRT : conservationRemainder P n H (optimalConstant n) < T)
    (hT16 : T ≤ 16) :
    (n : ℝ) * supportGapDefect P < 15000 * T / 997 ∧
      supportGapDefect P < 15000 * T / (997 * 40) ∧
      (997 / 2500 : ℝ) * (1 - 5 * T / (2 * 40)) <
        gaussianPDFReal 0 1 0 * Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) := by
  have h := conservation_feedback_values_of_attains hP n (by omega) H hmax hC
    (N := 40) (V := 1) (by norm_num) (by exact_mod_cast hn) hRT (by linarith)
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end BerryEsseen
