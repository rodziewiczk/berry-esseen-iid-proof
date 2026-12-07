module

public import BerryEsseen.Analysis.InitialBoxFourier
public import BerryEsseen.Certificates.FourierAndPearsonCerts

/-! # Rational bounds for the initial-box Fourier constants

At the fixed floor 43 the six high-frequency contributions have simple
rational upper bounds. Splitting an exponential into 256 equal factors
suffices for every tail. Only the core-period term uses the two finite sums. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

private theorem exp_neg_le_grid_power {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1/(1+x/256)^256 := by
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    (1+x/256)^256 ≤ (Real.exp (x/256))^256 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (x/256)]) 256
    _ = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private theorem sqrt43_bounds : 131/20 ≤ Real.sqrt 43 ∧ Real.sqrt 43 ≤ 164/25 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num),Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩⟩

private theorem initialBox_lowLambda_le : lowLambda 43 ≤ 3/2 := by
  have hp := certFourierConstSqrtPi2_upper
  unfold lowLambda
  have hr : ((43:ℝ)/(43-1)) ^ ((3:ℝ)/2) ≤ (43/(43-1) : ℝ)^2 := by
    rw [← Real.rpow_natCast ((43:ℝ)/(43-1)) 2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  calc
    _ ≤ (251/200)*((43:ℝ)/(43-1))^2 :=
      mul_le_mul hp.le hr (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    _ ≤ _ := by norm_num

private theorem initialBox_series_bounds : highSeriesS3 ≤ 1203/1000 ∧ highSeriesS5 (1/4) ≤ 429/100 := by
  have hset : Finset.Icc (1 : ℕ) 20 =
      {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20} := by decide
  norm_num [highSeriesS3,highSeriesS5,hset]

private theorem initialBox_high_core_le : highTerm2 (1/18) (1/4) 36 43 ≤ 47/10 := by
  obtain ⟨h3,h5⟩ := initialBox_series_bounds
  have hs : (47/200:ℝ) ≤ Real.sqrt (1/18) := Real.le_sqrt_of_sq_le (by norm_num)
  have hp : (111/20:ℝ) ≤ Real.pi ^ ((3:ℝ)/2) := by
    rw [pi_rpow_three_halves]
    have hpi : (157/50:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
    have hh := mul_le_mul hpi certFourierConstSqrtPi_lower.le
      (by norm_num : (0:ℝ) ≤ 4431/2500) Real.pi_pos.le
    linarith
  have hh : (14/5:ℝ) ≤ highCoreSineSlope (1/4) := by norm_num [highCoreSineSlope]
  have hd : (4*(111/20)*(14/5)*(47/200):ℝ) ≤
      4*Real.pi^((3:ℝ)/2)*highCoreSineSlope (1/4)*Real.sqrt (1/18) :=
    mul_le_mul (mul_le_mul (by linarith) hh (by norm_num) (by positivity)) hs (by norm_num)
      (by have := hh; positivity)
  unfold highTerm2
  dsimp only
  have hc := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 36) (by norm_num) hd
  have he : highSeriesS3+3*highSeriesS5 (1/4)/(43*(1/18)*highCoreSineSlope (1/4)^2) ≤ 19/10 := by
    unfold highCoreSineSlope
    norm_num
    linarith only [h3,h5]
  have hpos := highSeriesS5_pos (r := (1/4:ℝ)) le_rfl
  exact (mul_le_mul hc he (by positivity [highSeriesS3_pos]) (by norm_num)).trans (by norm_num)

private theorem initialBox_high_sum_le :
    highBasicSum 6 (1/18) 1 (1/4) 36 43 ≤ 17 := by
  obtain ⟨hsL,hsU⟩ := sqrt43_bounds
  have hπ2 : ((157/50:ℝ)^2) ≤ Real.pi^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_d6]) 2
  have h₁ : highTerm1 6 43 ≤ 1/5 := by
    unfold highTerm1
    norm_num [highCStar,highQuadC,min_def]
    have he := exp_neg_le_grid_power (by norm_num : (0:ℝ) ≤ 559/128)
    exact (mul_le_mul (by linarith : 2*Real.sqrt 43 ≤ 2*(164/25)) he
      (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have h₃ : highTerm3 (1/18) (1/4) 36 43 ≤ 37/10 := by
    unfold highTerm3
    dsimp only
    have hfac : 36*Real.sqrt 43/(2*Real.pi^2) ≤ (36*(164/25))/(2*(157/50)^2) :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) (by linarith)
    simp only [neg_mul]
    apply (mul_le_mul hfac (exp_neg_le_grid_power (by positivity)) (Real.exp_pos _).le
      (by norm_num)).trans
    norm_num [highCoreSineSlope]
  have h₄ : highTerm4 (1/18) 1 43 ≤ 59/10 := by
    norm_num [highTerm4,highHalfPeriodKappa,highCutoffB]
    have he := exp_neg_le_grid_power (by norm_num : (0:ℝ) ≤ 22747/51200)
    apply (div_le_div₀ (by positivity) he (by norm_num : (0:ℝ) < 42849/2560000*(131/20))
      (by linarith)).trans
    norm_num
  have h₅ : highTerm5 (1/18) 43 ≤ 12/5 := by
    norm_num [highTerm5,highCutoffB]
    have he := exp_neg_le_grid_power (by norm_num : (0:ℝ) ≤ 22747/41472)
    exact (mul_le_mul (div_le_div_of_nonneg_right hsU (by norm_num)) he
      (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have h₆ : highTerm6 6 43 ≤ 1/20 := by
    norm_num [highTerm6,highTailRationalL]
    have hs : Real.sqrt 5 ≤ 9/4 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have he := exp_neg_le_grid_power (by norm_num : (0:ℝ) ≤ 43/8)
    apply (mul_le_mul (mul_le_mul hsU he (Real.exp_pos _).le (by norm_num))
      (show _ ≤ 944/3353 + (9/4:ℝ)/3 by linarith) (by positivity) (by positivity)).trans
    norm_num
  unfold highBasicSum
  linarith only [h₁,initialBox_high_core_le,h₃,h₄,h₅,h₆]

theorem initialBoxFourier_rational_bounds :
    initialBoxFourierConstant ≤ 12 ∧ initialBoxFourierSlope ≤ 1/4 := by
  have hh : highBasicSum 6 (separatedPairMassLower 6 1) 1 (1/4) (2/separatedPairMassLower 6 1) 43 ≤ 17 := by
    convert initialBox_high_sum_le using 1; norm_num [separatedPairMassLower]
  have hL : pairedLowL2 (1/8) (3/8) 96 (37/20) (1/4) (1/4) ≤ 6 := by
    norm_num [pairedLowL2,pairedLowB,pairedLowE]
  have hL' : pairedLowL2 (1/8) (3/8) 96 (37/20) (1/4) (1/4) / Real.sqrt 43 ≤ 11/12 := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
    linarith only [hL,sqrt43_bounds.1]
  unfold initialBoxFourierConstant initialBoxFourierSlope triangleLowLH triangleLowL0
  constructor <;> linarith only [hh,initialBox_lowLambda_le,hL']

theorem StandardizedLaw.initialBox_fourierRemainder_le_rational {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n : ℕ} (hn : 43 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 4) (hM : fourthMoment P ≤ 6)
    (hr : thirdAbsoluteMoment P ≤ 37/20) :
    |fourierRemainderE P n H| ≤ 12 + (1/4)*|H| :=
  (hP.initialBox_fourierRemainder_le hn H hR hM hr).trans
    (add_le_add initialBoxFourier_rational_bounds.1
      (mul_le_mul_of_nonneg_right initialBoxFourier_rational_bounds.2 (abs_nonneg H)))

end BerryEsseen
