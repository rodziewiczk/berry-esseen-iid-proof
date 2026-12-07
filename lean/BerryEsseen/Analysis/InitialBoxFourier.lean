module

public import BerryEsseen.Analysis.FourierActualRemainder
public import BerryEsseen.Analysis.SeparatedPairFourier
public import BerryEsseen.Analysis.RadialPricingAndKBounds

/-! # A uniform Fourier remainder on the initial optimizer box

Fix the index floor at 43, the separation at one, and the core frequency
radius at a quarter. The fourth moment and support radius bound every higher
moment used here. The separated event is constructed from two independent
copies of the law, before any gap in its support is known. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

/-- Constant and threshold coefficients from the fixed Fourier floor. -/
def initialBoxFourierConstant : ℝ :=
  (16/25)*(triangleLowL0 (lowLambda 43) (lowLambda 43/2) (3/8) (1/8) (37/20) +
    highBasicSum 6 (separatedPairMassLower 6 1) 1 (1/4) (2/separatedPairMassLower 6 1) 43 +
    pairedLowL2 (1/8) (3/8) 96 (37/20) (1/4) (1/4) / Real.sqrt 43)

def initialBoxFourierSlope : ℝ :=
  (16/25)*triangleLowLH (lowLambda 43) (1/8) (37/20)

theorem initialBox_fifth_sixth_moment_le {P : ProbabilityMeasure ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 4) (hM : fourthMoment P ≤ 6) :
    |fifthSignedMoment P| ≤ 24 ∧ sixthMoment P ≤ 96 := by
  have h6 := integrable_sixth_of_ae_abs_le hR
  have h4 := integrable_fourth_of_sixth h6
  have h5 : fifthAbsoluteMoment P ≤ 4 * fourthMoment P := by
    unfold fifthAbsoluteMoment fourthMoment
    rw [← integral_const_mul]
    apply integral_mono_ae (integrable_abs_pow_of_ae_abs_le hR 5) (h4.const_mul _)
    filter_upwards [hR] with x hx
    rw [pow_succ, pow_abs, abs_of_nonneg (show 0 ≤ x^4 by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have hh : sixthMoment P ≤ 16 * fourthMoment P := by
    unfold sixthMoment fourthMoment
    rw [← integral_const_mul]
    apply integral_mono_ae h6 (h4.const_mul _)
    filter_upwards [hR] with x hx
    have hx2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at hx2
    calc
      x^6 = x^2 * x^4 := by ring
      _ ≤ 16*x^4 := mul_le_mul_of_nonneg_right (by norm_num at hx2; exact hx2) (by positivity)
  constructor
  · linarith [abs_fifthSignedMoment_le_fifthAbsoluteMoment P]
  · linarith

theorem StandardizedLaw.initialBox_fourierRemainder_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n : ℕ} (hn : 43 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 4) (hM : fourthMoment P ≤ 6)
    (hr : thirdAbsoluteMoment P ≤ 37/20) :
    |fourierRemainderE P n H| ≤ initialBoxFourierConstant + initialBoxFourierSlope * |H| := by
  obtain ⟨h5,h6⟩ := initialBox_fifth_sixth_moment_le hR hM
  have hg := (abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hr
  have hA : |fourierCoeffA P| ≤ 1/8 := by
    rw [fourierCoeffA, abs_le]
    have hm0 : 0 ≤ fourthMoment P := integral_nonneg fun x => by positivity
    constructor <;> linarith
  have hZ : |fourierCoeffZ P| ≤ 3/8 := by
    rw [fourierCoeffZ, abs_le]
    rw [abs_le] at hg h5
    constructor <;> linarith [hg.1,hg.2,h5.1,h5.2]
  have hint := integrable_sixth_of_ae_abs_le hR
  have h4 := integrable_fourth_of_sixth hint
  have hd : (1:ℝ)^2 < 2 := by norm_num
  have h := hP.abs_fourierRemainderE_le_uniform_triangle_basic_16_25 hint
    (N := 43) (by norm_num) (by exact_mod_cast hn) H hA hZ hM h6 hg le_rfl le_rfl le_rfl
    (a₀ := 1/4) (by norm_num) (by norm_num)
    (b₀ := 1/4) (by norm_num) (by norm_num)
    (measurableSet_separatedPairEvent 1) (hP.separatedPairMassLower_pos h4 hM hd)
    (hP.separatedPairEvent_mass_lower h4 hM hd) (by norm_num)
    (ae_separation_separatedPairEvent P 1) (r := 1/4) (by norm_num) le_rfl
    (hP.pairCondSqDist_separatedPairEvent_le h4 hM hd)
    (by norm_num [highCStar,highQuadC,min_def])
    (by norm_num [separatedPairMassLower,highCoreSineSlope])
    (by norm_num [separatedPairMassLower]) (by norm_num)
  unfold initialBoxFourierConstant initialBoxFourierSlope
  linarith only [h]

end BerryEsseen
