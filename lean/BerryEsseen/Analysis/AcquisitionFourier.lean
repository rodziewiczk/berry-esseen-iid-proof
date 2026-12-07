module

public import BerryEsseen.Analysis.AcquisitionFourierArithmetic

/-! # Actual-law Fourier estimates from a moment cell

The frequency bound depends on just the index floor, a fourth-moment bound
and an absolute signed-third-moment bound. The event used in the high-frequency
estimate has separation one half and mass at least one sixth. The sixth and
fifth moments used at low frequencies follow from the support and fourth moment.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

def acquisitionLowA (M : ℝ) : ℝ := max 2 (M-3)/24
def acquisitionLowZ (M g : ℝ) : ℝ := (10*g+4*M)/120

def acquisitionFourierK (N : ℕ) (M g : ℝ) : ℝ :=
  (16/25)*(triangleLowL0 (4/3) (2/3) (acquisitionLowZ M g) (acquisitionLowA M) g +
    acquisitionHighPrice N M +
    pairedLowL2 (acquisitionLowA M) (acquisitionLowZ M g) (16*M) g (12/25) (3/8) /
      acquisitionSqrtLo N)

def acquisitionFourierS (M g : ℝ) : ℝ :=
  (16/25)*triangleLowLH (4/3) (acquisitionLowA M) g

private theorem lowLambda_le {N : ℕ} (hN : 43 ≤ N) : lowLambda N ≤ 4/3 := by
  have h : (43:ℝ) ≤ N := by exact_mod_cast hN
  have hr : (N:ℝ)/((N:ℝ)-1) ≤ 43/42 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h1 : 1 ≤ (N:ℝ)/((N:ℝ)-1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hp : ((N:ℝ)/((N:ℝ)-1)) ^ ((3:ℝ)/2) ≤ ((N:ℝ)/((N:ℝ)-1))^2 := by
    rw [← Real.rpow_natCast _ 2]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  unfold lowLambda
  exact (mul_le_mul certFourierConstSqrtPi2_upper.le
    (hp.trans (pow_le_pow_left₀ (by linarith) hr 2))
    (Real.rpow_nonneg (by linarith) _) (by norm_num)).trans (by norm_num)

private theorem moments_le {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 4) {M g : ℝ} (hM : fourthMoment P ≤ M)
    (hg : |thirdSignedMoment P| ≤ g) :
    |fourierCoeffA P| ≤ acquisitionLowA M ∧ |fourierCoeffZ P| ≤ acquisitionLowZ M g ∧
      sixthMoment P ≤ 16*M := by
  have h6 := integrable_sixth_of_ae_abs_le hR
  have h4 := integrable_fourth_of_sixth h6
  have h41 := hP.one_le_fourthMoment h4
  have hf : fifthAbsoluteMoment P ≤ 4*fourthMoment P := by
    unfold fifthAbsoluteMoment fourthMoment
    rw [← integral_const_mul]
    apply integral_mono_ae (integrable_abs_pow_of_ae_abs_le hR 5) (h4.const_mul _)
    filter_upwards [hR] with x hx
    rw [pow_succ, pow_abs, abs_of_nonneg (show 0 ≤ x^4 by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have hs : sixthMoment P ≤ 16*fourthMoment P := by
    unfold sixthMoment fourthMoment
    rw [← integral_const_mul]
    apply integral_mono_ae h6 (h4.const_mul _)
    filter_upwards [hR] with x hx
    have hx2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at hx2
    calc
      x^6 = x^2*x^4 := by ring
      _ ≤ 16*x^4 := mul_le_mul_of_nonneg_right (by norm_num at hx2; exact hx2) (by positivity)
  constructor
  · rw [fourierCoeffA,acquisitionLowA,abs_le]
    constructor <;> linarith [le_max_left (2:ℝ) (M-3),le_max_right (2:ℝ) (M-3)]
  constructor
  · rw [fourierCoeffZ,acquisitionLowZ,abs_le]
    have h5 := abs_le.mp (abs_fifthSignedMoment_le_fifthAbsoluteMoment P)
    have hγ := abs_le.mp hg
    constructor <;> linarith [h5.1,h5.2,hγ.1,hγ.2]
  · linarith

theorem StandardizedLaw.fourierRemainder_le_acquisitionPrice {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {N n : ℕ} (hN : 43 ≤ N) (hn : N ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 4) {M g : ℝ} (hM : fourthMoment P ≤ M)
    (h6 : M ≤ 6) (hg : |thirdSignedMoment P| ≤ g) (hgu : g ≤ 37/20) :
    |fourierRemainderE P n H| ≤ acquisitionFourierK N M g + acquisitionFourierS M g*|H| := by
  have hint := integrable_sixth_of_ae_abs_le hR
  have h4 := integrable_fourth_of_sixth hint
  have h1 : 1 ≤ M := (hP.one_le_fourthMoment h4).trans hM
  have h43 : (43:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < (N:ℝ) := by linarith
  obtain ⟨hA,hZ,hS⟩ := moments_le hP hR hM hg
  have ha := acquisitionPairMass_ge_sixth h1 h6
  have hstar : (13/128:ℝ) ≤ highCStar M := by
    unfold highCStar highQuadC
    apply le_min <;> linarith
  have h3 : 1 ≤ 2*(N:ℝ)*(acquisitionPairMass M*highCoreSineSlope (1/4)^2*(1/4)^2) := by
    have h := mul_le_mul h43 ha (by norm_num) hNpos.le
    norm_num [highCoreSineSlope]
    nlinarith only [h]
  have h5 : 1 ≤ 2*(N:ℝ)*(acquisitionPairMass M*(23/48)^2) := by
    nlinarith only [mul_le_mul h43 ha (by norm_num) hNpos.le]
  have hgate : (1/4:ℝ) ≤ (N:ℝ)*highHalfPeriodKappa (acquisitionPairMass M) (1/2)*highCutoffB^2 := by
    unfold highHalfPeriodKappa highCutoffB
    nlinarith only [mul_le_mul h43 ha (by norm_num) hNpos.le]
  have hfreq := lowLambda_le hN
  have hb : (3/8:ℝ) ≤ (45-M)*(1-2/(N:ℝ))/96 := by
    have hh : 1-2/(43:ℝ) ≤ 1-2/(N:ℝ) :=
      sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h43) 1
    have hprod := mul_le_mul (by linarith : (39:ℝ) ≤ 45-M) hh (by norm_num) (by linarith)
    linarith
  have hraw := hP.abs_fourierRemainderE_le_uniform_triangle_refined_16_25 hint
    (N := (N:ℝ)) (by linarith) (by exact_mod_cast hn) H hA hZ hM hS hg hgu hfreq
    (c₁ := 2/3) (by linarith) (a₀ := 12/25) (by norm_num)
    (by rw [le_div_iff₀ (by positivity)]; linarith) (b₀ := 3/8) (by norm_num) hb
    (measurableSet_separatedPairEvent (1/2)) (hP.separatedPairMassLower_pos h4 hM (by norm_num : (1/2:ℝ)^2 < 2))
    (hP.separatedPairEvent_mass_lower h4 hM (by norm_num)) (by norm_num)
    (ae_separation_separatedPairEvent P (1/2)) (r := 1/4) (by norm_num) le_rfl
    (hP.pairCondSqDist_separatedPairEvent_le h4 hM (by norm_num))
    (by nlinarith only [mul_le_mul h43 hstar (by norm_num) hNpos.le]) h3 h5 (by linarith)
    (by intro _; unfold highChordCq; have hp := mul_le_mul h43
          (show (13/128:ℝ) ≤ (1/8-(M+3)/384) by linarith) (by norm_num) hNpos.le; nlinarith only [hp])
    hgate
  have hL := pairedLowL2_nonneg_of_M6 (acquisitionLowA M) (acquisitionLowZ M g)
    (show 0 ≤ 16*M by linarith) g (by norm_num : (0:ℝ) < 12/25) (by norm_num : (0:ℝ) < 3/8)
  have hdiv := div_le_div_of_nonneg_left hL (acquisitionSqrtLo_pos hN) (acquisitionSqrt_bounds N).1
  have hhigh := highRefinedSum_le_acquisitionHighPrice hN h1 h6
  unfold acquisitionFourierK acquisitionFourierS
  change _ ≤ (16/25)*(_+highRefinedSum M (acquisitionPairMass M) (1/2) (1/4) (2/acquisitionPairMass M) (N:ℝ)+_+_) at hraw
  linarith only [hraw,hhigh,hdiv]

end BerryEsseen
