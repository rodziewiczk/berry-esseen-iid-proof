module

public import BerryEsseen.Analysis.AcquisitionFourier

/-! # Verified Fourier coefficients on the initial box

The moment-sensitive price can be evaluated on any narrower cell. Here it
is evaluated on the entire incoming box at floors 43 and 100. The comparison
at floor 43 also gives a convenient quarter-slope form for conservation. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

theorem acquisitionFourier_whole_box_prices :
    acquisitionFourierK 43 6 (37/20) ≤ 3 ∧
    acquisitionFourierK 100 6 (37/20) ≤ 2 ∧
    acquisitionFourierS 6 (37/20) ≤ 2/9 := by
  norm_num
  [acquisitionFourierK, acquisitionFourierS, acquisitionHighPrice, acquisitionLowZ,
   acquisitionLowA, acquisitionSqrtHi, acquisitionSqrtLo, acquisitionPairMass,
   separatedPairMassLower, highHalfPeriodKappa, highCoreSineSlope, highCutoffB,
   highChordSlope, highChordCq, highTailRationalL, acquisitionExpPrice,
   triangleLowL0, triangleLowLH, pairedLowL2, pairedLowB, pairedLowE,
   show Nat.sqrt (10000*43) = 655 by symm; exact Nat.eq_sqrt.mpr (by decide), show Nat.sqrt (10000*100) = 1000 by symm; exact Nat.eq_sqrt.mpr (by decide),
   show Nat.sqrt 430000 = 655 by symm; exact Nat.eq_sqrt.mpr (by decide), show Nat.sqrt 1000000 = 1000 by symm; exact Nat.eq_sqrt.mpr (by decide)]

theorem StandardizedLaw.acquisition_fourier_le_three {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n : ℕ} (hn : 43 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 4) (hM : fourthMoment P ≤ 6)
    (hr : thirdAbsoluteMoment P ≤ 37/20) :
    |fourierRemainderE P n H| ≤ 3 + (2/9)*|H| :=
  (hP.fourierRemainder_le_acquisitionPrice (by decide : 43 ≤ 43) hn H hR hM le_rfl
    ((abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hr) le_rfl).trans
    (add_le_add acquisitionFourier_whole_box_prices.1
      (mul_le_mul_of_nonneg_right acquisitionFourier_whole_box_prices.2.2 (abs_nonneg H)))

theorem StandardizedLaw.acquisition_fourier_le_four {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n : ℕ} (hn : 43 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 4) (hM : fourthMoment P ≤ 6)
    (hr : thirdAbsoluteMoment P ≤ 37/20) :
    |fourierRemainderE P n H| ≤ 4 + (1/4)*|H| :=
  (hP.acquisition_fourier_le_three hn H hR hM hr).trans
    (add_le_add (by norm_num) (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg H)))

theorem StandardizedLaw.acquisition_fourier_le_two {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n : ℕ} (hn : 100 ≤ n) (H : ℝ)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 4) (hM : fourthMoment P ≤ 6)
    (hr : thirdAbsoluteMoment P ≤ 37/20) :
    |fourierRemainderE P n H| ≤ 2 + (2/9)*|H| :=
  (hP.fourierRemainder_le_acquisitionPrice (by decide : 43 ≤ 100) hn H hR hM le_rfl
    ((abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hr) le_rfl).trans
    (add_le_add acquisitionFourier_whole_box_prices.2.1
      (mul_le_mul_of_nonneg_right acquisitionFourier_whole_box_prices.2.2 (abs_nonneg H)))

end BerryEsseen
