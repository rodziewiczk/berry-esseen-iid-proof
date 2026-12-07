module

public import BerryEsseen.Probability.TargetScore
public import BerryEsseen.Probability.ConditionalThirdMoments

/-!
# The actual-law quartic bound in fixed-target coordinates

The previous probability comparison supplies the error estimate used here.
The resulting margin keeps the binary reserve, the signed Gaussian variance
correction, the quartic loss, and the fixed target times the moment correction.
Support acquisition, incoming count ratios and nonnegativity of this combined
margin are still obligations. Neither the loss nor the moment correction is
silently assumed positive.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BerryEsseen.Mixture

/-- The explicit quartic loss with the actual count variance and Gaussian slopes. -/
def signQuarticLoss (P : ProbabilityMeasure ℝ) (n k : ℕ) (c R A u r : ℝ) : ℝ :=
  let δ := (k : ℝ) - (n : ℝ) * (P (Set.Ioi 0) : ℝ)
  let h := Real.sqrt ((n : ℝ) * signTotalVariance P)
  let weight := signCountMass P n k
  let a := phaseSlope (gaussianPhaseLower δ h weight r) (gaussianPhaseUpper h weight) u
  quarticTailLoss a c R A (signCountVariance P n k) u

/-- The combined reserve whose nonnegativity is needed for this target and phase. -/
def signTargetReserve (P : ProbabilityMeasure ℝ) (n k : ℕ) (T loss : ℝ) : ℝ :=
  rhoB (P (Set.Ioi 0) : ℝ) * (T - binomialReferenceScore P n k) +
    Real.sqrt (n : ℝ) * (gaussianCDF (signPhaseThreshold P n k 0) -
      gaussianCDF (binaryPhaseThreshold P n k)) +
    Real.sqrt (n : ℝ) * signCountMass P n k * loss +
    T * (thirdAbsoluteMoment P - rhoB (P (Set.Ioi 0) : ℝ))

/-- The actual iid quartic comparison implies the manuscript fixed-target
margin. All moment, scale, and Gaussian calculus inputs have been discharged. -/
theorem standardized_target_margin_le
    (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    (n k : ℕ) (hn : 0 < n) (hk : k ≤ n)
    (a₀ a₁ d₀ c R A u r T : ℝ)
    (hc : 0 < c) (hinward : a₀ + a₁ ≤ d₀) (hgap : c ≤ 1 - d₀) (hR : 0 ≤ R)
    (hratio : ∀ j, k < j → j ≤ n → signCountMass P n j ≤ R * signCountMass P n k)
    (hBound₀ : ∀ᵐ x ∂negativeSignNoise P, x ≤ a₀)
    (hBound₁ : ∀ᵐ x ∂positiveSignNoise P, -a₁ ≤ x)
    (hA : 0 ≤ A)
    (hAbs₀ : ∀ᵐ x ∂negativeSignNoise P, |x| ≤ A)
    (hAbs₁ : ∀ᵐ x ∂positiveSignNoise P, |x| ≤ A)
    (hr : 0 ≤ r) (hu : u ∈ Set.Icc (-r) r) :
    signTargetReserve P n k T (signQuarticLoss P n k c R A u r) ≤
      thirdAbsoluteMoment P * (T - positiveCdfScore P n (signPhaseThreshold P n k u)) := by
  apply fixed_target_margin_of_gaussian_bound P hP n k u T
  simpa only [signPhaseThreshold, signCountCDF, signCountMass, signQuarticLoss, add_zero]
    using standardized_gaussianError_le_quarticLoss P hP n k hn hk
      a₀ a₁ d₀ c R A u r hc hinward hgap hR hratio hBound₀ hBound₁ hA hAbs₀ hAbs₁ hr hu

/-- A verified nonnegative combined reserve proves the bound for the actual
signed score at this phase. This is a conditional application, not acquisition
of the support bounds or coverage of all laws and thresholds. -/
theorem standardized_positiveCdfScore_le_of_reserve
    (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    (n k : ℕ) (hn : 0 < n) (hk : k ≤ n)
    (a₀ a₁ d₀ c R A u r T : ℝ)
    (hc : 0 < c) (hinward : a₀ + a₁ ≤ d₀) (hgap : c ≤ 1 - d₀) (hR : 0 ≤ R)
    (hratio : ∀ j, k < j → j ≤ n → signCountMass P n j ≤ R * signCountMass P n k)
    (hBound₀ : ∀ᵐ x ∂negativeSignNoise P, x ≤ a₀)
    (hBound₁ : ∀ᵐ x ∂positiveSignNoise P, -a₁ ≤ x)
    (hA : 0 ≤ A)
    (hAbs₀ : ∀ᵐ x ∂negativeSignNoise P, |x| ≤ A)
    (hAbs₁ : ∀ᵐ x ∂positiveSignNoise P, |x| ≤ A)
    (hr : 0 ≤ r) (hu : u ∈ Set.Icc (-r) r)
    (hreserve : 0 ≤ signTargetReserve P n k T (signQuarticLoss P n k c R A u r)) :
    positiveCdfScore P n (signPhaseThreshold P n k u) ≤ T := by
  apply positiveCdfScore_le_of_margin_nonneg P hP
  exact hreserve.trans (standardized_target_margin_le P hP n k hn hk
    a₀ a₁ d₀ c R A u r T hc hinward hgap hR hratio hBound₀ hBound₁ hA hAbs₀ hAbs₁ hr hu)

end BerryEsseen.Mixture
