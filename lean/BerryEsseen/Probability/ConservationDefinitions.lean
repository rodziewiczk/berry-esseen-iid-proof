module

public import BerryEsseen.Probability.ContactGapIntegral
public import BerryEsseen.Analysis.GaussianDensityDerivatives

/-!
# The actual optimizer's conservation remainder

Every moment and gap charge belongs to one common marginal. The remainder
uses the existing actual-law Fourier error, rather than a supplied error term.
Its scalar c argument is retained for later parameter-cell bounds.
-/

@[expose] public section
noncomputable section
open ProbabilityTheory

namespace BerryEsseen

def supportGapOmega (P : MeasureTheory.ProbabilityMeasure ℝ) : ℝ :=
  supportGapJ1 P + (fourthMoment P - 3) / 6

/-- The exact expression R_c in `j:core:remainder`. -/
def conservationRemainder (P : MeasureTheory.ProbabilityMeasure ℝ)
    (n : ℕ) (H c : ℝ) : ℝ :=
  c * (3 * signedSecondMoment P * supportGapJ P / 2 +
    3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P) +
  H * (c * k1Moment P + gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) * supportGapOmega P) -
  H^2 * (c * thirdAbsoluteMoment P +
    thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) / 2) +
  fourierRemainderE P n H

/-- The raw-threshold phase is H²/(2n), not H²/2. -/
theorem gaussianPDFReal_normalized_threshold (n : ℕ) (hn : 0 < n) (H : ℝ) :
    gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) =
      gaussianPDFReal 0 1 0 * Real.exp (-(H^2 / (2 * (n : ℝ)))) := by
  rw [gaussianPDFReal_std_eq]
  congr 2
  rw [div_pow, Real.sq_sqrt (Nat.cast_pos.mpr hn).le]
  ring

end BerryEsseen
