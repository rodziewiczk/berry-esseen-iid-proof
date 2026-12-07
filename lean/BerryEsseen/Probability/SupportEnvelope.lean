module

public import BerryEsseen.Analysis.GaussianSupportEnvelope

/-!
# A scalar envelope for the support of an actual optimizer

The Gaussian term in the predecessor contact inequality is strictly smaller
than a simple cubic envelope. Substitution gives a necessary, strict scalar
inequality at every point of the maximizing law's closed support. A point
where this scalar expression is nonpositive is therefore outside the support.

The predecessor gap `A - optimalConstant n` keeps its sign. The result uses
an upper bound on the predecessor constant; it does not assume monotonicity
of the optimal constants or assert existence of a maximizing law.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

/-- The explicit scalar support envelope, with the predecessor gap signed.
Here `rho` and `beta` will be the third absolute and signed second moments. -/
def predecessorSupportEnvelope (n : ℕ) (c rho beta A t : ℝ) : ℝ :=
  |t| ^ 3 / 15 + |t| / 5 + 1 / 4 +
    c * (-|t| ^ 3 + 3 / 2 * rho * t ^ 2 + 3 * beta * t +
      rho * supportScaleExcess (n : ℝ)) +
    rho * supportScale (n : ℝ) * (n : ℝ) * (A - c)

/-- The strict Gaussian bound turns any predecessor contact inequality into
strict positivity of the scalar envelope. No sign is required of `A - c`. -/
theorem predecessorSupportEnvelope_pos_of_contact
    (n : ℕ) (hn : 2 ≤ n) (H c rho beta A t : ℝ)
    (hcontact : 0 ≤ predecessorGaussianTerm n H t +
      c * (-|t| ^ 3 + 3 / 2 * rho * t ^ 2 + 3 * beta * t +
        rho * supportScaleExcess (n : ℝ)) +
      rho * supportScale (n : ℝ) * (n : ℝ) * (A - c)) :
    0 < predecessorSupportEnvelope n c rho beta A t := by
  have hGaussian := lt_of_le_of_lt (le_abs_self (predecessorGaussianTerm n H t))
    (abs_predecessorGaussianTerm_lt n hn H t)
  unfold predecessorSupportEnvelope
  linarith only [hcontact, hGaussian]

/-- At a support point of an actual optimizer, the explicit scalar envelope
is strictly positive under the same predecessor-bound hypothesis as the
contact theorem. The moments and predecessor product use the same marginal. -/
theorem predecessorSupportEnvelope_pos_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 2 ≤ n) (H A : ℝ)
    (hA : optimalConstant (n - 1) ≤ A)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (t : ℝ) (ht : t ∈ (P : Measure ℝ).support) :
    0 < predecessorSupportEnvelope n (optimalConstant n)
      (thirdAbsoluteMoment P) (signedSecondMoment P) A t := by
  exact predecessorSupportEnvelope_pos_of_contact n hn H (optimalConstant n)
    (thirdAbsoluteMoment P) (signedSecondMoment P) A t
    (predecessor_contact_of_attains hP n (by omega) H A hA hmax t ht)

/-- A nonpositive scalar envelope excludes the point from the maximizing
law's closed support, including the equality boundary of the envelope. -/
theorem not_mem_support_of_predecessorSupportEnvelope_nonpos
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 2 ≤ n) (H A : ℝ)
    (hA : optimalConstant (n - 1) ≤ A)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (t : ℝ)
    (henvelope : predecessorSupportEnvelope n (optimalConstant n)
      (thirdAbsoluteMoment P) (signedSecondMoment P) A t ≤ 0) :
    t ∉ (P : Measure ℝ).support := by
  intro ht
  exact (not_le_of_gt
    (predecessorSupportEnvelope_pos_of_attains hP n hn H A hA hmax t ht)) henvelope

end BerryEsseen
