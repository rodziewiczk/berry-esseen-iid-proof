module

public import BerryEsseen.Probability.ConservationDefinitions
public import BerryEsseen.Probability.ZeroBiasReplacement
public import BerryEsseen.Probability.WeightedContact
public import BerryEsseen.Analysis.TruncatedGaussianPayoff
public import BerryEsseen.Analysis.ConservationAlgebra

/-!
# Conservation at an actual ratio maximizer

Both evaluations of the contact-gap integral, the two expectation bridges,
and the signed-quadratic payoff identity now concern the same actual law.
This proves conservation without a supplied conservation or moment premise.
It does not supply the numerical remainder bound needed for acquisition.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- The raw conservation identity `j:core:contact-identity`. -/
theorem conservation_identity_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    conservationRemainder P n H (optimalConstant n) =
      (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P -
      (n : ℝ) * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) *
        (thirdSignedMoment P + 3 * supportGapJ P) / 6 +
      (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by
  have hscore : Real.sqrt (n : ℝ) *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) =
      optimalConstant n * thirdAbsoluteMoment P := by
    have hrho : thirdAbsoluteMoment P ≠ 0 := hP.thirdAbsoluteMoment_pos.ne'
    calc
      _ = (Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
          (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ)))) *
          thirdAbsoluteMoment P := by field_simp [hrho]
      _ = _ := by rw [hmax]
  have hdirect := contactGapIntegral_eq_direct_of_attains hP n hn H hmax
  rw [hP.integral_zeroBias_mul_replacementCDF_eq_truncated n hn H] at hdirect
  exact contact_conservation_algebra
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) (Real.sq_sqrt (Nat.cast_nonneg n))
    (contact_gap_integral_of_attains hP n hn H hmax) hdirect
    (by simpa only [neg_mul] using weighted_contact_identity_of_attains hP n hn H hmax)
    (truncated_moment_payoff_identity hP n hn H) hscore rfl

/-- The four-term positive-excess decomposition `j:core:positive-identity`.
The equality itself does not require C_n >= C_E. -/
theorem conservation_positive_identity_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    conservationRemainder P n H (optimalConstant n) =
      (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P +
      (n : ℝ) * esseenConstant * thirdAbsoluteMoment P *
        (1 - Real.exp (-(H^2 / (2 * (n : ℝ))))) +
      (n : ℝ) * gaussianPDFReal 0 1 0 * Real.exp (-(H^2 / (2 * (n : ℝ)))) *
        supportGapDefect P / 6 +
      (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by
  rw [conservation_identity_of_attains hP n hn H hmax,
    gaussianPDFReal_normalized_threshold n hn H, esseenConstant_eq_phi0]
  dsimp [supportGapDefect, GapFamily.defect, supportGapJ]
  ring

/-- All four resource terms are nonnegative, including the equality case
C_n = C_E. No division by the positive excess is used. -/
theorem conservationRemainder_nonneg_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n) :
    0 ≤ conservationRemainder P n H (optimalConstant n) := by
  rw [conservation_positive_identity_of_attains hP n hn H hmax]
  have hw : 0 ≤ H^2 / (2 * (n : ℝ)) := by positivity
  have he : 0 ≤ 1 - Real.exp (-(H^2 / (2 * (n : ℝ)))) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw))
  positivity [sub_nonneg.mpr hC, hP.thirdAbsoluteMoment_pos,
    esseenConstant_pos, gaussianPDFReal_nonneg 0 1 0,
    hP.supportGapDefect_nonneg, hP.contactGapL_nonneg n H]

end BerryEsseen
