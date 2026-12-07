module

public import BerryEsseen.Probability.Contact
public import BerryEsseen.Probability.ContactRegularity
public import BerryEsseen.Analysis.ContactSupport
public import BerryEsseen.Analysis.ContactMajorant

/-!
# Compactly supported attainment and the contact majorant

This completes `j:core:attainment`. The previously constructed optimizer
satisfies contact; conservation gives zero integral, upper semicontinuity
extends equality to its whole closed support, and the cubic penalty bounds
that support. All hypotheses of the generic support argument are discharged.
The conclusion holds for every positive sample size, hence in particular for
the manuscript's `n ≥ 2`. It does not establish the sharp upper bound for C_n.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BerryEsseen

theorem contactExpression_eq_zero_on_support_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    ∀ y ∈ (P : Measure ℝ).support,
      contactExpression n H (optimalConstant n) (thirdAbsoluteMoment P)
        (signedSecondMoment P) (rawSumCDF P n H) (rawSumCDF P (n - 1) (H - y)) y = 0 := by
  exact contactExpression_eq_zero_on_support (P : Measure ℝ) n H (optimalConstant n)
    (thirdAbsoluteMoment P) (signedSecondMoment P) (rawSumCDF P n H)
    (fun y => rawSumCDF P (n - 1) (H - y))
    (upperSemicontinuous_replacementCDF P (n - 1) H)
    (integrable_rawContactExpression hP n H (optimalConstant n))
    (contactExpression_nonpos_of_attains hP n hn H hmax)
    (integral_rawContactExpression_eq_zero hP n hn H (optimalConstant n))

theorem isCompact_support_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    IsCompact (P : Measure ℝ).support := by
  exact isCompact_support_of_contactExpression (P : Measure ℝ) n H (optimalConstant n)
    (thirdAbsoluteMoment P) (signedSecondMoment P) (rawSumCDF P n H)
    (optimalConstant_pos n hn) (fun y => rawSumCDF P (n - 1) (H - y))
    (upperSemicontinuous_replacementCDF P (n - 1) H)
    (fun y => ⟨rawSumCDF_nonneg P (n - 1) (H - y), rawSumCDF_le_one P (n - 1) (H - y)⟩)
    (integrable_rawContactExpression hP n H (optimalConstant n))
    (contactExpression_nonpos_of_attains hP n hn H hmax)
    (integral_rawContactExpression_eq_zero hP n hn H (optimalConstant n))

/-- The actual replacement CDF lies below Q everywhere and equals it on
the entire closed support, including its non-atomic limit points. -/
theorem contactMajorant_spec_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    (∀ y, rawSumCDF P (n - 1) (H - y) ≤
      contactMajorant n H (optimalConstant n) (thirdAbsoluteMoment P)
        (signedSecondMoment P) (rawSumCDF P n H) y) ∧
    (∀ y ∈ (P : Measure ℝ).support, rawSumCDF P (n - 1) (H - y) =
      contactMajorant n H (optimalConstant n) (thirdAbsoluteMoment P)
        (signedSecondMoment P) (rawSumCDF P n H) y) := by
  constructor
  · intro y
    exact (contactExpression_nonpos_iff_majorant n hn _ _ _ _ _ _ _).mp
      (contactExpression_nonpos_of_attains hP n hn H hmax y)
  · intro y hy
    exact (contactExpression_zero_iff_majorant n hn _ _ _ _ _ _ _).mp
      (contactExpression_eq_zero_on_support_of_attains hP n hn H hmax y hy)

/-- Full existence/contact/compact-support conclusion, with no supplied
optimizer, derivative, regularity, support or certificate premise. -/
theorem exists_compact_attaining_contact (n : ℕ) (hn : 0 < n) :
    ∃ P : ProbabilityMeasure ℝ, StandardizedLaw P ∧
      IsCompact (P : Measure ℝ).support ∧ ∃ H : ℝ,
      (Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) ∧
      (∀ y, contactExpression n H (optimalConstant n) (thirdAbsoluteMoment P)
        (signedSecondMoment P) (rawSumCDF P n H) (rawSumCDF P (n - 1) (H - y)) y ≤ 0) ∧
      (∀ y ∈ (P : Measure ℝ).support,
        contactExpression n H (optimalConstant n) (thirdAbsoluteMoment P)
          (signedSecondMoment P) (rawSumCDF P n H) (rawSumCDF P (n - 1) (H - y)) y = 0) ∧
      (∀ y, rawSumCDF P (n - 1) (H - y) ≤
        contactMajorant n H (optimalConstant n) (thirdAbsoluteMoment P)
          (signedSecondMoment P) (rawSumCDF P n H) y) ∧
      (∀ y ∈ (P : Measure ℝ).support, rawSumCDF P (n - 1) (H - y) =
        contactMajorant n H (optimalConstant n) (thirdAbsoluteMoment P)
          (signedSecondMoment P) (rawSumCDF P n H) y) := by
  obtain ⟨P, hP, H, hmax, hcontact⟩ := exists_attaining_contact n hn
  exact ⟨P, hP, isCompact_support_of_attains hP n hn H hmax, H, hmax, hcontact,
    contactExpression_eq_zero_on_support_of_attains hP n hn H hmax,
    contactMajorant_spec_of_attains hP n hn H hmax⟩

end BerryEsseen
