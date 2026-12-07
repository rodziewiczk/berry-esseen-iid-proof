module

public import BerryEsseen.Probability.CompactAttainment
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Higher moments after compactly supported attainment

Higher moments may be used for a maximizing law only after its compact
support has been proved. The bounds here depend on that law; no uniform
support radius or numerical moment bound is asserted.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace BerryEsseen

/-- A finite real measure with compact support integrates every continuous
real function. The measure is concentrated on its closed support. -/
theorem integrable_continuous_of_isCompact_support {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hs : IsCompact μ.support) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  have hi := hf.continuousOn.integrableOn_compact (μ := μ) hs
  change Integrable f (μ.restrict μ.support) at hi
  rwa [Measure.restrict_eq_self_of_ae_mem (s := μ.support) (Measure.support_mem_ae (μ := μ))] at hi

theorem integrable_abs_pow_of_isCompact_support {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hs : IsCompact μ.support) (k : ℕ) : Integrable (fun x : ℝ => |x| ^ k) μ :=
  integrable_continuous_of_isCompact_support hs (by fun_prop)

theorem integrable_pow_of_isCompact_support {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hs : IsCompact μ.support) (k : ℕ) : Integrable (fun x : ℝ => x ^ k) μ :=
  integrable_continuous_of_isCompact_support hs (by fun_prop)

theorem integrable_shift_abs_pow_of_isCompact_support {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hs : IsCompact μ.support) (a : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ => |x-a| ^ k) μ :=
  integrable_continuous_of_isCompact_support hs (by fun_prop)

/-- Every actual maximizing law admits continuous integrands. Compactness
is a proved consequence of attainment, rather than a premise here. -/
theorem integrable_continuous_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (P : Measure ℝ) :=
  integrable_continuous_of_isCompact_support (isCompact_support_of_attains hP n hn H hmax) hf

theorem integrable_abs_pow_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (k : ℕ) : Integrable (fun x : ℝ => |x| ^ k) (P : Measure ℝ) :=
  integrable_continuous_of_attains hP n hn H hmax (by fun_prop)

theorem integrable_pow_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (P : Measure ℝ) :=
  integrable_continuous_of_attains hP n hn H hmax (by fun_prop)

theorem integrable_shift_abs_pow_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (a : ℝ) (k : ℕ) : Integrable (fun x : ℝ => |x-a| ^ k) (P : Measure ℝ) :=
  integrable_continuous_of_attains hP n hn H hmax (by fun_prop)

/-- Unconditional existence of a maximizing standardized law with every
integer absolute moment finite. There is no uniform moment bound. -/
theorem exists_compact_attaining_all_moments (n : ℕ) (hn : 0 < n) :
    ∃ P : ProbabilityMeasure ℝ, StandardizedLaw P ∧ IsCompact (P : Measure ℝ).support ∧
      (∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) (P : Measure ℝ)) ∧ ∃ H : ℝ,
      Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n := by
  obtain ⟨P, hP, hs, H, hmax, _⟩ := exists_compact_attaining_contact n hn
  exact ⟨P, hP, hs, fun k => integrable_abs_pow_of_isCompact_support hs k, H, hmax⟩

end BerryEsseen
