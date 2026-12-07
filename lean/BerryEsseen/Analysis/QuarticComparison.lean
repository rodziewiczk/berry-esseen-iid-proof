module

public import BerryEsseen.Analysis.QuarticExpectation
public import BerryEsseen.Analysis.PhaseSlope

/-!
# From the quartic expectation to a closed-event comparison

This combines the pointwise majorant, proved integrability, exact shifted
moments and the phase-slope inequality. The result concerns an actual random
variable and keeps the incoming floor reward. The further coupling to the
manuscript's binomial count and Gaussian comparison is a separate obligation.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BerryEsseen

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

/-- Exact complementation at atoms: the closed event is the complement of
the strict upper event, not of the non-strict upper event. -/
theorem closedProbability_eq_one_sub_strict (hXm : Measurable X) (u : ℝ) :
    μ.real {ω | X ω ≤ u} = 1 - μ.real {ω | u < X ω} := by
  have hs : MeasurableSet {ω | u < X ω} := measurableSet_lt measurable_const hXm
  have he : {ω | u < X ω}ᶜ = {ω | X ω ≤ u} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  rw [← he, measureReal_compl hs, probReal_univ]

/-- A closed-CDF comparison with the incoming reward retained. The third
and fourth moment bounds are visible assumptions here. -/
theorem closedProbability_floor_le_phase_sub_loss
    (hXm : Measurable X)
    (hX4 : Integrable (fun ω => |X ω| ^ 4) μ)
    (hcentered : (∫ ω, X ω ∂μ) = 0)
    {a c R₀ : ℝ} (ha : 0 < a) (hc : 0 < c) (hR₀ : 0 ≤ R₀)
    (A t u f : ℝ) (hA : 0 ≤ A)
    (hsecond : (∫ ω, X ω ^ 2 ∂μ) = t)
    (hthird : |∫ ω, X ω ^ 3 ∂μ| ≤ A * t)
    (hfourth : (∫ ω, X ω ^ 4 ∂μ) ≤ A ^ 2 * t + 3 * t ^ 2)
    (hf : a * u ≤ f) :
    μ.real {ω | X ω ≤ u} + (∫ ω, incomingFloorReward c R₀ (X ω - u) ∂μ) ≤
      1 + f - quarticTailLoss a c R₀ A t u := by
  have hi := strictProbability_floor_le_quartic hXm hX4 ha hc hR₀ u
  have hl := matchedSlopeMajorant_tail_loss hXm.aestronglyMeasurable hX4
    hcentered a c R₀ A t u f hA hsecond hthird hfourth hf
  rw [closedProbability_eq_one_sub_strict hXm u]
  linarith

/-- The same actual closed-event comparison with the phase lower bound
derived from derivative bounds on a closed interval, for both phase signs. -/
theorem closedProbability_floor_le_of_deriv_bounds
    (hXm : Measurable X)
    (hX4 : Integrable (fun ω => |X ω| ^ 4) μ)
    (hcentered : (∫ ω, X ω ∂μ) = 0)
    {c R₀ aLow aHigh : ℝ} (hc : 0 < c) (hR₀ : 0 ≤ R₀)
    (hLow : 0 < aLow) (hHigh : 0 < aHigh)
    (A t u r : ℝ) (f : ℝ → ℝ) (hA : 0 ≤ A)
    (hsecond : (∫ ω, X ω ^ 2 ∂μ) = t)
    (hthird : |∫ ω, X ω ^ 3 ∂μ| ≤ A * t)
    (hfourth : (∫ ω, X ω ^ 4 ∂μ) ≤ A ^ 2 * t + 3 * t ^ 2)
    (hr : 0 ≤ r) (hu : u ∈ Set.Icc (-r) r)
    (hf : ContinuousOn f (Set.Icc (-r) r))
    (hdf : DifferentiableOn ℝ f (Set.Ioo (-r) r))
    (hderiv : ∀ x ∈ Set.Ioo (-r) r, aLow ≤ deriv f x ∧ deriv f x ≤ aHigh)
    (hf0 : f 0 = 0) :
    μ.real {ω | X ω ≤ u} + (∫ ω, incomingFloorReward c R₀ (X ω - u) ∂μ) ≤
      1 + f u - quarticTailLoss (phaseSlope aLow aHigh u) c R₀ A t u :=
  closedProbability_floor_le_phase_sub_loss hXm hX4 hcentered
    (phaseSlope_pos hLow hHigh) hc hR₀ A t u (f u) hA hsecond hthird hfourth
    (phaseSlope_mul_le hr hu hf hdf hderiv hf0)

end BerryEsseen
