module

public import BerryEsseen.Analysis.QuarticComparison
public import BerryEsseen.Probability.BoundedNoiseMoments

/-!
# Quartic comparison for an actual finite independent noise sum

All moment and integrability inputs are derived here from measurable,
mutually independent, centered summands with a common almost-sure support
bound. The summands need not have identical laws, as is appropriate after
conditioning on the two cluster labels in the manuscript.

The phase function and its derivative bounds are explicit inputs. Acquisition
of those bounds and the coupling to the original iid sum remain separate.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BerryEsseen

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The closed-event comparison for a finite sum of actual independent bounded
centered noises. No third/fourth-moment bounds or integrability assumptions
are supplied as extra premises: they follow from the summand hypotheses. -/
theorem boundedNoise_closedProbability_floor_le
    {ι : Type*} (U : ι → Ω → ℝ) (s : Finset ι)
    (hInd : iIndepFun U μ) (hMeas : ∀ i, Measurable (U i))
    (hMean : ∀ i, (∫ ω, U i ω ∂μ) = 0)
    {A : ℝ} (hA : 0 ≤ A) (hBound : ∀ i, ∀ᵐ ω ∂μ, |U i ω| ≤ A)
    {c R₀ aLow aHigh : ℝ} (hc : 0 < c) (hR₀ : 0 ≤ R₀)
    (hLow : 0 < aLow) (hHigh : 0 < aHigh)
    (u r : ℝ) (f : ℝ → ℝ) (hr : 0 ≤ r) (hu : u ∈ Set.Icc (-r) r)
    (hf : ContinuousOn f (Set.Icc (-r) r))
    (hdf : DifferentiableOn ℝ f (Set.Ioo (-r) r))
    (hderiv : ∀ x ∈ Set.Ioo (-r) r, aLow ≤ deriv f x ∧ deriv f x ≤ aHigh)
    (hf0 : f 0 = 0) :
    let W := fun ω => ∑ i ∈ s, U i ω
    let t := ∫ ω, W ω ^ 2 ∂μ
    μ.real {ω | W ω ≤ u} + (∫ ω, incomingFloorReward c R₀ (W ω - u) ∂μ) ≤
      1 + f u - quarticTailLoss (phaseSlope aLow aHigh u) c R₀ A t u := by
  let W := fun ω => ∑ i ∈ s, U i ω
  have hWm : Measurable W := s.measurable_sum (fun i _ => hMeas i)
  obtain ⟨hW0, hInt, hThird, hFourth⟩ :=
    BoundedNoise.independent_sum_moments U s hInd hMeas hMean hA hBound
  have he : (fun ω => |W ω| ^ 4) = (fun ω => W ω ^ 4) := by
    funext ω
    calc
      |W ω| ^ 4 = (|W ω| ^ 2) ^ 2 := by ring
      _ = (W ω ^ 2) ^ 2 := by rw [sq_abs]
      _ = W ω ^ 4 := by ring
  have hW4 : Integrable (fun ω => |W ω| ^ 4) μ := by
    rw [he]
    exact hInt 4
  exact closedProbability_floor_le_of_deriv_bounds hWm hW4 hW0
    hc hR₀ hLow hHigh A (∫ ω, W ω ^ 2 ∂μ) u r f hA rfl hThird hFourth
    hr hu hf hdf hderiv hf0

end BerryEsseen
