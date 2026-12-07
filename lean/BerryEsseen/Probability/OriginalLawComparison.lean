module

public import BerryEsseen.Probability.OriginalLawMixture
public import BerryEsseen.Probability.IidMixtureComparison

/-!
# The count and quartic comparisons for the original iid law

Both component noises are constructed from the same original marginal.
The binomial mixture identity, independence of the common pairs and affine
threshold conversion are already proved. Only the displayed analytic inputs
on these actual noise laws remain premises; no desired CDF identity is one.
-/

public section

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace BerryEsseen.Mixture

private theorem original_phase_eq_mixture (P : ProbabilityMeasure ℝ)
    (S : Set ℝ) (hS : MeasurableSet S) (a d : ℝ) (hd : 0 < d)
    (n k : ℕ) (u : ℝ) :
    (Measure.pi (fun _ : Fin n => (P : Measure ℝ))).real
        {x | (∑ i : Fin n, x i) ≤ (n : ℝ) * a + d * ((k : ℝ) + u)} =
      (Measure.pi (fun _ : Fin n =>
        P Sᶜ • partitionNoise P Sᶜ a d +
          P S • shiftOneLaw (partitionNoise P S (a + d) d))).real
        {x | (∑ i : Fin n, x i) ≤ (k : ℝ) + u} := by
  rw [original_iid_closedProbability_commonNoise_phase P S hS a d hd n k u,
    iid_closedProbability_commonNoise]

/-- The staircase bound for the original iid marginal, with actual
partition-noise support and first moments supplied as analytic inputs. -/
theorem original_iid_closedDiscrepancy_le_staircase
    (P : ProbabilityMeasure ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (a d : ℝ) (hd : 0 < d) (n k : ℕ) (a₀ a₁ d₀ c R u : ℝ)
    (hkn : k ≤ n) (hc : 0 < c) (hinward : a₀ + a₁ ≤ d₀) (hgap : c ≤ 1 - d₀)
    (hwk : 0 < (binomialWeight n (P Sᶜ) (P S) k : ℝ)) (hR : 0 ≤ R)
    (hratio : ∀ j, k < j → j ≤ n →
      (binomialWeight n (P Sᶜ) (P S) j : ℝ) ≤
        R * (binomialWeight n (P Sᶜ) (P S) k : ℝ))
    (hInt₀ : Integrable (fun x : ℝ => x) (partitionNoise P Sᶜ a d))
    (hInt₁ : Integrable (fun x : ℝ => x) (partitionNoise P S (a + d) d))
    (hBound₀ : ∀ᵐ x ∂partitionNoise P Sᶜ a d, x ≤ a₀)
    (hBound₁ : ∀ᵐ x ∂partitionNoise P S (a + d) d, -a₁ ≤ x) :
    let ν₀ := partitionNoise P Sᶜ a d
    let ν₁ := partitionNoise P S (a + d) d
    let W := fun ω : Fin n → ℝ × ℝ =>
      commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)
    ((Measure.pi (fun _ : Fin n => (P : Measure ℝ))).real
        {x | (∑ i : Fin n, x i) ≤ (n : ℝ) * a + d * ((k : ℝ) + u)} -
      ∑ j ∈ Finset.range (k + 1), (binomialWeight n (P Sᶜ) (P S) j : ℝ)) /
        (binomialWeight n (P Sᶜ) (P S) k : ℝ) ≤
      ∫ ω, -(if 0 < W ω - u then (1 : ℝ) else 0) +
        incomingFloorReward c R (W ω - u) ∂pairedNoiseLaw ν₀ ν₁ n := by
  dsimp only
  rw [original_phase_eq_mixture P S hS a d hd n k u]
  exact iid_mixture_closedDiscrepancy_le_staircase
    (partitionNoise P Sᶜ a d) (partitionNoise P S (a + d) d)
    (P Sᶜ) (P S) n k a₀ a₁ d₀ c R u hkn hc hinward hgap hwk hR hratio
    hInt₀ hInt₁ hBound₀ hBound₁

/-- The quartic loss bounds the actual original iid CDF discrepancy. Centering
and support are hypotheses on the constructed partition noises, not arbitrary
moment variables. Their independence and all moment estimates are derived. -/
theorem original_iid_closedDiscrepancy_le_quarticLoss
    (P : ProbabilityMeasure ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (a d : ℝ) (hd : 0 < d) (n k : ℕ)
    (a₀ a₁ d₀ c R A aLow aHigh u r : ℝ) (f : ℝ → ℝ)
    (hkn : k ≤ n) (hc : 0 < c) (hinward : a₀ + a₁ ≤ d₀) (hgap : c ≤ 1 - d₀)
    (hwk : 0 < (binomialWeight n (P Sᶜ) (P S) k : ℝ)) (hR : 0 ≤ R)
    (hratio : ∀ j, k < j → j ≤ n →
      (binomialWeight n (P Sᶜ) (P S) j : ℝ) ≤
        R * (binomialWeight n (P Sᶜ) (P S) k : ℝ))
    (hBound₀ : ∀ᵐ x ∂partitionNoise P Sᶜ a d, x ≤ a₀)
    (hBound₁ : ∀ᵐ x ∂partitionNoise P S (a + d) d, -a₁ ≤ x)
    (hMean₀ : (∫ x : ℝ, x ∂partitionNoise P Sᶜ a d) = 0)
    (hMean₁ : (∫ x : ℝ, x ∂partitionNoise P S (a + d) d) = 0)
    (hA : 0 ≤ A)
    (hAbs₀ : ∀ᵐ x ∂partitionNoise P Sᶜ a d, |x| ≤ A)
    (hAbs₁ : ∀ᵐ x ∂partitionNoise P S (a + d) d, |x| ≤ A)
    (hLow : 0 < aLow) (hHigh : 0 < aHigh)
    (hr : 0 ≤ r) (hu : u ∈ Set.Icc (-r) r)
    (hf : ContinuousOn f (Set.Icc (-r) r))
    (hdf : DifferentiableOn ℝ f (Set.Ioo (-r) r))
    (hderiv : ∀ x ∈ Set.Ioo (-r) r, aLow ≤ deriv f x ∧ deriv f x ≤ aHigh)
    (hf0 : f 0 = 0) :
    let ν₀ := partitionNoise P Sᶜ a d
    let ν₁ := partitionNoise P S (a + d) d
    let W := fun ω : Fin n → ℝ × ℝ =>
      commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)
    let t := ∫ ω, W ω ^ 2 ∂pairedNoiseLaw ν₀ ν₁ n
    ((Measure.pi (fun _ : Fin n => (P : Measure ℝ))).real
        {x | (∑ i : Fin n, x i) ≤ (n : ℝ) * a + d * ((k : ℝ) + u)} -
      ∑ j ∈ Finset.range (k + 1), (binomialWeight n (P Sᶜ) (P S) j : ℝ)) /
        (binomialWeight n (P Sᶜ) (P S) k : ℝ) ≤
      f u - quarticTailLoss (phaseSlope aLow aHigh u) c R A t u := by
  dsimp only
  rw [original_phase_eq_mixture P S hS a d hd n k u]
  exact iid_mixture_closedDiscrepancy_le_quarticLoss
    (partitionNoise P Sᶜ a d) (partitionNoise P S (a + d) d)
    (P Sᶜ) (P S) n k a₀ a₁ d₀ c R A aLow aHigh u r f
    hkn hc hinward hgap hwk hR hratio hBound₀ hBound₁ hMean₀ hMean₁ hA hAbs₀ hAbs₁
    hLow hHigh hr hu hf hdf hderiv hf0

end BerryEsseen.Mixture
