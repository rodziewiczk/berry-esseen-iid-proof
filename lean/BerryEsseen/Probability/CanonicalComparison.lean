module

public import BerryEsseen.Probability.OriginalLawComparison
public import BerryEsseen.Probability.SignPartition

/-!
# Canonically centered comparison for a standardized original law

The split is positive versus nonpositive, retaining any atom at zero in the
second part. The affine centers are the actual conditional means and the
scale is their positive difference. All of these choices are constructed
from the original marginal. Standardization proves positive label masses,
positive scale, integrability and centering of both component noises.

The remaining hypotheses concern inward and absolute support, incoming weight
ratios, and the phase function. They are the analytic acquisition obligations;
the theorem below does not claim that they hold for every standardized law.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace BerryEsseen.Mixture

/-- Conditional mean on the nonpositive half-line, including any atom at zero. -/
def signCenter (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x : ℝ, x ∂(partitionComponent P (Set.Ioi 0)ᶜ : Measure ℝ)

/-- Difference of the positive and nonpositive conditional means. -/
def signGap (P : ProbabilityMeasure ℝ) : ℝ :=
  (∫ x : ℝ, x ∂(partitionComponent P (Set.Ioi 0) : Measure ℝ)) - signCenter P

def negativeSignNoise (P : ProbabilityMeasure ℝ) : Measure ℝ :=
  partitionNoise P (Set.Ioi 0)ᶜ (signCenter P) (signGap P)

def positiveSignNoise (P : ProbabilityMeasure ℝ) : Measure ℝ :=
  partitionNoise P (Set.Ioi 0) (signCenter P + signGap P) (signGap P)

instance negativeSignNoise_isProbability (P : ProbabilityMeasure ℝ) :
    IsProbabilityMeasure (negativeSignNoise P) := by
  unfold negativeSignNoise
  infer_instance

instance positiveSignNoise_isProbability (P : ProbabilityMeasure ℝ) :
    IsProbabilityMeasure (positiveSignNoise P) := by
  unfold positiveSignNoise
  infer_instance

theorem signGap_pos {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    0 < signGap P := hP.sign_component_mean_gap_pos

/-- Both constructed noises have finite first moments, derived from the
original law's third absolute moment and positive label masses. -/
theorem signNoises_integrable {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    Integrable (fun x : ℝ => x) (negativeSignNoise P) ∧
      Integrable (fun x : ℝ => x) (positiveSignNoise P) := by
  obtain ⟨hp, hq⟩ := hP.sign_partition_masses_ne_zero
  exact ⟨partitionNoise_integrable P (Set.Ioi 0)ᶜ hq hP.integrable_id _ _,
    partitionNoise_integrable P (Set.Ioi 0) hp hP.integrable_id _ _⟩

/-- Centering is proved for the chosen conditional means, rather than
supplied as an assumption about arbitrary noise laws. -/
theorem signNoises_centered {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    (∫ x : ℝ, x ∂negativeSignNoise P) = 0 ∧
      (∫ x : ℝ, x ∂positiveSignNoise P) = 0 := by
  obtain ⟨hp, hq⟩ := hP.sign_partition_masses_ne_zero
  constructor
  · exact integral_partitionNoise_centered P (Set.Ioi 0)ᶜ hq hP.integrable_id _
  · unfold positiveSignNoise
    rw [integral_partitionNoise P (Set.Ioi 0) hp hP.integrable_id]
    have he : signCenter P + signGap P =
        ∫ x : ℝ, x ∂(partitionComponent P (Set.Ioi 0) : Measure ℝ) := by
      unfold signGap
      ring
    rw [he, sub_self, zero_div]

/-- Every legal reference count has a positive denominator for a standardized
law. This follows from its two positive sign masses. -/
theorem sign_binomialWeight_pos {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n k : ℕ) (hkn : k ≤ n) :
    0 < (binomialWeight n (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) k : ℝ) := by
  obtain ⟨hp, hq⟩ := hP.sign_partition_masses_ne_zero
  exact_mod_cast binomialWeight_pos n k (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) hkn
    (pos_iff_ne_zero.mpr hq) (pos_iff_ne_zero.mpr hp)

/-- The actual normalized iid CDF comparison with the canonical sign noises.
The finite product model, binomial weights, positive reference denominator,
centering, independence, and noise moments are all proved from their concrete
constructions. Support, incoming ratios and phase derivative bounds remain. -/
theorem standardized_closedCDF_sub_le_quarticLoss
    (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    (n k : ℕ) (hn : 0 < n) (hkn : k ≤ n)
    (a₀ a₁ d₀ c R A aLow aHigh u r : ℝ) (f : ℝ → ℝ)
    (hc : 0 < c) (hinward : a₀ + a₁ ≤ d₀) (hgap : c ≤ 1 - d₀) (hR : 0 ≤ R)
    (hratio : ∀ j, k < j → j ≤ n →
      (binomialWeight n (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ) ≤
        R * (binomialWeight n (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) k : ℝ))
    (hBound₀ : ∀ᵐ x ∂negativeSignNoise P, x ≤ a₀)
    (hBound₁ : ∀ᵐ x ∂positiveSignNoise P, -a₁ ≤ x)
    (hA : 0 ≤ A)
    (hAbs₀ : ∀ᵐ x ∂negativeSignNoise P, |x| ≤ A)
    (hAbs₁ : ∀ᵐ x ∂positiveSignNoise P, |x| ≤ A)
    (hLow : 0 < aLow) (hHigh : 0 < aHigh)
    (hr : 0 ≤ r) (hu : u ∈ Set.Icc (-r) r)
    (hf : ContinuousOn f (Set.Icc (-r) r))
    (hdf : DifferentiableOn ℝ f (Set.Ioo (-r) r))
    (hderiv : ∀ x ∈ Set.Ioo (-r) r, aLow ≤ deriv f x ∧ deriv f x ≤ aHigh)
    (hf0 : f 0 = 0) :
    let W := fun ω : Fin n → ℝ × ℝ =>
      commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)
    let t := ∫ ω, W ω ^ 2 ∂pairedNoiseLaw (negativeSignNoise P) (positiveSignNoise P) n
    (closedCDF (normalizedSumLaw P n)
        (((n : ℝ) * signCenter P + signGap P * ((k : ℝ) + u)) / Real.sqrt (n : ℝ)) -
      ∑ j ∈ Finset.range (k + 1),
        (binomialWeight n (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ)) /
        (binomialWeight n (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) k : ℝ) ≤
      f u - quarticTailLoss (phaseSlope aLow aHigh u) c R A t u := by
  dsimp only
  rw [closedCDF_normalizedSumLaw_raw P n hn]
  exact original_iid_closedDiscrepancy_le_quarticLoss P (Set.Ioi 0) measurableSet_Ioi
    (signCenter P) (signGap P) (signGap_pos hP) n k a₀ a₁ d₀ c R A aLow aHigh u r f
    hkn hc hinward hgap (sign_binomialWeight_pos hP n k hkn) hR hratio
    hBound₀ hBound₁ (signNoises_centered hP).1 (signNoises_centered hP).2
    hA hAbs₀ hAbs₁ hLow hHigh hr hu hf hdf hderiv hf0

end BerryEsseen.Mixture
