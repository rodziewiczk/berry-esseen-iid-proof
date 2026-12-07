module

public import BerryEsseen.Probability.BinomialMixture
public import BerryEsseen.Probability.CommonNoiseCoupling
public import BerryEsseen.Analysis.CountQuarticComparison

/-!
# Count comparison for the actual iid two-component marginal

The finite product mixture identity is proved in `BinomialMixture`; it is
used here, not supplied as a premise. Coordinate properties are transported
to the concrete paired-noise product space before applying the count coupling.

The inequalities also hold for unnormalized nonnegative weights. When
`a + b = 1`, the common marginal is a probability measure and the left side
is the actual iid closed-CDF discrepancy from its binomial baseline. A
positive reference count weight is always explicit; the mixture identities
themselves also cover zero label weights.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace BerryEsseen.Mixture

/-- The actual product-marginal discrepancy is bounded by the reference
noise staircase. All array laws, first moments and support properties are
derived from the two component probability measures. -/
theorem iid_mixture_closedDiscrepancy_le_staircase
    (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (a b : ℝ≥0) (n k : ℕ) (a₀ a₁ d₀ c R u : ℝ)
    (hkn : k ≤ n) (hc : 0 < c) (hd : a₀ + a₁ ≤ d₀) (hgap : c ≤ 1 - d₀)
    (hwk : 0 < (binomialWeight n a b k : ℝ)) (hR : 0 ≤ R)
    (hratio : ∀ j, k < j → j ≤ n →
      (binomialWeight n a b j : ℝ) ≤ R * (binomialWeight n a b k : ℝ))
    (hInt₀ : Integrable (fun x : ℝ => x) ν₀)
    (hInt₁ : Integrable (fun x : ℝ => x) ν₁)
    (hBound₀ : ∀ᵐ x ∂ν₀, x ≤ a₀) (hBound₁ : ∀ᵐ x ∂ν₁, -a₁ ≤ x) :
    let W := fun ω : Fin n → ℝ × ℝ =>
      commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)
    ((Measure.pi (fun _ : Fin n => a • ν₀ + b • shiftOneLaw ν₁)).real
        {x | (∑ i : Fin n, x i) ≤ (k : ℝ) + u} -
      ∑ j ∈ Finset.range (k + 1), (binomialWeight n a b j : ℝ)) /
        (binomialWeight n a b k : ℝ) ≤
      ∫ ω, -(if 0 < W ω - u then (1 : ℝ) else 0) +
        incomingFloorReward c R (W ω - u) ∂pairedNoiseLaw ν₀ ν₁ n := by
  dsimp only
  rw [iid_closedProbability_commonNoise]
  exact commonNoise_weighted_closedProbability_sub_le_staircase
    (μ := pairedNoiseLaw ν₀ ν₁ n) n k (fun j => (binomialWeight n a b j : ℝ))
    (fun i ω => (ω i).1) (fun i ω => (ω i).2) a₀ a₁ d₀ c R u
    hkn hc hd hgap (fun _ _ => by positivity) hwk hR hratio
    (fun i => measurable_fst.comp (measurable_pi_apply i))
    (fun i => measurable_snd.comp (measurable_pi_apply i))
    (fun i => integrable_pairedNoiseLaw_fst ν₀ ν₁ n i hInt₀)
    (fun i => integrable_pairedNoiseLaw_snd ν₀ ν₁ n i hInt₁)
    (fun i => ae_pairedNoiseLaw_fst ν₀ ν₁ n i hBound₀)
    (fun i => ae_pairedNoiseLaw_snd ν₀ ν₁ n i hBound₁)

/-- For centered bounded component noises, the actual iid product discrepancy
obeys the quartic loss. Independence, integrability and third/fourth moments
of the selected sum are derived on the constructed paired product space.
The inward support and phase derivative bounds remain explicit hypotheses. -/
theorem iid_mixture_closedDiscrepancy_le_quarticLoss
    (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (a b : ℝ≥0) (n k : ℕ) (a₀ a₁ d₀ c R A aLow aHigh u r : ℝ) (f : ℝ → ℝ)
    (hkn : k ≤ n) (hc : 0 < c) (hd : a₀ + a₁ ≤ d₀) (hgap : c ≤ 1 - d₀)
    (hwk : 0 < (binomialWeight n a b k : ℝ)) (hR : 0 ≤ R)
    (hratio : ∀ j, k < j → j ≤ n →
      (binomialWeight n a b j : ℝ) ≤ R * (binomialWeight n a b k : ℝ))
    (hBound₀ : ∀ᵐ x ∂ν₀, x ≤ a₀) (hBound₁ : ∀ᵐ x ∂ν₁, -a₁ ≤ x)
    (hMean₀ : (∫ x : ℝ, x ∂ν₀) = 0) (hMean₁ : (∫ x : ℝ, x ∂ν₁) = 0)
    (hA : 0 ≤ A) (hAbs₀ : ∀ᵐ x ∂ν₀, |x| ≤ A) (hAbs₁ : ∀ᵐ x ∂ν₁, |x| ≤ A)
    (hLow : 0 < aLow) (hHigh : 0 < aHigh)
    (hr : 0 ≤ r) (hu : u ∈ Set.Icc (-r) r)
    (hf : ContinuousOn f (Set.Icc (-r) r))
    (hdf : DifferentiableOn ℝ f (Set.Ioo (-r) r))
    (hderiv : ∀ x ∈ Set.Ioo (-r) r, aLow ≤ deriv f x ∧ deriv f x ≤ aHigh)
    (hf0 : f 0 = 0) :
    let W := fun ω : Fin n → ℝ × ℝ =>
      commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)
    let t := ∫ ω, W ω ^ 2 ∂pairedNoiseLaw ν₀ ν₁ n
    ((Measure.pi (fun _ : Fin n => a • ν₀ + b • shiftOneLaw ν₁)).real
        {x | (∑ i : Fin n, x i) ≤ (k : ℝ) + u} -
      ∑ j ∈ Finset.range (k + 1), (binomialWeight n a b j : ℝ)) /
        (binomialWeight n a b k : ℝ) ≤
      f u - quarticTailLoss (phaseSlope aLow aHigh u) c R A t u := by
  let U (i : Fin n) (ω : Fin n → ℝ × ℝ) := if i.val < k then (ω i).2 else (ω i).1
  let Z (j : ℕ) (ω : Fin n → ℝ × ℝ) :=
    commonCountPosition n j (fun i => (ω i).1) (fun i => (ω i).2)
  have hMeas : ∀ i, Measurable (U i) := by
    intro i
    dsimp only [U]
    split <;> fun_prop
  have hInd : iIndepFun U (pairedNoiseLaw ν₀ ν₁ n) :=
    independent_selectedNoise (pairedNoiseLaw_independent ν₀ ν₁ n) k
  have hM₀ (i : Fin n) :
      (∫ ω : Fin n → ℝ × ℝ, (ω i).1 ∂pairedNoiseLaw ν₀ ν₁ n) = 0 := by
    have hp := pairedNoiseLaw_fst_preserving ν₀ ν₁ n i
    have hi := integral_map (f := fun x : ℝ => x) hp.aemeasurable (by fun_prop)
    rw [hp.map_eq] at hi
    exact hi.symm.trans hMean₀
  have hM₁ (i : Fin n) :
      (∫ ω : Fin n → ℝ × ℝ, (ω i).2 ∂pairedNoiseLaw ν₀ ν₁ n) = 0 := by
    have hp := pairedNoiseLaw_snd_preserving ν₀ ν₁ n i
    have hi := integral_map (f := fun x : ℝ => x) hp.aemeasurable (by fun_prop)
    rw [hp.map_eq] at hi
    exact hi.symm.trans hMean₁
  have hMean : ∀ i, (∫ ω, U i ω ∂pairedNoiseLaw ν₀ ν₁ n) = 0 := by
    intro i
    dsimp only [U]
    split
    · exact hM₁ i
    · exact hM₀ i
  have hAbs : ∀ i, ∀ᵐ ω ∂pairedNoiseLaw ν₀ ν₁ n, |U i ω| ≤ A := by
    intro i
    dsimp only [U]
    split
    · exact ae_pairedNoiseLaw_snd ν₀ ν₁ n i hAbs₁
    · exact ae_pairedNoiseLaw_fst ν₀ ν₁ n i hAbs₀
  have hZm : ∀ j, Measurable (Z j) := fun j =>
    measurable_commonCountPosition
      (fun i => measurable_fst.comp (measurable_pi_apply i))
      (fun i => measurable_snd.comp (measurable_pi_apply i)) j
  have hRef : ∀ ω, Z k ω = (∑ i ∈ Finset.univ, U i ω) + (k : ℝ) := by
    intro ω
    exact add_comm _ _
  have hb₀ : ∀ᵐ ω ∂pairedNoiseLaw ν₀ ν₁ n, ∀ i : Fin n, (ω i).1 ≤ a₀ :=
    ae_all_iff.mpr (fun i => ae_pairedNoiseLaw_fst ν₀ ν₁ n i hBound₀)
  have hb₁ : ∀ᵐ ω ∂pairedNoiseLaw ν₀ ν₁ n, ∀ i : Fin n, -a₁ ≤ (ω i).2 :=
    ae_all_iff.mpr (fun i => ae_pairedNoiseLaw_snd ν₀ ν₁ n i hBound₁)
  have hs : ∀ᵐ ω ∂pairedNoiseLaw ν₀ ν₁ n,
      ∀ j, j < n → c ≤ Z (j + 1) ω - Z j ω := by
    filter_upwards [hb₀, hb₁] with ω hω₀ hω₁
    exact commonCountPosition_gap n (fun i => (ω i).1) (fun i => (ω i).2)
      hω₀ hω₁ hd hgap
  have hi := weighted_boundedNoise_closedProbability_sub_le U Finset.univ
    hInd hMeas hMean hA hAbs n k (fun j => (binomialWeight n a b j : ℝ)) Z
    (k : ℝ) c R aLow aHigh u r f hkn hc (fun _ _ => by positivity) hwk hR hLow hHigh
    hratio hZm hRef hs hr hu hf hdf hderiv hf0
  dsimp only
  rw [iid_closedProbability_commonNoise]
  exact hi

end BerryEsseen.Mixture
