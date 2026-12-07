module

public import BerryEsseen.Probability.SignNormalization
public import BerryEsseen.Analysis.GaussianPhase

/-!
# Cancelling the Gaussian increment in the actual iid comparison

Both the scale and the phase here come from the original standardized law.
The phase regularity and derivative bounds are discharged by the Gaussian
density. The result still needs acquired support bounds and incoming count
ratios. Its coarse explicit slopes do not assert a positive quartic loss.

The baseline Gaussian uses the noisy variance `pq+s`. Replacing it with
the Bernoulli variance `pq` requires the additional variance correction;
the final identity below retains that correction exactly.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BerryEsseen.Mixture

/-- Algebraic cancellation after multiplying by a positive reference mass. -/
theorem gaussian_increment_cancel {F B G G₀ weight loss : ℝ}
    (hw : 0 < weight)
    (h : (F - B) / weight ≤ (G - G₀) / weight - loss) :
    F - G ≤ B - G₀ - weight * loss := by
  have hm := mul_le_mul_of_nonneg_right h hw.le
  rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hw),
    div_mul_cancel₀ _ (ne_of_gt hw)] at hm
  nlinarith

/-- The quartic comparison for the actual iid Gaussian CDF error. All phase
and variance-normalization inputs are derived; support and count ratios remain.
The theorem includes zero noise, all legal counts and both closed phase ends. -/
theorem standardized_gaussianError_le_quarticLoss
    (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    (n k : ℕ) (hn : 0 < n) (hk : k ≤ n)
    (a₀ a₁ d₀ c R A u r : ℝ)
    (hc : 0 < c) (hinward : a₀ + a₁ ≤ d₀) (hgap : c ≤ 1 - d₀) (hR : 0 ≤ R)
    (hratio : ∀ j, k < j → j ≤ n →
      (binomialWeight n (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ) ≤
        R * (binomialWeight n (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) k : ℝ))
    (hBound₀ : ∀ᵐ x ∂negativeSignNoise P, x ≤ a₀)
    (hBound₁ : ∀ᵐ x ∂positiveSignNoise P, -a₁ ≤ x)
    (hA : 0 ≤ A)
    (hAbs₀ : ∀ᵐ x ∂negativeSignNoise P, |x| ≤ A)
    (hAbs₁ : ∀ᵐ x ∂positiveSignNoise P, |x| ≤ A)
    (hr : 0 ≤ r) (hu : u ∈ Set.Icc (-r) r) :
    let δ := (k : ℝ) - (n : ℝ) * (P (Set.Ioi 0) : ℝ)
    let h := Real.sqrt ((n : ℝ) * signTotalVariance P)
    let weight := (binomialWeight n (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) k : ℝ)
    let a := phaseSlope (gaussianPhaseLower δ h weight r) (gaussianPhaseUpper h weight) u
    closedCDF (normalizedSumLaw P n) ((δ + u) / h) - gaussianCDF ((δ + u) / h) ≤
      (∑ j ∈ Finset.range (k + 1),
        (binomialWeight n (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ)) -
      gaussianCDF (δ / h) - weight * quarticTailLoss a c R A (signCountVariance P n k) u := by
  let δ := (k : ℝ) - (n : ℝ) * (P (Set.Ioi 0) : ℝ)
  let h := Real.sqrt ((n : ℝ) * signTotalVariance P)
  let weight := (binomialWeight n (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) k : ℝ)
  have hh : 0 < h := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) (signTotalVariance_pos hP))
  have hw : 0 < weight := sign_binomialWeight_pos hP n k hk
  have hb := standardized_closedCDF_sub_le_quarticLoss P hP n k hn hk
    a₀ a₁ d₀ c R A (gaussianPhaseLower δ h weight r) (gaussianPhaseUpper h weight)
    u r (gaussianPhase δ h weight) hc hinward hgap hR hratio hBound₀ hBound₁ hA hAbs₀ hAbs₁
    (gaussianPhaseLower_pos δ h weight r hh hw) (gaussianPhaseUpper_pos h weight hh hw)
    hr hu (continuous_gaussianPhase δ h weight).continuousOn
    (differentiable_gaussianPhase δ h weight).differentiableOn
    (fun x hx => deriv_gaussianPhase_bounds δ h weight r x hh hw ⟨hx.1.le, hx.2.le⟩)
    (gaussianPhase_zero δ h weight)
  dsimp only at hb ⊢
  rw [sign_normalized_threshold hP n hn, sign_commonNoise_second_moment hP n k hk] at hb
  exact gaussian_increment_cancel hw hb

/-- Exact variance correction when the baseline is rewritten using the
Bernoulli variance. It is retained with its sign, not silently discarded. -/
theorem gaussian_baseline_variance_correction (B δ n v w : ℝ) :
    B - gaussianCDF (δ / Real.sqrt (n * w)) =
      (B - gaussianCDF (δ / Real.sqrt (n * v))) +
      (gaussianCDF (δ / Real.sqrt (n * v)) - gaussianCDF (δ / Real.sqrt (n * w))) := by
  ring

end BerryEsseen.Mixture
