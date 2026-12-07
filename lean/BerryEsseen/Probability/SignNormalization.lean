module

public import BerryEsseen.Probability.ConditionalVariance
public import BerryEsseen.Probability.CommonNoiseVariance
public import BerryEsseen.Analysis.VarianceNormalization

/-!
# Normalized sign coordinates for the original iid sum

The common marginal determines both the total variance `pq+s` and the
fixed-count variance `(n-k)s₀+k s₁`. These are distinct quantities. The former
fixes the original affine scale and Gaussian threshold; the latter is the
second moment used in the quartic loss.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BerryEsseen.Mixture

/-- The variance of the Bernoulli label plus its centered conditional noise. -/
def signTotalVariance (P : ProbabilityMeasure ℝ) : ℝ :=
  (P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ) + signNoiseBudget P

/-- The actual second moment of the noise selected at count `k`. -/
def signCountVariance (P : ProbabilityMeasure ℝ) (n k : ℕ) : ℝ :=
  (n-k : ℕ) * (∫ x : ℝ, x ^ 2 ∂negativeSignNoise P) +
    (k : ℝ) * (∫ x : ℝ, x ^ 2 ∂positiveSignNoise P)

/-- This is the manuscript's scale `ell = (pq+s)^(-1/2)`. -/
theorem signGap_eq_inv_sqrt {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    signGap P = (Real.sqrt (signTotalVariance P))⁻¹ :=
  scale_eq_inv_sqrt (signGap_pos hP) (signTotalVariance_pos hP)
    (signGap_sq_mul_variance hP)

/-- The original normalized iid threshold in the count and phase coordinates. -/
theorem sign_normalized_threshold {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (k u : ℝ) :
    ((n : ℝ) * signCenter P + signGap P * (k + u)) / Real.sqrt (n : ℝ) =
      (k - (n : ℝ) * (P (Set.Ioi 0) : ℝ) + u) /
        Real.sqrt ((n : ℝ) * signTotalVariance P) :=
  normalized_affine_threshold (signGap_pos hP) (signTotalVariance_pos hP)
    (signCenter_eq_neg_gap_mul_prob hP) (signGap_sq_mul_variance hP) n hn k u

/-- Fixed-count variance identified under the actual constructed product law.
It does not require bounded support. -/
theorem sign_commonNoise_second_moment {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n k : ℕ) (hk : k ≤ n) :
    (∫ ω, (commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)) ^ 2
      ∂pairedNoiseLaw (negativeSignNoise P) (positiveSignNoise P) n) =
      signCountVariance P n k :=
  commonNoiseSum_second_moment _ _ (signNoises_integrable_sq hP).1
    (signNoises_integrable_sq hP).2 (signNoises_centered hP).1
    (signNoises_centered hP).2 n k hk

/-- The deviation of a fixed-count variance from the common budget is the
count displacement times the difference of the two component variances. -/
theorem signCountVariance_eq_budget (P : ProbabilityMeasure ℝ) (n k : ℕ) (hk : k ≤ n) :
    signCountVariance P n k = (n : ℝ) * signNoiseBudget P +
      ((k : ℝ) - (n : ℝ) * (P (Set.Ioi 0) : ℝ)) *
        ((∫ x : ℝ, x ^ 2 ∂positiveSignNoise P) -
          (∫ x : ℝ, x ^ 2 ∂negativeSignNoise P)) := by
  have hw : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by
    exact_mod_cast partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
  have hq : (P (Set.Ioi 0)ᶜ : ℝ) = 1 - (P (Set.Ioi 0) : ℝ) := by linarith
  unfold signCountVariance signNoiseBudget
  rw [Nat.cast_sub hk, hq]
  ring

end BerryEsseen.Mixture
