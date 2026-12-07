module

public import BerryEsseen.Probability.GaussianComparison
public import BerryEsseen.Analysis.BernoulliRhoBounds

/-!
# The fixed-target score identity

The score is the signed positive closed-CDF score of the actual iid law.
The binomial reference is its explicit finite mass sum, evaluated at the
Bernoulli Gaussian scale. The target `T` is fixed throughout the subtraction;
it is not replaced by the hypothetical law's score in the moment correction.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BerryEsseen.Mixture

def signCountMass (P : ProbabilityMeasure ℝ) (n k : ℕ) : ℝ :=
  (binomialWeight n (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) k : ℝ)

def signCountCDF (P : ProbabilityMeasure ℝ) (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), signCountMass P n j

/-- The actual normalized threshold with the full common variance. -/
def signPhaseThreshold (P : ProbabilityMeasure ℝ) (n k : ℕ) (u : ℝ) : ℝ :=
  ((k : ℝ) - (n : ℝ) * (P (Set.Ioi 0) : ℝ) + u) /
    Real.sqrt ((n : ℝ) * signTotalVariance P)

/-- The reference threshold with Bernoulli variance `pq`, excluding noise. -/
def binaryPhaseThreshold (P : ProbabilityMeasure ℝ) (n k : ℕ) : ℝ :=
  ((k : ℝ) - (n : ℝ) * (P (Set.Ioi 0) : ℝ)) /
    Real.sqrt ((n : ℝ) * ((P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ)))

/-- Signed positive closed-CDF score. This is not the absolute-error supremum. -/
def positiveCdfScore (P : ProbabilityMeasure ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
    (closedCDF (normalizedSumLaw P n) x - gaussianCDF x)

/-- The explicit binomial reference score used in the manuscript subtraction. -/
def binomialReferenceScore (P : ProbabilityMeasure ℝ) (n k : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) / rhoB (P (Set.Ioi 0) : ℝ) *
    (signCountCDF P n k - gaussianCDF (binaryPhaseThreshold P n k))

theorem sign_rhoB_pos {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    0 < rhoB (P (Set.Ioi 0) : ℝ) := by
  apply rhoB_pos_of_mem_Ioo
  simpa only [ProbabilityMeasure.coeFn_def, Measure.real, ENNReal.toReal] using
    hP.real_positive_weight_mem_Ioo

/-- The exact manuscript target identity. The original Gaussian increment,
count discrepancy, and signed third-moment correction are all retained. -/
theorem fixed_target_score_identity (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    (n k : ℕ) (u T : ℝ) :
    thirdAbsoluteMoment P * (T - positiveCdfScore P n (signPhaseThreshold P n k u)) =
      rhoB (P (Set.Ioi 0) : ℝ) * (T - binomialReferenceScore P n k) +
      Real.sqrt (n : ℝ) * (gaussianCDF (signPhaseThreshold P n k u) -
        gaussianCDF (binaryPhaseThreshold P n k)) -
      Real.sqrt (n : ℝ) * (closedCDF (normalizedSumLaw P n) (signPhaseThreshold P n k u) -
        signCountCDF P n k) +
      T * (thirdAbsoluteMoment P - rhoB (P (Set.Ioi 0) : ℝ)) := by
  have hr : thirdAbsoluteMoment P ≠ 0 := ne_of_gt hP.thirdAbsoluteMoment_pos
  have hb : rhoB (P (Set.Ioi 0) : ℝ) ≠ 0 := ne_of_gt (sign_rhoB_pos hP)
  unfold positiveCdfScore binomialReferenceScore
  field_simp
  ring

/-- Convert a signed error estimate to a fixed-target margin, preserving both
the signed Gaussian variance correction and `T*(rho-rhoB)`. -/
theorem fixed_target_margin_of_gaussian_bound
    (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    (n k : ℕ) (u T loss : ℝ)
    (hbound : closedCDF (normalizedSumLaw P n) (signPhaseThreshold P n k u) -
        gaussianCDF (signPhaseThreshold P n k u) ≤
      signCountCDF P n k - gaussianCDF (signPhaseThreshold P n k 0) -
        signCountMass P n k * loss) :
    rhoB (P (Set.Ioi 0) : ℝ) * (T - binomialReferenceScore P n k) +
      Real.sqrt (n : ℝ) * (gaussianCDF (signPhaseThreshold P n k 0) -
        gaussianCDF (binaryPhaseThreshold P n k)) +
      Real.sqrt (n : ℝ) * signCountMass P n k * loss +
      T * (thirdAbsoluteMoment P - rhoB (P (Set.Ioi 0) : ℝ)) ≤
    thirdAbsoluteMoment P * (T - positiveCdfScore P n (signPhaseThreshold P n k u)) := by
  rw [fixed_target_score_identity P hP]
  have hm := mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg (n : ℝ))
  nlinarith only [hm]

/-- A nonnegative target margin implies the desired bound for this signed
score. It does not include the reflected branch or a law/threshold supremum. -/
theorem positiveCdfScore_le_of_margin_nonneg
    (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P) (n : ℕ) (x T : ℝ)
    (hmargin : 0 ≤ thirdAbsoluteMoment P * (T - positiveCdfScore P n x)) :
    positiveCdfScore P n x ≤ T := by
  have h := (mul_nonneg_iff_of_pos_left hP.thirdAbsoluteMoment_pos).mp hmargin
  linarith

end BerryEsseen.Mixture
