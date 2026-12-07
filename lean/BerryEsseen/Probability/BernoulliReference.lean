module

public import BerryEsseen.Probability.BernoulliSum
public import BerryEsseen.Probability.PositiveReduction

/-!
# The binomial reference score is an actual probability score

The reference uses the positive sign mass of the original standardized law.
Its measure, third moment, atom locations and closed/strict binomial CDFs
are all identified here. This connects the scalar reference used in the
target subtraction to a genuine iid Bernoulli law; it supplies no sharp
Bernoulli inequality or asymptotic lower limit.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BerryEsseen.Mixture

/-- The actual standardized Bernoulli measure with the original positive mass. -/
def bernoulliReferenceLaw (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P) :
    ProbabilityMeasure ℝ :=
  standardizedBernoulli (P (Set.Ioi 0) : ℝ) (by
    simpa only [ProbabilityMeasure.coeFn_def, Measure.real, ENNReal.toReal] using
      hP.real_positive_weight_mem_Ioo)

theorem bernoulliReferenceLaw_standardized (P : ProbabilityMeasure ℝ)
    (hP : StandardizedLaw P) : StandardizedLaw (bernoulliReferenceLaw P hP) :=
  standardizedBernoulli_standardized _ _

private theorem sign_compl_mass (P : ProbabilityMeasure ℝ) :
    (P (Set.Ioi 0)ᶜ : ℝ) = 1 - (P (Set.Ioi 0) : ℝ) := by
  have hw : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by
    exact_mod_cast partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
  linarith

/-- The count coefficient is precisely the reference law's binomial mass. -/
theorem signCountMass_eq_bernoulliSumMass (P : ProbabilityMeasure ℝ) (n k : ℕ) :
    signCountMass P n k = bernoulliSumMass (P (Set.Ioi 0) : ℝ) n k := by
  unfold signCountMass binomialWeight bernoulliSumMass
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, sign_compl_mass]

/-- The reference phase is the corresponding atom of the standardized sum. -/
theorem binaryPhaseThreshold_eq_bernoulliSumAtom (P : ProbabilityMeasure ℝ) (n k : ℕ) :
    binaryPhaseThreshold P n k = bernoulliSumAtom (P (Set.Ioi 0) : ℝ) n k := by
  simp only [binaryPhaseThreshold, bernoulliSumAtom, sign_compl_mass]

/-- Closed CDF at a reference atom includes the kth count. -/
theorem closedCDF_bernoulliReferenceLaw (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    closedCDF (normalizedSumLaw (bernoulliReferenceLaw P hP) n)
      (binaryPhaseThreshold P n k) = signCountCDF P n k := by
  rw [binaryPhaseThreshold_eq_bernoulliSumAtom]
  unfold bernoulliReferenceLaw
  rw [closedCDF_standardizedBernoulli_sum _ _ n hn k hk]
  simp only [signCountCDF, signCountMass_eq_bernoulliSumMass]

/-- The scalar reference score in the target identity is an actual signed
score of the constructed reference law, at exactly the same threshold. -/
theorem positiveCdfScore_bernoulliReferenceLaw (P : ProbabilityMeasure ℝ)
    (hP : StandardizedLaw P) (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    positiveCdfScore (bernoulliReferenceLaw P hP) n (binaryPhaseThreshold P n k) =
      binomialReferenceScore P n k := by
  unfold positiveCdfScore
  rw [closedCDF_bernoulliReferenceLaw P hP n k hn hk]
  have hr : thirdAbsoluteMoment (bernoulliReferenceLaw P hP) =
      rhoB (P (Set.Ioi 0) : ℝ) := thirdAbsoluteMoment_standardizedBernoulli _ _
  rw [hr]
  rfl

/-- The reference signed score belongs below the actual all-law optimal
constant. This does not bound that constant by the conjectured value. -/
theorem binomialReferenceScore_le_optimalConstant (P : ProbabilityMeasure ℝ)
    (hP : StandardizedLaw P) (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    binomialReferenceScore P n k ≤ optimalConstant n := by
  rw [← positiveCdfScore_bernoulliReferenceLaw P hP n k hn hk]
  exact (positiveCdfScore_le_normalizedScore _ (bernoulliReferenceLaw_standardized P hP) n _).trans
    (normalizedScore_le_optimalConstant (bernoulliReferenceLaw_standardized P hP) n)

end BerryEsseen.Mixture
