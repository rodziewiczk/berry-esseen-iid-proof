module

public import BerryEsseen.Analysis.GaussianCdfBounds
public import BerryEsseen.Probability.BernoulliSum
public import BerryEsseen.Probability.PositiveReduction

/-!
# A positive witness for every positive sample size

At the largest Bernoulli sum atom the closed CDF is one, whereas the
Gaussian CDF is strictly below one. This gives an actual positive score
and proves positivity of the fixed-index optimal constant. Positivity is
one prerequisite for the later ratio-attainment argument; no attainment
or sharp upper bound is proved here.
-/

@[expose] public section

noncomputable section

open MeasureTheory BerryEsseen.Mixture

namespace BerryEsseen

/-- Every nondegenerate Bernoulli law gives a positive closed score at its
largest sum atom. The sample-size hypothesis excludes the empty sum. -/
theorem positiveCdfScore_bernoulli_last_pos (p : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (hn : 0 < n) :
    0 < positiveCdfScore (standardizedBernoulli p hp) n (bernoulliSumAtom p n n) := by
  unfold positiveCdfScore
  rw [closedCDF_standardizedBernoulli_sum_last p hp n hn]
  exact mul_pos
    (div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
      (standardizedBernoulli_standardized p hp).thirdAbsoluteMoment_pos)
    (sub_pos.mpr (gaussianCDF_lt_one _))

/-- A concrete standardized law witnesses positivity of the actual optimal
constant. No maximizing law is assumed. -/
theorem optimalConstant_pos (n : ℕ) (hn : 0 < n) : 0 < optimalConstant n := by
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hP := standardizedBernoulli_standardized (1 / 2) hp
  exact (positiveCdfScore_bernoulli_last_pos (1 / 2) hp n hn).trans_le
    ((positiveCdfScore_le_normalizedScore _ hP n _).trans (normalizedScore_le_optimalConstant hP n))

end BerryEsseen
