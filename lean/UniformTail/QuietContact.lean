module

public import UniformTail.BinaryStrip
public import BerryEsseen.Probability.BinaryEndpointFirst
public import Sharp.FixedIndexContact
public import Sharp.EsseenConstant

/-! At zero conditional variance the marginal is Bernoulli. If it attains
the unrestricted optimum above Esseen's constant, its actual threshold is
an interior binomial jump. Varying the Bernoulli parameter at that jump
gives a stationary point. The parameter below is the original sign mass. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.FixedIndex Sharp.IidCounts
namespace Sharp.UniformTail

theorem quiet_contact {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} {H : ℝ}
    (f : FirstViolation n P H) (bad : esseenConstant < optimalConstant n)
    (quiet : lowerAmountAt n P + upperAmountAt n P ≤ 0) :
    let p : ℝ := P (Ioi 0)
    ∃ k : ℕ, 0 < k ∧ k < n ∧ H / Real.sqrt n = bernoulliSumAtom p n k ∧
      binaryRightScore p n k = optimalConstant n ∧
      binaryParameterSlope n k (k+1) 1 (optimalConstant n) p = 0 := by
  let p : ℝ := P (Ioi 0)
  have hp : p ∈ Ioo (0:ℝ) 1 := f.law.real_positive_weight_mem_Ioo
  have law : P = standardizedBernoulli p hp := binary_of_nonpositive_noise hn f.law quiet
  have attained : Mixture.positiveCdfScore P n (H / Real.sqrt n) = optimalConstant n := by
    unfold Mixture.positiveCdfScore
    rw [closedCDF_normalizedSumLaw_raw P n hn H]
    exact f.attains
  have at_jump := congrArg (fun Q => Mixture.positiveCdfScore Q n (H / Real.sqrt n)) law
  exact exists_interior_count_of_bernoulli_positive_max hp hn (at_jump.symm.trans attained)
    (by linarith only [esseen_enclosure.1,bad])

end Sharp.UniformTail
#print axioms Sharp.UniformTail.quiet_contact
