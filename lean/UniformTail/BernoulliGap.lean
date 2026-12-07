module

public import BerryEsseen.Probability.BernoulliReference
public import Sharp.ThirdMomentPrice

/-! The reference in the comparison is an actual standardized Bernoulli
law, evaluated at its kth atom. Consequently its signed score is at most
the same unrestricted optimum at sample size n. -/

@[expose] public section
noncomputable section
open Real MeasureTheory BerryEsseen Sharp.IidCounts
namespace Sharp.UniformTail

theorem bernoulli_reference_identity (P : ProbabilityMeasure ℝ) (n k : ℕ) :
    let v := p P*(1-p P)
    let d := (k:ℝ)-(n:ℝ)*p P
    let F := ∑ j ∈ Finset.range (k+1), binomialMass n j (p P)
    Mixture.binomialReferenceScore P n k =
      Real.sqrt n/bernoulliMoment v*(F-gaussianCDF (d/Real.sqrt ((n:ℝ)*v))) := by
  intro v d F
  unfold Mixture.binomialReferenceScore
  rw [Mixture.binaryPhaseThreshold_eq_bernoulliSumAtom]
  simp only [Mixture.signCountCDF,Mixture.signCountMass_eq_bernoulliSumMass]
  simp only [F,d,v,p,bernoulliSumMass,bernoulliSumAtom,binomialMass,bernoulliMoment,rhoB,mul_assoc]

theorem bernoulli_gap {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    let v := p P*(1-p P)
    let d := (k:ℝ)-(n:ℝ)*p P
    let F := ∑ j ∈ Finset.range (k+1), binomialMass n j (p P)
    Real.sqrt n*(F-gaussianCDF (d/Real.sqrt ((n:ℝ)*v))) ≤ optimalConstant n*bernoulliMoment v := by
  intro v d F
  have bpos : 0 < bernoulliMoment v := by
    simpa only [bernoulliMoment,v,p,rhoB,mul_assoc] using Mixture.sign_rhoB_pos law
  have raw := Mixture.binomialReferenceScore_le_optimalConstant P law n k hn hk
  rw [bernoulli_reference_identity,div_mul_eq_mul_div] at raw
  exact (div_le_iff₀ bpos).mp raw

end Sharp.UniformTail
#print axioms Sharp.UniformTail.bernoulli_gap
