module

public import Sharp.CountCover

/-! The two conditional variances and the threshold belong to the same law.
The sample size scales both variance amounts before any count is fixed. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Sharp.IidCounts
namespace Sharp

def lowerAmountAt (n : ℕ) (P : ProbabilityMeasure ℝ) : ℝ :=
  n*(1-p P)*second (lowerNoise P (gap P))

def upperAmountAt (n : ℕ) (P : ProbabilityMeasure ℝ) : ℝ :=
  n*p P*second (upperNoise P (gap P))

structure CountDomain.Realizes (d : CountDomain) (n : ℕ) (P : ProbabilityMeasure ℝ) (H : ℝ) : Prop where
  mass : d.probability.Contains (p P)
  threshold : d.threshold.Contains H
  rho : (d.momentFloor:ℝ) ≤ thirdAbsoluteMoment P
  intercepts : 0 < d.lowerNoise ∧ 0 < d.upperNoise
  triangle : lowerAmountAt n P/(d.lowerNoise:ℝ)+upperAmountAt n P/(d.upperNoise:ℝ) ≤ 1
  total : n*(totalVariance P-p P*(1-p P)) ≤ (d.noise:ℝ)
  support : ∃ a₀ a₁ : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ a₀+a₁ ≤ 1-(d.separation:ℝ) ∧
    (∀ᵐ u ∂IidCounts.lowerNoise P (gap P), u ≤ a₀ ∧ |u| ≤ (d.outwardLeft:ℝ)) ∧
    (∀ᵐ u ∂IidCounts.upperNoise P (gap P), -a₁ ≤ u ∧ |u| ≤ (d.outwardRight:ℝ))

end Sharp
