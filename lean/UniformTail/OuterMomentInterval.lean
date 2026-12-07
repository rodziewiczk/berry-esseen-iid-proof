module

public import UniformTail.OuterBand0
public import UniformTail.OuterBand1
public import UniformTail.OuterBand2
public import UniformTail.OuterBand3

/-! The four verified bands cover the whole closed interval [3/2,37/20]. -/

@[expose] public section
open Real MeasureTheory BerryEsseen Sharp.FixedIndex
namespace Sharp.UniformTail.OuterMoment

private def bands := [OuterBand0.band,OuterBand1.band,OuterBand2.band,OuterBand3.band]

private theorem covered : coversRange MomentCases.rho (3/2) (37/20) bands := by decide +kernel

theorem excluded {n : ℕ} (hn : 40 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (lower : 3/2 ≤ thirdAbsoluteMoment P) (upper : thirdAbsoluteMoment P ≤ 37/20) : False := by
  apply excludes_interval bands covered hn f previous bad
  simpa only [RationalRange.Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using And.intro lower upper

end Sharp.UniformTail.OuterMoment
#print axioms Sharp.UniformTail.OuterMoment.excluded
