module

public import BerryEsseen.Analysis.FourierRemainderDefinitions
public import BerryEsseen.Probability.ContaminationEvent

/-! # The closed CDF of the actual raw-sum pushforward -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace BerryEsseen

/-- The pushforward raw-sum law has the original closed CDF, including atoms. -/
theorem rawSumLaw_real_Iic (P : ProbabilityMeasure ℝ) (m : ℕ) (t : ℝ) :
    (rawSumLaw P m).real (Set.Iic t) = rawSumCDF P m t := by
  rw [rawSumLaw, map_measureReal_apply (measurable_rawSum m) measurableSet_Iic]
  rfl

end BerryEsseen
