module

public import UniformTail.BinaryStrip
public import Sharp.FixedIndexContact
public import Sharp.EsseenConstant
public import UniformTail.BinaryRows.Complete

/-! For 19 through 50, integer binomial endpoint checks cover
every sign probability and every count. The price 0.4097 is strictly
below Esseen's constant throughout this finite comparison. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen BerryEsseen.BinaryGrid Sharp.FixedIndex Sharp.IidCounts
namespace Sharp.UniformTail

theorem quiet_finite_excluded {n : ℕ} (hn : 19 ≤ n) (hu : n ≤ 50) {P : ProbabilityMeasure ℝ} {H : ℝ}
    (f : FirstViolation n P H) (bad : esseenConstant < optimalConstant n)
    (quiet : lowerAmountAt n P + upperAmountAt n P ≤ 0) : False := by
  have npos : 0 < n := by omega
  have bound : normalizedScore P n ≤ 4097/10000 := by
    change (fun Q => normalizedScore Q n) P ≤ _
    rw [binary_of_nonpositive_noise npos f.law quiet]
    exact rowCheckAt_sound 4097 n npos (BinaryRows.checked n hn hu) _ _
  linarith only [f.score_le_normalized npos, bound, esseen_enclosure.1, bad]

end Sharp.UniformTail
#print axioms Sharp.UniformTail.quiet_finite_excluded
