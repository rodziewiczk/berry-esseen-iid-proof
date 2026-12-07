module

public import UniformTail.FiniteMoment
public import UniformTail.RootCatalog
public import UniformTail.OuterMomentInterval
public import UniformTail.Predecessor
public import BerryEsseen.Certificates.CompactPrawitzCover
public import BerryEsseen.Probability.SmallRatioPrawitz

/-! A first violation at any index from nineteen on must have rho < 3/2.
At that moment size, both affine envelopes used to generate the original
projection data exceed the ordinary one-step smoothing ceiling. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.ConservationBudget Sharp.FixedIndex
namespace Sharp.UniformTail

private theorem high_score {n : ℕ} (hn : 40 ≤ n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (high : 37/20 ≤ thirdAbsoluteMoment P) : normalizedScore P n ≤ 4097/10000 := by
  rcases le_or_gt (normalizedThirdMoment P n) (1/100) with small | above
  · exact (law.normalizedScore_lt_409_div_1000_of_small_ratio hn high small).le.trans (by norm_num)
  rcases le_or_gt (normalizedThirdMoment P n) (4/3) with compact | large
  · exact (law.normalizedScore_le_uniformPrawitzCap hn high compact).trans
      (uniformPrawitzCap_le_on_compact _ ⟨above.le,compact⟩)
  · exact (law.normalizedScore_le_813_div_2000_of_large_ratio (by omega) large.le).trans (by norm_num)

theorem first_moment_lt {n : ℕ} (hn : 19 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ}
    (f : FirstViolation n P H) (previous : optimalConstant (n-1) ≤ esseenConstant)
    (bad : esseenConstant < optimalConstant n) : thirdAbsoluteMoment P < 3/2 := by
  by_cases a : n ≤ 19
  · linarith only [f.small_moment (by omega) a bad]
  by_cases b : n ≤ 39
  · exact finite_moment_lt (by omega) b f bad
  by_contra! lower
  rcases le_or_gt (37/20 : ℝ) (thirdAbsoluteMoment P) with high | upper
  · linarith only [high_score (n := n) (by omega) f.law high, f.score_le_normalized (by omega),bad,esseen_enclosure.1]
  · exact OuterMoment.excluded (by omega) f previous bad lower upper.le

/-- A first violator must survive the checked projection in its own mass strip. -/
theorem first_violation_placement (table : RootCatalog) {n : ℕ} (hn : 19 ≤ n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n) :
    ∃ (i : Fin 840) (a : ProjectedCell), a ∈ table.rows.filter (fun r => r.meets (probabilityStrip i)) ∧
      a.Contains P H ∧ (n:ℝ)*supportGapDefect P ≤ 19*(a.row.bounds.defect:ℝ) ∧
      (probabilityStrip i).Contains ((P:Measure ℝ).real (Ioi 0)) :=
  table.place hn f previous bad (first_moment_lt hn f previous bad)

end Sharp.UniformTail
#print axioms Sharp.UniformTail.first_moment_lt
#print axioms Sharp.UniformTail.first_violation_placement
