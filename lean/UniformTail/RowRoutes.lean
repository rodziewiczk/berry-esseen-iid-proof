module

public import UniformTail.SurvivingBranch

/-! A projected row can cross several raw-threshold windows. The cover
uses closed endpoints, and each eligible hull takes the same attaining
law together with its bound on n times the defect. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.ConservationBudget Sharp.ClusterSide Sharp.Fifteen Sharp.FixedIndex Sharp.IidCounts
namespace Sharp.UniformTail

def hullWindow (t : StripProblem index19) := budgetThreshold t.seed.bounds

def routesRow (p : RationalRange) (a : ProjectedCell) (branches : List (StripProblem index19)) : Bool :=
  branches.all (fun t => decide (t.p = p) && hullWindowCheck t.seed p (hullWindow t) a) &&
    coversRange hullWindow (budgetThreshold a.row.bounds).lo (budgetThreshold a.row.bounds).hi branches

theorem routed_member {strip : RationalRange} {a : ProjectedCell} {branches : List (StripProblem index19)}
    (cover : routesRow strip a branches) {n : ℕ} {P : ProbabilityMeasure ℝ} {H : ℝ} (law : StandardizedLaw P)
    (row : a.Contains P H) (scaled : (n:ℝ)*supportGapDefect P ≤ 19*(a.row.bounds.defect:ℝ))
    (mass : strip.Contains ((P:Measure ℝ).real (Ioi 0))) :
    ∃ t ∈ branches, t.p.Contains ((P:Measure ℝ).real (Ioi 0)) ∧ t.seed.Contains P H ∧
      (n:ℝ)*supportGapDefect P ≤ 19*(t.seed.bounds.defect:ℝ) := by
  obtain ⟨eligible,intervals⟩ := Bool.and_eq_true_iff.mp cover
  have within : (budgetThreshold a.row.bounds).Contains H :=
    ⟨by simpa only [budgetThreshold,Rat.cast_neg] using row.2.budget.2.1,row.2.budget.2.2⟩
  obtain ⟨t,member,cut⟩ := coversRange_sound hullWindow intervals within
  obtain ⟨same,hull⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp eligible t member)
  obtain ⟨physical,charged⟩ := hull_window (N:=19) law row scaled mass cut hull
  exact ⟨t,member,of_decide_eq_true same ▸ mass,physical,charged⟩

theorem exclude_routed_row {strip : RationalRange} {a : ProjectedCell} {branches : List (StripProblem index19)}
    (cover : routesRow strip a branches) (exclude : ∀ t ∈ branches, NoisyHullExcluded t)
    {n : ℕ} (hn : 19 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (row : a.Contains P H) (scaled : (n:ℝ)*supportGapDefect P ≤ 19*(a.row.bounds.defect:ℝ))
    (mass : strip.Contains ((P:Measure ℝ).real (Ioi 0)))
    (noisy : 0 < lowerAmountAt n P+upperAmountAt n P) : False := by
  obtain ⟨t,member,same,hull,account⟩ := routed_member cover f.law row scaled mass
  exact exclude t member hn f previous bad same hull account noisy

end Sharp.UniformTail
#print axioms Sharp.UniformTail.exclude_routed_row
