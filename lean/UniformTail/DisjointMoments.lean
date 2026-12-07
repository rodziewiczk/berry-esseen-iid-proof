module

public import UniformTail.SurvivingBranch
import all integration.FixedIndexPass

/-! If the final cluster moment interval is disjoint from the initial
moment bounds, the same law would have to belong to an empty interval.
This exclusion applies also when both conditional variances vanish. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.ConservationBudget Sharp.ClusterSide Sharp.FixedIndex
namespace Sharp.UniformTail

def HullExcluded (t : StripProblem index19) : Prop :=
  ∀ {n : ℕ} (_ : 19 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ}, FirstViolation n P H →
    optimalConstant (n-1) ≤ esseenConstant → esseenConstant < optimalConstant n →
    t.p.Contains ((P:Measure ℝ).real (Ioi 0)) → t.seed.Contains P H →
    (n:ℝ)*supportGapDefect P ≤ 19*(t.seed.bounds.defect:ℝ) → False

theorem excluded_by_moments {t : StripProblem index19} {history : List RefinementLink} {v : RefinementState}
    {rays : RefinementRadii} {steps : NineSteps} (rho : t.seed.moments.rho.hi ≤ 7361/4000)
    (interior : 0 < t.p.lo ∧ t.p.hi < 1) (positive : 0 < t.seed.moments.rho.lo)
    (binary : ∀ k : MomentKind, k.valid t.p (t.base k))
    (updates : t.replay t.start history v) (prices : refinementGuards t t.start history)
    (radii : t.checkRadii v rays) (geometry : steps.check (t.data v rays) (t.firstGeometry v rays))
    (empty : ((t.data v rays).encloseMoments steps.penultimate t.base t.seed v.moments.rho.hi
      (absCeiling v.moments.beta)).feasible = false) : HullExcluded t := by
  intro n hn P H f previous bad mass hull account
  obtain ⟨g,env,start⟩ := enter19 hn f previous bad mass hull account rho interior positive binary
  have final := refinement_replay hn env start updates prices
  have acquired := uniform_final_geometry hn env final radii geometry
  have moments := (t.data v rays).encloseMoments_sound f.law env.gapLeft env.gapRight
    acquired.original acquired.penultimate acquired.guard binary hull positive.le
    final.1.moments.1.2 (absCeiling_sound final.1.moments.2.1)
  simp [moments.possible] at empty

end Sharp.UniformTail
#print axioms Sharp.UniformTail.excluded_by_moments
