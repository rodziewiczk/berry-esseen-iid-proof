module

public import UniformTail.DisjointMoments

/-! Two terminal tests complement the moment intersection. The inner gap
calculation can contradict a support endpoint or its defect budget. A full
conservation pass can also spend more defect than the law has, or leave
an empty interval for the raw threshold. Both tests retain the initial
optimizer throughout the replay. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.ConservationBudget Sharp.ClusterSide Sharp.FixedIndex
namespace Sharp.UniformTail

structure ReplayedHull (t : StripProblem index19) (history : List RefinementLink) (v : RefinementState) : Prop where
  rho : t.seed.moments.rho.hi ≤ 7361/4000
  interior : 0 < t.p.lo ∧ t.p.hi < 1
  positive : 0 < t.seed.moments.rho.lo
  binary : ∀ k : MomentKind, k.valid t.p (t.base k)
  updates : t.replay t.start history v
  prices : refinementGuards t t.start history

private theorem ReplayedHull.exclude {t : StripProblem index19} {history : List RefinementLink}
    {v : RefinementState} (ok : ReplayedHull t history v)
    (stop : ∀ {n : ℕ}, 19 ≤ n → ∀ {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P},
      UniformStrip t n H g → RefinementAt 19 n v g H → False) : HullExcluded t := by
  intro n hn P H f previous bad mass hull account
  obtain ⟨g,env,start⟩ := enter19 hn f previous bad mass hull account ok.rho ok.interior ok.positive ok.binary
  exact stop hn env (refinement_replay hn env start ok.updates ok.prices)

theorem ReplayedHull.geometry_exit {t : StripProblem index19} {history : List RefinementLink}
    {v : RefinementState} (ok : ReplayedHull t history v) {rays : RefinementRadii} {w : GeometryExit}
    (cut : t.checkRadii v rays)
    (halt : w.check (t.data v rays) (t.firstGeometry v rays) v.moments.rho.lo v.moments.gamma.hi) :
    HullExcluded t := by
  apply ok.exclude
  intro n hn P H g env old
  obtain ⟨data,start⟩ := env.opened hn old.1 cut
  exact w.impossible env.first.law env.gapLeft env.gapRight data start ok.interior.1 ok.interior.2
    old.1.moments.1.1 old.1.moments.2.2.2 halt

theorem ReplayedHull.budget_exit {t : StripProblem index19} {history : List RefinementLink}
    {v : RefinementState} (ok : ReplayedHull t history v) {pass : RefinementPass}
    (checked : pass.check t v) (prices : refinementPrices t v pass)
    (empty : pass.budget.defect < ((t.data v pass.radii).prices pass.steps.penultimate).base ∨
      pass.budget.plus < -pass.budget.minus) : HullExcluded t := by
  apply ok.exclude
  intro n hn P H g env old
  have result := refine_at_floor hn env old checked prices
  simp only [RefinementPass.check,Bool.and_eq_true] at checked
  have geom := uniform_final_geometry hn env old checked.1.1.1 checked.1.1.2
  rcases empty with spent | threshold
  · have paid := (geom.rounded.binary_le_defect geom.guard).trans result.1.bounds.1
    exact (not_lt.mpr ((Rat.cast_le (K:=ℝ)).mp paid)) spent
  · have ordered : -(pass.budget.minus:ℝ) ≤ (pass.budget.plus:ℝ) := result.1.bounds.2.1.trans result.1.bounds.2.2
    exact (not_lt.mpr (by exact_mod_cast ordered)) threshold

end Sharp.UniformTail
#print axioms Sharp.UniformTail.ReplayedHull.geometry_exit
#print axioms Sharp.UniformTail.ReplayedHull.budget_exit
