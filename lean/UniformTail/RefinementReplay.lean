module

public import UniformTail.StripRefinement
public import integration.StripReplay

/-! A checked list of rational states is a single chain for one law and
one raw threshold. At a join, equality identifies all fields including
the defect allowance carried to the next pass. -/

@[expose] public section
open Real MeasureTheory BerryEsseen Sharp.ConservationBudget Sharp.ClusterSide
namespace Sharp.UniformTail

variable {idx : StripIndex} {t : StripProblem idx}

def refinementGuards (t : StripProblem idx) (v : RefinementState) : List RefinementLink → Bool
  | [] => true
  | link::rest => refinementPrices t v link.pass && refinementGuards t link.result rest

theorem refinement_replay {n : ℕ} (hn : idx.n ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (problem : UniformStrip t n H g) {v final : RefinementState} (initial : RefinementAt idx.n n v g H)
    {links : List RefinementLink} (regular : t.replay v links final) (uniform : refinementGuards t v links) :
    RefinementAt idx.n n final g H := by
  induction links generalizing v with
  | nil => exact of_decide_eq_true regular ▸ initial
  | cons link tail ih =>
    obtain ⟨step,rest⟩ := Bool.and_eq_true_iff.mp regular
    obtain ⟨pass,join⟩ := Bool.and_eq_true_iff.mp step
    obtain ⟨prices,next⟩ := Bool.and_eq_true_iff.mp uniform
    exact ih (of_decide_eq_true join ▸ refine_at_floor hn problem initial pass prices) rest next

theorem uniform_final_geometry {n : ℕ} (hn : idx.n ≤ n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P} (problem : UniformStrip t n H g)
    {v : RefinementState} (old : RefinementAt idx.n n v g H) {ray : RefinementRadii}
    (radii : t.checkRadii v ray) {w : NineSteps} (checked : w.check (t.data v ray) (t.firstGeometry v ray)) :
    FinalGeometry g (t.data v ray) w.penultimate := by
  obtain ⟨cell,start⟩ := problem.opened hn old.1 radii
  obtain ⟨round,inward,escaped⟩ := w.sound problem.first.law problem.gapLeft problem.gapRight cell start checked
  simp only [NineSteps.check,Bool.and_eq_true,decide_eq_true_eq] at checked
  have prior := (t.data v ray).trace_sound problem.first.law problem.gapLeft problem.gapRight cell start checked.1.1.2
  exact ⟨cell,prior,checked.1.2,round,inward,escaped⟩

end Sharp.UniformTail
#print axioms Sharp.UniformTail.refinement_replay
