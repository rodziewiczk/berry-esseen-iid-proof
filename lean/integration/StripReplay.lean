module

public import integration.StripExclusions
import all integration.FixedIndexPass

/-! Assemble a sequence of conservation passes. A fresh copy of the
published rational state at each link lets the kernel check that link
in isolation. Equality at the join transfers the very same optimizer. -/

@[expose] public section
open BerryEsseen MeasureTheory Set Sharp.Fifteen Sharp.ConservationBudget
namespace Sharp.ClusterSide

variable {idx : StripIndex}

deriving instance DecidableEq for MomentCell
deriving instance DecidableEq for RefinementState

structure RefinementLink where
  pass : RefinementPass
  result : RefinementState

def RefinementLink.check (link : RefinementLink) (t : StripProblem idx) (v : RefinementState) : Bool :=
  link.pass.check t v && decide (link.pass.result t v = link.result)

theorem RefinementLink.sound {t : StripProblem idx} {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (problem : t.At H g) {v : RefinementState} (old : v.Contains g H) {link : RefinementLink}
    (h : link.check t v) : link.result.Contains g H := by
  obtain ⟨step,join⟩ := Bool.and_eq_true_iff.mp h
  exact of_decide_eq_true join ▸ RefinementPass.sound problem old step

def StripProblem.replay (t : StripProblem idx) (v : RefinementState) : List RefinementLink → RefinementState → Bool
  | [], terminal => decide (v = terminal)
  | link :: tail, terminal => link.check t v && t.replay link.result tail terminal

theorem StripProblem.At.replay_sound {t : StripProblem idx} {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (problem : t.At H g) {v terminal : RefinementState} (old : v.Contains g H) {links : List RefinementLink}
    (h : t.replay v links terminal) : terminal.Contains g H := by
  induction links generalizing v with
  | nil => exact of_decide_eq_true h ▸ old
  | cons link tail ih =>
    obtain ⟨ok,rest⟩ := Bool.and_eq_true_iff.mp h
    exact ih (RefinementLink.sound problem old ok) rest

/-- In the last acquisition the defect has already changed. The two
variance prices, inward allowance and rational support radii returned
here are exactly the inputs of the terminal counting triangle. -/
structure FinalGeometry {P : ProbabilityMeasure ℝ} (g : BoundedSupportGap P)
    (data : StripData) (a : Geometry) : Prop where
  original : data.Contains P
  penultimate : a.Contains g
  guard : data.roundGuard a
  rounded : RoundBounds data a g
  inward : negNormInward P (-g.left)+posNormInward P g.right ≤ (data.inward a:ℝ)
  escaped : 1-halfAbsMean P*(-g.left+g.right) ≤ (data.outerMass a:ℝ)

theorem StripProblem.At.finalGeometry {t : StripProblem idx} {P : ProbabilityMeasure ℝ} {H : ℝ}
    {g : BoundedSupportGap P} (problem : t.At H g) {v : RefinementState} (old : v.Contains g H)
    {ray : RefinementRadii} (radii : t.checkRadii v ray) {w : NineSteps}
    (checked : w.check (t.data v ray) (t.firstGeometry v ray)) :
    FinalGeometry g (t.data v ray) w.penultimate := by
  obtain ⟨cell,start⟩ := problem.opened old radii
  obtain ⟨round,inward,escaped⟩ := w.sound problem.first.law problem.gapLeft problem.gapRight cell start checked
  simp only [NineSteps.check,Bool.and_eq_true,decide_eq_true_eq] at checked
  have prior := (t.data v ray).trace_sound problem.first.law problem.gapLeft problem.gapRight cell start checked.1.1.2
  exact ⟨cell,prior,checked.1.2,round,inward,escaped⟩

theorem StripProblem.At.geometryExit {t : StripProblem idx} {P : ProbabilityMeasure ℝ} {H : ℝ}
    {g : BoundedSupportGap P} (problem : t.At H g) {v : RefinementState} (old : v.Contains g H)
    {ray : RefinementRadii} (radii : t.checkRadii v ray) {w : GeometryExit}
    (checked : w.check (t.data v ray) (t.firstGeometry v ray) v.moments.rho.lo v.moments.gamma.hi) : False := by
  obtain ⟨cell,start⟩ := problem.opened old radii
  exact w.impossible problem.first.law problem.gapLeft problem.gapRight cell start
    problem.interior.1 problem.interior.2 old.moments.1.1 old.moments.2.2.2 checked

theorem StripProblem.At.momentExit {t : StripProblem idx} {P : ProbabilityMeasure ℝ} {H : ℝ}
    {g : BoundedSupportGap P} (problem : t.At H g) {v : RefinementState} (old : v.Contains g H)
    {ray : RefinementRadii} (radii : t.checkRadii v ray) {w : NineSteps}
    (checked : w.check (t.data v ray) (t.firstGeometry v ray))
    (empty : ((t.data v ray).encloseMoments w.penultimate t.base t.seed v.moments.rho.hi
      (FixedIndex.absCeiling v.moments.beta)).feasible = false) : False := by
  have final := problem.finalGeometry old radii checked
  have moments := (t.data v ray).encloseMoments_sound problem.first.law problem.gapLeft problem.gapRight
    final.original final.penultimate final.guard problem.binary problem.hull problem.rhoPos.le
    old.moments.1.2 (FixedIndex.absCeiling_sound old.moments.2.1)
  simp [moments.possible] at empty

theorem StripProblem.At.budgetExit {t : StripProblem idx} {P : ProbabilityMeasure ℝ} {H : ℝ}
    {g : BoundedSupportGap P} (problem : t.At H g) {v : RefinementState} (old : v.Contains g H)
    {pass : RefinementPass} (checked : pass.check t v)
    (empty : pass.budget.defect < ((t.data v pass.radii).prices pass.steps.penultimate).base ∨
      pass.budget.plus < -pass.budget.minus) : False := by
  have new := RefinementPass.sound problem old checked
  simp only [RefinementPass.check,Bool.and_eq_true] at checked
  have final := problem.finalGeometry old checked.1.1.1 checked.1.1.2
  rcases empty with cost | threshold
  · exact (not_lt.mpr ((Rat.cast_le (K:=ℝ)).mp
      ((final.rounded.binary_le_defect final.guard).trans new.bounds.1))) cost
  · have valid : -(pass.budget.minus:ℝ) ≤ (pass.budget.plus:ℝ) := new.bounds.2.1.trans new.bounds.2.2
    exact (not_lt.mpr (by exact_mod_cast valid)) threshold

end Sharp.ClusterSide
