module

public import integration.ClusterAllowances

/-! A trace stores the rational intermediate states. Each link rechecks
the update on its own input, so copying a state from a different strip
cannot justify a different final geometry. -/

@[expose] public section
open BerryEsseen MeasureTheory
namespace Sharp.ClusterSide

/-- Check all links up to the state on which the ninth prices are based. -/
def StripData.trace (s : StripData) (z : Geometry) : List Geometry → Geometry → Bool
  | [], last => decide (z = last)
  | a :: rest, last => s.roundGuard z && decide (s.next z = a) && s.trace a rest last

theorem StripData.trace_sound {s : StripData} {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {g : BoundedSupportGap P} (hl : g.left < 0) (hr : 0 < g.right) (data : s.Contains P)
    {z : Geometry} (start : z.Contains g) {steps : List Geometry} {last : Geometry}
    (trace : s.trace z steps last) : last.Contains g := by
  induction steps generalizing z with
  | nil =>
    simp only [StripData.trace,decide_eq_true_eq] at trace
    exact trace ▸ start
  | cons a rest ih =>
    simp only [StripData.trace,Bool.and_eq_true,decide_eq_true_eq] at trace
    have atNext := (s.round_sound law hl hr data start trace.1.1).next
    exact ih (trace.1.2 ▸ atNext) trace.2

structure NineSteps where
  intermediate : List Geometry
  penultimate : Geometry

def NineSteps.check (w : NineSteps) (s : StripData) (z : Geometry) : Bool :=
  let a := w.penultimate
  decide (w.intermediate.length = 8) && s.trace z w.intermediate a &&
    s.roundGuard a && decide ((s.next a).theta < 1 ∧ 0 < s.jointPrice a)

theorem NineSteps.sound (w : NineSteps) {s : StripData} {z : Geometry} {P : ProbabilityMeasure ℝ}
    (law : StandardizedLaw P) {g : BoundedSupportGap P} (hl : g.left < 0) (hr : 0 < g.right)
    (data : s.Contains P) (prior : z.Contains g) (checks : w.check s z) :
    let a := w.penultimate
    RoundBounds s a g ∧
      negNormInward P (-g.left)+posNormInward P g.right ≤ (s.inward a:ℝ) ∧
      1-halfAbsMean P*(-g.left+g.right) ≤ (s.outerMass a:ℝ) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at checks
  obtain ⟨⟨⟨_,tr⟩,guard⟩,cap,joint⟩ := checks
  have beforeLast := s.trace_sound law hl hr data prior tr
  exact ⟨s.round_sound law hl hr data beforeLast guard,s.allowances law hl hr data beforeLast guard cap joint⟩

end Sharp.ClusterSide
