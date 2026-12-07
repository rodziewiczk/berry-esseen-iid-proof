module

public import integration.NineClusterSteps
public import integration.FixedIndexRadii
public import integration.StripConservation
import all integration.FixedIndexPass

/-! A refinement pass changes the bounds, while keeping the attaining
law, its central support gap and its raw attaining threshold fixed.
The branch which tests the geometry a second time uses the new defect.
The next Fourier pass starts from the geometry of the first acquisition,
as in the manuscript checker. -/

@[expose] public section
open BerryEsseen MeasureTheory Set Sharp.Fifteen Sharp.ConservationBudget
namespace Sharp.ClusterSide

structure StripProblem (idx : StripIndex := index15) where
  p : RationalRange
  seed : StripHull
  base : MomentKind → RationalRange

variable {idx : StripIndex}

structure StripProblem.At (t : StripProblem idx) {P : ProbabilityMeasure ℝ} (H : ℝ)
    (g : BoundedSupportGap P) : Prop where
  first : FixedIndex.FirstViolation idx.n P H
  upper : optimalConstant idx.n ≤ (idx.cap:ℝ)
  failure : esseenConstant < optimalConstant idx.n
  gapLeft : g.left < 0
  gapRight : 0 < g.right
  mass : t.p.Contains ((P:Measure ℝ).real (Ioi 0))
  interior : 0 < t.p.lo ∧ t.p.hi < 1
  hull : t.seed.Contains P H
  rhoPos : 0 < t.seed.moments.rho.lo
  binary : ∀ k : MomentKind, k.valid t.p (t.base k)
  score : ∀ {l : ℚ}, 0 < l → (l:ℝ) ≤ thirdAbsoluteMoment P → optimalConstant idx.n ≤ (idx.ceiling l:ℝ)

structure RefinementState where
  geometry : Geometry
  moments : MomentCell
  bounds : Bounds
  leftRadius : ℚ
  rightRadius : ℚ

structure RefinementState.Contains (v : RefinementState) {P : ProbabilityMeasure ℝ}
    (g : BoundedSupportGap P) (H : ℝ) : Prop where
  geometry : v.geometry.Contains g
  moments : v.moments.Contains P
  bounds : v.bounds.Contains (supportGapDefect P) H
  radii : SignRadii P v.leftRadius v.rightRadius

def StripProblem.start (t : StripProblem idx) : RefinementState :=
  let seed := t.seed
  ⟨⟨seed.gap.left,seed.gap.right,seed.theta⟩,seed.moments,seed.bounds,13/3,13/3⟩

theorem StripProblem.start_sound {t : StripProblem idx} {P : ProbabilityMeasure ℝ} {H : ℝ}
    (law : StandardizedLaw P) (hull : t.seed.Contains P H) (radii : SignRadii P (13/3) (13/3)) :
    ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧ t.start.Contains g H := by
  obtain ⟨g,hl,hr,left,right⟩ := hull.central_gap law
  exact ⟨g,hl,hr,⟨⟨left,right,hull.theta⟩,hull.moments,hull.budget,radii⟩⟩

/-- Use the current geometry to shorten the two support rays, then open
the gap for the new radii before the nine variance updates. -/
structure RefinementRadii where
  left : ℚ
  right : ℚ

def StripProblem.data (t : StripProblem idx) (v : RefinementState) (ray : RefinementRadii) : StripData :=
  ⟨t.p,t.seed.mean,v.bounds.defect,ray.left,ray.right⟩

def StripProblem.firstGeometry (t : StripProblem idx) (v : RefinementState) (ray : RefinementRadii) : Geometry :=
  (t.data v ray).openGap v.geometry v.moments.rho.lo v.moments.gamma.hi t.seed.moments.beta

def StripProblem.checkRadii (t : StripProblem idx) (v : RefinementState) (ray : RefinementRadii) : Bool :=
  let beta := signedBand t.p t.seed.moments.beta v.geometry.theta
  let H := max v.bounds.minus v.bounds.plus
  decide (v.geometry.theta ≤ 1) &&
    FixedIndex.keepRadius idx.ray idx.cap false v.moments.rho.hi (-beta.lo) H v.leftRadius ray.left &&
    FixedIndex.keepRadius idx.ray idx.cap true v.moments.rho.hi beta.hi H v.rightRadius ray.right

theorem StripProblem.At.opened {t : StripProblem idx} {P : ProbabilityMeasure ℝ} {H : ℝ}
    {g : BoundedSupportGap P} (problem : t.At H g) {v : RefinementState} (old : v.Contains g H)
    {ray : RefinementRadii} (h : t.checkRadii v ray) :
    (t.data v ray).Contains P ∧ (t.firstGeometry v ray).Contains g := by
  simp only [checkRadii,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨cap,neg⟩,pos⟩ := h
  have f := problem.first
  have beta := signedBand_sound f.law problem.mass problem.hull.moments.2.1 old.geometry.variance cap
  have rays := f.refine_support idx.valid problem.upper problem.failure old.radii (v.bounds.abs_le old.bounds)
    old.moments.1.2 beta neg pos
  have data : (t.data v ray).Contains P := ⟨problem.mass,problem.hull.mean,old.bounds.1,rays⟩
  exact ⟨data,(t.data v ray).openGap_sound f.law problem.gapLeft problem.gapRight data old.geometry
    problem.interior.1 problem.interior.2 cap old.moments.1.1 old.moments.2.2.2 problem.hull.moments.2.1⟩

structure RefinementPass where
  radii : RefinementRadii
  steps : NineSteps
  budget : Bounds

def StripProblem.enclosed (t : StripProblem idx) (v : RefinementState) (pass : RefinementPass) : StripMomentBounds :=
  (t.data v pass.radii).encloseMoments pass.steps.penultimate t.base t.seed v.moments.rho.hi (FixedIndex.absCeiling v.moments.beta)

def RefinementPass.result (pass : RefinementPass) (t : StripProblem idx) (v : RefinementState) : RefinementState :=
  let data := t.data v pass.radii
  ⟨data.next pass.steps.penultimate,(t.enclosed v pass).moments,pass.budget,pass.radii.left,pass.radii.right⟩

def RefinementPass.check (pass : RefinementPass) (t : StripProblem idx) (v : RefinementState) : Bool :=
  let data := t.data v pass.radii
  let a := pass.steps.penultimate
  let b := t.enclosed v pass
  t.checkRadii v pass.radii && pass.steps.check data (t.firstGeometry v pass.radii) &&
    data.fourierGuard a b && data.checkConservation a b v.bounds pass.budget idx

theorem RefinementPass.sound {t : StripProblem idx} {P : ProbabilityMeasure ℝ} {H : ℝ}
    {g : BoundedSupportGap P} (problem : t.At H g) {v : RefinementState} (old : v.Contains g H)
    {pass : RefinementPass} (verified : pass.check t v) : (pass.result t v).Contains g H := by
  let data := t.data v pass.radii
  let a := pass.steps.penultimate
  let b := t.enclosed v pass
  have f := problem.first
  simp only [check,Bool.and_eq_true] at verified
  obtain ⟨⟨⟨rays,steps⟩,fourier⟩,corners⟩ := verified
  obtain ⟨cell,start⟩ := problem.opened old rays
  obtain ⟨next,_,escape⟩ := pass.steps.sound f.law problem.gapLeft problem.gapRight cell start steps
  simp only [NineSteps.check,Bool.and_eq_true,decide_eq_true_eq] at steps
  have prior := data.trace_sound f.law problem.gapLeft problem.gapRight cell start steps.1.1.2
  have guard : data.roundGuard a := steps.1.2
  have moments : b.Contains P := data.encloseMoments_sound f.law problem.gapLeft problem.gapRight cell
    prior guard problem.binary problem.hull problem.rhoPos.le old.moments.1.2 (FixedIndex.absCeiling_sound old.moments.2.1)
  have pos : 0 < b.moments.rho.lo := problem.rhoPos.trans_le (le_max_right _ _)
  have bounds := data.conservation_sound (i:=idx) f problem.failure problem.gapLeft problem.gapRight cell prior guard
    moments escape fourier old.bounds pos.le (problem.score pos moments.moments.1.1) corners
  exact ⟨next.next,moments.moments,bounds,cell.radii⟩

end Sharp.ClusterSide
