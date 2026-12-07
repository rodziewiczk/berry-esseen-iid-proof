module

public import UniformTail.StripPricing
public import UniformTail.RefinedRays
public import integration.StripIteration
import all integration.FixedIndexPass

/-! Each pass first cuts the signed supports, then sharpens the central
gap and the moments in nine variance updates. Conservation finally bounds
the actual threshold and n times the defect. The same gap and optimizer
are retained from one pass to the next. -/

@[expose] public section
open Real BerryEsseen MeasureTheory Set Sharp.Fifteen Sharp.ConservationBudget Sharp.ClusterSide
namespace Sharp.UniformTail

variable {idx : StripIndex}

structure UniformStrip (t : StripProblem idx) (n : ℕ) {P : ProbabilityMeasure ℝ} (H : ℝ)
    (g : BoundedSupportGap P) : Prop where
  first : FixedIndex.FirstViolation n P H
  upper : optimalConstant n ≤ (idx.cap:ℝ)
  failure : esseenConstant < optimalConstant n
  gapLeft : g.left < 0
  gapRight : 0 < g.right
  mass : t.p.Contains ((P:Measure ℝ).real (Ioi 0))
  interior : 0 < t.p.lo ∧ t.p.hi < 1
  hull : t.seed.Contains P H
  rhoPos : 0 < t.seed.moments.rho.lo
  binary : ∀ k : MomentKind, k.valid t.p (t.base k)
  score : ∀ {l : ℚ}, 0 < l → (l:ℝ) ≤ thirdAbsoluteMoment P → optimalConstant n ≤ (idx.ceiling l:ℝ)

theorem UniformStrip.opened {n : ℕ} (hn : idx.n ≤ n) {t : StripProblem idx} {P : ProbabilityMeasure ℝ} {H : ℝ}
    {g : BoundedSupportGap P} (problem : UniformStrip t n H g) {v : RefinementState} (old : v.Contains g H)
    {ray : RefinementRadii} (h : t.checkRadii v ray) :
    (t.data v ray).Contains P ∧ (t.firstGeometry v ray).Contains g := by
  simp only [StripProblem.checkRadii,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨cap,neg⟩,pos⟩ := h
  have f := problem.first
  have beta := signedBand_sound f.law problem.mass problem.hull.moments.2.1 old.geometry.variance cap
  have rays : SignRadii P ray.left ray.right := by
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hn)
    | succ m =>
      exact refine_support_at_floor (Nat.le_of_succ_le_succ hn) f idx.valid problem.upper problem.failure
        old.radii (v.bounds.abs_le old.bounds) old.moments.1.2 beta neg pos
  have data : (t.data v ray).Contains P := ⟨problem.mass,problem.hull.mean,old.bounds.1,rays⟩
  exact ⟨data,(t.data v ray).openGap_sound f.law problem.gapLeft problem.gapRight data old.geometry
    problem.interior.1 problem.interior.2 cap old.moments.1.1 old.moments.2.2.2 problem.hull.moments.2.1⟩

def RefinementAt (N n : ℕ) (v : RefinementState) {P : ProbabilityMeasure ℝ} (g : BoundedSupportGap P) (H : ℝ) : Prop :=
  v.Contains g H ∧ (atActual v.bounds N n).Contains (supportGapDefect P) H

def refinementPrices (t : StripProblem idx) (v : RefinementState) (pass : RefinementPass) : Bool :=
  stripPriceCheck idx.n (t.data v pass.radii) pass.steps.penultimate (t.enclosed v pass)

theorem refine_at_floor {n : ℕ} (hn : idx.n ≤ n) {t : StripProblem idx} {P : ProbabilityMeasure ℝ} {H : ℝ}
    {g : BoundedSupportGap P} (problem : UniformStrip t n H g) {v : RefinementState} (old : RefinementAt idx.n n v g H)
    {pass : RefinementPass} (verified : pass.check t v) (prices : refinementPrices t v pass) : RefinementAt idx.n n (pass.result t v) g H := by
  let data := t.data v pass.radii
  let a := pass.steps.penultimate
  let b := t.enclosed v pass
  have f := problem.first
  simp only [RefinementPass.check,Bool.and_eq_true] at verified
  obtain ⟨⟨⟨rays,steps⟩,fourier⟩,corners⟩ := verified
  obtain ⟨cell,start⟩ := problem.opened hn old.1 rays
  obtain ⟨next,_,escape⟩ := pass.steps.sound f.law problem.gapLeft problem.gapRight cell start steps
  simp only [NineSteps.check,Bool.and_eq_true,decide_eq_true_eq] at steps
  have prior := data.trace_sound f.law problem.gapLeft problem.gapRight cell start steps.1.1.2
  have guard : data.roundGuard a := steps.1.2
  have moments : b.Contains P := data.encloseMoments_sound f.law problem.gapLeft problem.gapRight cell
    prior guard problem.binary problem.hull problem.rhoPos.le old.1.moments.1.2 (FixedIndex.absCeiling_sound old.1.moments.2.1)
  have pos : 0 < b.moments.rho.lo := problem.rhoPos.trans_le (le_max_right _ _)
  have bounds := strip_conservation hn f problem.failure problem.gapLeft problem.gapRight cell prior guard
    moments escape fourier prices old.2 pos.le (problem.score pos moments.moments.1.1) corners
  exact ⟨⟨next.next,moments.moments,unscaled (Nat.zero_lt_succ _) hn f.law.supportGapDefect_nonneg bounds,cell.radii⟩,bounds⟩

end Sharp.UniformTail
#print axioms Sharp.UniformTail.refine_at_floor
