module

public import integration.StripCountDomain
import all integration.FixedIndexPass

/-! A group of projected rows can be narrowed at a raw threshold before
taking its hull. Membership of the attaining law survives the closed
threshold cut, including the case where the threshold is the common
endpoint of both children. -/

@[expose] public section
open Sharp.FixedIndex (ProjectedCell commonMass commonMass_contains)
open BerryEsseen MeasureTheory Set Sharp.Fifteen Sharp.ConservationBudget
namespace Sharp.ClusterSide

variable {idx : StripIndex}

def budgetThreshold (b : Bounds) : RationalRange := ⟨-b.minus,b.plus⟩

private theorem threshold_mem {b : Bounds} {D H : ℝ} (h : b.Contains D H) :
    (budgetThreshold b).Contains H := by
  exact ⟨by simpa only [budgetThreshold,Rat.cast_neg] using h.2.1,h.2.2⟩

/-- Take the hull of the entire row except for the threshold, where only
the intersection of the row and the current window needs covering. -/
def coversWindow (s : StripHull) (strip window : RationalRange) (a : ProjectedCell) : Bool :=
  let wide : StripHull := {s with bounds := {a.row.bounds with defect := s.bounds.defect}}
  wide.encloses strip a && rangeEncloses (budgetThreshold s.bounds) (commonMass (budgetThreshold a.row.bounds) window)

theorem coversWindow_sound {s : StripHull} {strip window : RationalRange} {a : ProjectedCell}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (law : StandardizedLaw P) (row : a.Contains P H)
    (mass : strip.Contains ((P:Measure ℝ).real (Ioi 0))) (cut : window.Contains H)
    (test : coversWindow s strip window a) : s.Contains P H := by
  obtain ⟨wide,clip⟩ := Bool.and_eq_true_iff.mp test
  have h := StripHull.sound law row mass wide
  have within := rangeEncloses_sound clip (commonMass_contains (threshold_mem row.2.budget) cut)
  exact ⟨h.moments,h.mean,h.fourth,h.linear,h.positive,h.outside,h.theta,
    h.budget.1,by simpa only [budgetThreshold,Rat.cast_neg] using within.1,within.2⟩

/-- For a fixed projected moment row, only the scalar raw threshold has
to be covered. Endpoints in adjacent terminal intervals may coincide. -/
def coversRow (strip : RationalRange) (a : ProjectedCell) (branches : List (StripProblem idx)) : Bool :=
  let interval := fun (t : StripProblem idx) => budgetThreshold t.seed.bounds
  let target := budgetThreshold a.row.bounds
  branches.all (fun t => decide (t.p = strip) && coversWindow t.seed strip (interval t) a) &&
    coversRange interval target.lo target.hi branches

theorem coversRow_sound {strip : RationalRange} {a : ProjectedCell} {branches : List (StripProblem idx)}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (law : StandardizedLaw P) (row : a.Contains P H)
    (mass : strip.Contains ((P:Measure ℝ).real (Ioi 0))) (test : coversRow strip a branches) :
    ∃ t ∈ branches, t.p = strip ∧ t.seed.Contains P H := by
  obtain ⟨bounds,chain⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨t,member,cut⟩ := coversRange_sound _ chain (threshold_mem row.2.budget)
  obtain ⟨same,wide⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp bounds t member)
  exact ⟨t,member,of_decide_eq_true same,coversWindow_sound law row mass cut wide⟩

/-- Start the actual first violator on a particular refinement branch.
The radius and score estimates follow from the same first-violation
argument that placed the law in the original moment grid. -/
theorem StripProblem.enter_at {t : StripProblem idx} {P : ProbabilityMeasure ℝ} {H : ℝ}
    (f : FixedIndex.FirstViolation idx.n P H) (bound : optimalConstant idx.n ≤ (idx.cap:ℝ))
    (localCap : ∀ {l : ℚ}, 0 < l → (l:ℝ) ≤ thirdAbsoluteMoment P → optimalConstant idx.n ≤ (idx.ceiling l:ℝ))
    (support : ∀ x ∈ (P:Measure ℝ).support, |x| < 13/3)
    (bad : esseenConstant < optimalConstant idx.n) (mass : t.p.Contains ((P:Measure ℝ).real (Ioi 0)))
    (hull : t.seed.Contains P H) (interior : 0 < t.p.lo ∧ t.p.hi < 1)
    (rhoPos : 0 < t.seed.moments.rho.lo) (binary : ∀ k : MomentKind, k.valid t.p (t.base k)) :
    ∃ g : BoundedSupportGap P, t.At H g ∧ t.start.Contains g H := by
  have onSupport : ∀ᵐ x ∂(P:Measure ℝ), x ∈ (P:Measure ℝ).support := by
    rw [ae_iff]; exact Measure.measure_compl_support
  have radius : ∀ᵐ (x : ℝ) ∂(P:Measure ℝ), |x| ≤ ((13/3:ℚ):ℝ) := by
    push_cast
    exact onSupport.mono fun x hx => (support x hx).le
  have radii : SignRadii P (13/3) (13/3) :=
    ⟨by norm_num, by norm_num,radius.mono fun _ hx _ => hx,radius.mono fun _ hx _ => hx⟩
  obtain ⟨g,l,r,start⟩ := StripProblem.start_sound (t := t) f.law hull radii
  exact ⟨g,⟨f,bound,bad,l,r,mass,interior,hull,rhoPos,binary,localCap⟩,start⟩

/-- A tighter moment floor may first become available after a geometric
update. It already rules out the optimizer before the next Fourier pass. -/
theorem StripProblem.At.momentExit_at {t : StripProblem idx} {P : ProbabilityMeasure ℝ} {H : ℝ}
    {g : BoundedSupportGap P} (problem : t.At H g) {v : RefinementState} (old : v.Contains g H)
    {C : ℚ} (small : thirdAbsoluteMoment P < (C:ℝ))
    {ray : RefinementRadii} (radii : t.checkRadii v ray) {w : NineSteps}
    (checked : w.check (t.data v ray) (t.firstGeometry v ray))
    (high : C ≤ ((t.data v ray).encloseMoments w.penultimate t.base t.seed
      v.moments.rho.hi (FixedIndex.absCeiling v.moments.beta)).moments.rho.lo) : False := by
  have final := problem.finalGeometry old radii checked
  have moments := (t.data v ray).encloseMoments_sound problem.first.law problem.gapLeft problem.gapRight
    final.original final.penultimate final.guard problem.binary problem.hull problem.rhoPos.le
    old.moments.1.2 (FixedIndex.absCeiling_sound old.moments.2.1)
  exact (not_le_of_gt small)
    (((Rat.cast_le (K := ℝ)).mpr high).trans moments.moments.1.1)

end Sharp.ClusterSide
