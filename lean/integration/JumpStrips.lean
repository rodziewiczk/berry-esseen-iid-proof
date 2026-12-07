module

public import integration.ThresholdCuts
public import integration.JumpProjection
public import integration.ProjectedWindow

/-! Repeated bounds apply at the threshold where the original law attains
the constant. In the small-moment region of the original grid, use only the smoothing ceiling in each conservation rectangle. -/

@[expose] public section
open BerryEsseen MeasureTheory Set Sharp.ClusterSide Sharp.FixedIndex
namespace Sharp.Jump

def Step.index (idx : Step) : StripIndex :=
  ⟨idx.ray, idx.cap, fun _ => idx.cap, idx.valid, idx.large⟩

abbrev Problem (idx : Step) := StripProblem idx.index

variable {idx : Step}

theorem small {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation idx.n P H)
    (bad : esseenConstant < optimalConstant idx.n) : thirdAbsoluteMoment P < ((169/125:ℚ):ℝ) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using f.small_moment idx.lower idx.upper bad

def Excludes (t : Problem idx) : Prop :=
  ∀ {P : ProbabilityMeasure ℝ} {H : ℝ}, FirstViolation idx.n P H →
    optimalConstant idx.ray.previous ≤ esseenConstant → esseenConstant < optimalConstant idx.n →
    t.p.Contains ((P:Measure ℝ).real (Ioi 0)) → t.seed.Contains P H → False

theorem excludes_of_terminal {t : Problem idx} (interior : 0 < t.p.lo ∧ t.p.hi < 1)
    (rho : 0 < t.seed.moments.rho.lo) (binary : ∀ k : MomentKind, k.valid t.p (t.base k))
    (terminal : ∀ {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P},
      t.At H g → t.start.Contains g H → False) : Excludes t := by
  intro P H f pred bad mass hull
  have h := f.small_moment idx.lower idx.upper bad
  have support := f.support_radius idx.lower bad (by linarith only [h])
  have hi := idx.score pred
  obtain ⟨g,atGap,start⟩ := StripProblem.enter_at (idx:=idx.index) f hi (fun _ _ => hi)
    support bad mass hull interior rho binary
  exact terminal atGap start

abbrev ClosedBranch (idx : Step) := {t : Problem idx // Excludes t}

def ExcludedRow (idx : Step) (p : RationalRange) (a : ProjectedCell) : Prop :=
  ∀ {P : ProbabilityMeasure ℝ} {H : ℝ}, FirstViolation idx.n P H →
    optimalConstant idx.ray.previous ≤ esseenConstant → esseenConstant < optimalConstant idx.n →
    p.Contains ((P:Measure ℝ).real (Ioi 0)) → a.Contains P H → False

theorem excluded_of_chain {p : RationalRange} {a : ProjectedCell}
    (branches : List (ClosedBranch idx)) (check : coversRow p a (branches.map Subtype.val)) :
    ExcludedRow idx p a := by
  intro P H f pred bad mass row
  obtain ⟨t,member,same,hull⟩ := coversRow_sound f.law row mass check
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp member
  exact b.property f pred bad (same ▸ mass) hull

end Sharp.Jump
