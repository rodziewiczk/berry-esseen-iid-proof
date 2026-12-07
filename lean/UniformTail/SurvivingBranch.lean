module

public import UniformTail.FinalBounds
public import UniformTail.Predecessor

/-! A surviving branch retains one attaining law from the initial moment
hull through the variance refinements to its terminal group. This interface
separates the finite list of checked rational states from their argument. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.ConservationBudget Sharp.ClusterSide Sharp.FixedIndex Sharp.IidCounts
namespace Sharp.UniformTail

deriving instance DecidableEq for StripData

def index19 : StripIndex :=
  ⟨⟨18,RationalRoot.upper (19/18),RationalRoot.lower 18⟩,66563/156250,fun _ => 66563/156250,
    by decide +kernel,by decide +kernel⟩

private theorem score19 {n : ℕ} (hn : 19 ≤ n) (previous : optimalConstant (n-1) ≤ esseenConstant) :
    optimalConstant n ≤ (index19.cap:ℝ) :=
  (smoothing_upper (N:=19) (by decide) hn (by decide +kernel) previous).trans
    ((Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : smoothingUpper 19 ≤ index19.cap))

structure SurvivingBranch where
  problem : StripProblem index19
  history : List RefinementLink
  final : RefinementState
  radii : RefinementRadii
  steps : NineSteps

structure SurvivingBranch.Checked (b : SurvivingBranch) (e : Entrance) (group : Group) : Prop where
  interior : 0 < b.problem.p.lo ∧ b.problem.p.hi < 1
  momentPositive : 0 < b.problem.seed.moments.rho.lo
  momentCap : b.problem.seed.moments.rho.hi ≤ 7361/4000
  binary : ∀ k : MomentKind, k.valid b.problem.p (b.problem.base k)
  updated : b.problem.replay b.problem.start b.history b.final
  prices : refinementGuards b.problem b.problem.start b.history
  finalRadii : b.problem.checkRadii b.final b.radii
  finalGeometry : b.steps.check (b.problem.data b.final b.radii) (b.problem.firstGeometry b.final b.radii)
  sameStrip : b.problem.data b.final b.radii = e.strip
  sameGeometry : b.steps.penultimate = e.penultimate
  finalBounds : finalCheck index19 b.final e group

def NoisyHullExcluded (problem : StripProblem index19) : Prop :=
  ∀ {n : ℕ} (_ : 19 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ}, FirstViolation n P H →
    optimalConstant (n-1) ≤ esseenConstant → esseenConstant < optimalConstant n →
    problem.p.Contains ((P:Measure ℝ).real (Ioi 0)) → problem.seed.Contains P H →
    (n:ℝ)*supportGapDefect P ≤ 19*(problem.seed.bounds.defect:ℝ) →
    0 < lowerAmountAt n P+upperAmountAt n P → False

def Group.Excludes (group : Group) : Prop :=
  ∀ {n : ℕ} {P : ProbabilityMeasure ℝ} {H : ℝ}, group.floor ≤ n → StandardizedLaw P →
    optimalConstant (n-1) ≤ esseenConstant → esseenConstant ≤ optimalConstant n →
    group.domain.Realizes n P H → group.budget.Holds n P → 0 < lowerAmountAt n P+upperAmountAt n P →
    Mixture.positiveCdfScore P n (H/Real.sqrt n) < optimalConstant n

structure Reached (e : Entrance) (group : Group) (n : ℕ) (P : ProbabilityMeasure ℝ) (H : ℝ)
    (gap : BoundedSupportGap P) : Prop where
  left : gap.left < 0
  right : 0 < gap.right
  geometry : FinalGeometry gap e.strip e.penultimate
  defect : (n:ℝ)*supportGapDefect P ≤ (e.allowance:ℝ)
  radii : SignRadii P e.leftRadius e.rightRadius
  threshold : group.domain.threshold.Contains H
  moment : (group.domain.momentFloor:ℝ) ≤ thirdAbsoluteMoment P

theorem enter19 {t : StripProblem index19} {n : ℕ} (hn : 19 ≤ n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (mass : t.p.Contains ((P:Measure ℝ).real (Ioi 0))) (hull : t.seed.Contains P H)
    (account : (n:ℝ)*supportGapDefect P ≤ 19*(t.seed.bounds.defect:ℝ))
    (rho : t.seed.moments.rho.hi ≤ 7361/4000) (interior : 0 < t.p.lo ∧ t.p.hi < 1)
    (positive : 0 < t.seed.moments.rho.lo) (binary : ∀ k : MomentKind, k.valid t.p (t.base k)) :
    ∃ g : BoundedSupportGap P, UniformStrip t n H g ∧ RefinementAt 19 n t.start g H := by
  have cap := (Rat.cast_le (K:=ℝ)).mpr rho
  push_cast at cap
  have ceiling := score19 hn previous
  exact enter_strip (idx:=index19) (t:=t) hn (by omega) f bad ceiling
    (fun _ _ => ceiling) mass hull account (hull.moments.1.2.trans cap)
    interior positive binary


theorem SurvivingBranch.reaches {b : SurvivingBranch} {e : Entrance} {group : Group}
    (checked : b.Checked e group) {n : ℕ} (hn : 19 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (mass : b.problem.p.Contains ((P:Measure ℝ).real (Ioi 0))) (hull : b.problem.seed.Contains P H)
    (account : (n:ℝ)*supportGapDefect P ≤ 19*(b.problem.seed.bounds.defect:ℝ)) :
    ∃ gap : BoundedSupportGap P, Reached e group n P H gap := by
  obtain ⟨gap,env,start⟩ := enter19 hn f previous bad mass hull account checked.momentCap
    checked.interior checked.momentPositive checked.binary
  have finish := refinement_replay hn env start checked.updated checked.prices
  have geometry := uniform_final_geometry hn env finish checked.finalRadii checked.finalGeometry
  rw [checked.sameStrip,checked.sameGeometry] at geometry
  obtain ⟨defect,radii,cut,moment⟩ := final_bounds hn env finish checked.finalBounds
  exact ⟨gap,env.gapLeft,env.gapRight,geometry,defect,radii,cut,moment⟩

theorem SurvivingBranch.excludes {b : SurvivingBranch} {e : Entrance} {group : Group}
    (checked : b.Checked e group) (admission : e.check group) (firstFloor : group.floor ≤ 19)
    (terminal : group.Excludes) : NoisyHullExcluded b.problem := by
  intro n hn P H f previous bad mass hull account noisy
  obtain ⟨gap,hl,hr,geometry,defect,radii,cut,moment⟩ := b.reaches checked hn f previous bad mass hull account
  have floor := firstFloor.trans hn
  obtain ⟨within,paid⟩ := Group.enter admission floor f.law hl hr geometry defect radii cut moment
  have strict := terminal floor f.law previous bad.le within paid noisy
  unfold Mixture.positiveCdfScore at strict
  rw [closedCDF_normalizedSumLaw_raw P n (by omega) H] at strict
  exact (not_lt_of_ge f.attains.ge) strict

end Sharp.UniformTail
#print axioms Sharp.UniformTail.SurvivingBranch.excludes
