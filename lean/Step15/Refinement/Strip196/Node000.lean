module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip196.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨223/420, 8/15⟩
  | .rho => ⟨12707135421467/8400000000000, 7592130247/5000000000⟩
  | .gamma => ⟨438595633303/350000000000, 378292995011/300000000000⟩
  | .fourth => ⟨325587/126671, 417/161⟩
def t : StripProblem Step15.step.index := ⟨⟨7/30, 197/840⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨384937401/3200000000, 2291734923/4000000000⟩, ⟨2418125727/4375000000, 158299388603/140000000000⟩⟩, ⟨426064089187626089/1507532800000000000, 1985476879/4000000000⟩, 753547201837093925151486675764410513797561594353/128171602956019879138698156456192000000000000000, ⟨-41723546308013361117474144881714878477849/13913679720402977686993612800000000000000, 272529247136386728852164426248291530406519/149547282395274599038248528000000000000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160⟩, 99869689097830733705582628448414758839/179924687267849830400000000000000000000, ⟨6816979/2000000, 996391/500000, -8078951/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨256283/100000, 104419/25000⟩
def last : NineSteps := ⟨[⟨29289068725/75772266912, 68784361393/79419075160, 19674391/100000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 3354873/20000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 830447/5000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 16599709/100000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 3319839/20000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 8299583/50000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 3319833/20000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 3319833/20000000⟩], ⟨29289068725/75772266912, 68784361393/79419075160, 3319833/20000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip196.Node000
