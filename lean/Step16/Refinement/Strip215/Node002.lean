module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip215.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨17/35, 41/84⟩
  | .rho => ⟨123716595243/87500000000, 476686763527/336000000000⟩
  | .gamma => ⟨388963667991/350000000000, 313171800693/280000000000⟩
  | .fourth => ⟨523/234, 12099/5375⟩
def t : StripProblem Step16.step.index := ⟨⟨43/168, 9/35⟩, ⟨⟨⟨15361/12000, 26083/16000⟩, ⟨19726752409/80000000000, 2818107487/5000000000⟩, ⟨42314435071/70000000000, 8187876911/6000000000⟩⟩, ⟨118227731387601295341/358029746470000000000, 1211401649/2500000000⟩, 21877703320318171777588259003786877319921393479/5016040394927544357832300013900800000000000000, ⟨-58124257901028008918309288541973369308970477/24004577456549176420986875928000000000000000, 140614159630553218617204562861331271033438263/236657154573371113830565599744000000000000000⟩, ⟨2941327729/8489985639, 90524517225/77414929424⟩, 57211375000124996439049448010107299221359/133312711331667376559336000000000000000000, ⟨10458703/5000000, -1686901/5000000, 29659679/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨103451/50000, 90267/25000⟩
def last : NineSteps := ⟨[⟨2941327729/8489985639, 90524517225/77414929424, 4734827/50000000⟩, ⟨2941327729/8489985639, 7866091/6250000, 4166339/50000000⟩, ⟨2941327729/8489985639, 129074291/100000000, 4084573/50000000⟩, ⟨2941327729/8489985639, 8119381/6250000, 8118677/100000000⟩, ⟨2941327729/8489985639, 65065651/50000000, 4052767/50000000⟩, ⟨2941327729/8489985639, 32547329/25000000, 8102073/100000000⟩, ⟨2941327729/8489985639, 5208181/4000000, 1620233/20000000⟩, ⟨2941327729/8489985639, 508627/390625, 126577/1562500⟩], ⟨2941327729/8489985639, 508627/390625, 126577/1562500⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip215.Node002
