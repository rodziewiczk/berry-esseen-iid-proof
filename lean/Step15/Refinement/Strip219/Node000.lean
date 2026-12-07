module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip219.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨10/21, 67/140⟩
  | .rho => ⟨73241981333/52500000000, 1959621378977/1400000000000⟩
  | .gamma => ⟨151628501097/140000000000, 3052222763091/2800000000000⟩
  | .fourth => ⟨741/341, 33067/15111⟩
def t : StripProblem Step15.step.index := ⟨⟨73/280, 11/42⟩, ⟨⟨⟨15361/12000, 153137/96000⟩, ⟨1876460229/8000000000, 16506993267/32000000000⟩, ⟨44538094987/84000000000, 211785490873/210000000000⟩⟩, ⟨20367434281817961909843/61254800000000000000000, 2430255601/5000000000⟩, 483930488829452082728797548968181810699387768833/121191222267719464881716552012688000000000000000, ⟨-467883163913779681957781415658075124852871/213199558518986104189187993600000000000000, 3419977112283630405901093599597605169643145921/7221679666861521506941012824576000000000000000⟩, ⟨59986343937/140235420304, 178735165447/155294859152⟩, 136929752851299460989099843112901476445414469791/319870832089160000000000000000000000000000000000, ⟨20302401/10000000, 17402393/10000000, -16152229/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨204493/100000, 176921/50000⟩
def last : NineSteps := ⟨[⟨59986343937/140235420304, 178735165447/155294859152, 33824/390625⟩, ⟨59986343937/140235420304, 7920877/6250000, 191421/2500000⟩, ⟨59986343937/140235420304, 65048601/50000000, 7487713/100000000⟩, ⟨59986343937/140235420304, 65440139/50000000, 3721821/50000000⟩, ⟨59986343937/140235420304, 13106391/10000000, 1486681/20000000⟩, ⟨59986343937/140235420304, 3277667/2500000, 7431013/100000000⟩, ⟨59986343937/140235420304, 131116639/100000000, 928807/12500000⟩, ⟨59986343937/140235420304, 131118957/100000000, 7430327/100000000⟩], ⟨59986343937/140235420304, 131118957/100000000, 7430327/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip219.Node000
