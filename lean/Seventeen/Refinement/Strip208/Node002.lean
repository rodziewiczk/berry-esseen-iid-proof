module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip208.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨211/420, 53/105⟩
  | .rho => ⟨3041719640531/2100000000000, 1526221460837/1050000000000⟩
  | .gamma => ⟨650747720183/560000000000, 1227905512439/1050000000000⟩
  | .fourth => ⟨309963/131879, 4863/2054⟩
def t : StripProblem Seventeen.step.index := ⟨⟨26/105, 209/840⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨5502331089/20000000000, 2818107487/5000000000⟩, ⟨46212589313/70000000000, 6895410849/5000000000⟩⟩, ⟨108304667397543412289/326037500000000000000, 9614108807/20000000000⟩, 38007476841452587877635536726381093147081755971/8765638100720807186057017765632000000000000000, ⟨-1370815023852763/560000000000000, 203370048905147777843674977691211539494877/486858133662748451121341476800000000000000⟩, ⟨1055525562/2829995213, 11781069592/9575767991⟩, 3588861937157233551598624650451610227191239/8761748269378027343750000000000000000000000, ⟨9981303/5000000, -809593/2500000, 14502381/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨50521/25000, 358659/100000⟩
def last : NineSteps := ⟨[⟨1055525562/2829995213, 11781069592/9575767991, 8008917/100000000⟩, ⟨1055525562/2829995213, 68613391/50000000, 1418607/20000000⟩, ⟨1055525562/2829995213, 140581647/100000000, 3451701/50000000⟩, ⟨1055525562/2829995213, 35321677/25000000, 3430749/50000000⟩, ⟨1055525562/2829995213, 70717217/50000000, 1370551/20000000⟩, ⟨1055525562/2829995213, 35366309/25000000, 428183/6250000⟩, ⟨1055525562/2829995213, 70735829/50000000, 6850547/100000000⟩, ⟨1055525562/2829995213, 141472997/100000000, 1712617/25000000⟩], ⟨1055525562/2829995213, 141472997/100000000, 1712617/25000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip208.Node002
