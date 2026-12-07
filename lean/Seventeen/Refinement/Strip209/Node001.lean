module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip209.Node001
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨1/2, 211/420⟩
  | .rho => ⟨14433756729/10000000000, 3041719640741/2100000000000⟩
  | .gamma => ⟨46188021533/40000000000, 650747720239/560000000000⟩
  | .fourth => ⟨7/3, 309963/131879⟩
def t : StripProblem Seventeen.step.index := ⟨⟨209/840, 1/4⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨5502331089/20000000000, 2818107487/5000000000⟩, ⟨46212589313/70000000000, 8187876911/6000000000⟩⟩, ⟨108304667397543412289/326037500000000000000, 9614108807/20000000000⟩, 38007476841452587877635536726381093147081755971/8765638100720807186057017765632000000000000000, ⟨-1370815023852763/560000000000000, 203370048905147777843674977691211539494877/486858133662748451121341476800000000000000⟩, ⟨1055525562/2829995213, 11781069592/9575767991⟩, 8201433658579372069951529819618163780479/19931334638671875000000000000000000000000, ⟨9848671/5000000, 16040723/20000000, 3241889/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨200879/100000, 176921/50000⟩
def last : NineSteps := ⟨[⟨1055525562/2829995213, 11781069592/9575767991, 7897963/100000000⟩, ⟨1055525562/2829995213, 68603409/50000000, 3493459/50000000⟩, ⟨1055525562/2829995213, 70257607/50000000, 106261/1562500⟩, ⟨1055525562/2829995213, 5648079/4000000, 6760059/100000000⟩, ⟨1055525562/2829995213, 2826883/2000000, 6751681/100000000⟩, ⟨1055525562/2829995213, 141373443/100000000, 6749951/100000000⟩, ⟨1055525562/2829995213, 70689739/50000000, 1349919/20000000⟩, ⟨1055525562/2829995213, 141380721/100000000, 6749521/100000000⟩], ⟨1055525562/2829995213, 141380721/100000000, 6749521/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip209.Node001
