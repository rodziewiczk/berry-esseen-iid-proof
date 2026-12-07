module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip212.Node003
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨69/140, 52/105⟩
  | .rho => ⟨3999657377939/2800000000000, 3010101496837/2100000000000⟩
  | .gamma => ⟨793002961111/700000000000, 42754009169/37500000000⟩
  | .fourth => ⟨33883/14839, 19137/8321⟩
def t : StripProblem Step15.step.index := ⟨⟨53/210, 71/280⟩, ⟨⟨⟨12961/9600, 9361/6000⟩, ⟨268065747/800000000, 5502331089/10000000000⟩, ⟨19930169411/20000000000, 1270251379/1000000000⟩⟩, ⟨207798105977491827765261/568675995008000000000000, 9421889037/20000000000⟩, 57160746578899921349484057309205356355363496495833/14847362732885893017559402887319104000000000000000, ⟨-768617739918840611437371618081975670018781/329949044607575366831263609000000000000000, -110164136267007270388637908198444843037263/7513528616505047613042859507200000000000000⟩, ⟨1490851038/4322527741, 7904317601/6281259358⟩, 883439682406217968603448344174646894163398492071/2999262271950031287758018560000000000000000000000, ⟨21361237/10000000, 16152463/20000000, 3775357/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨182813/100000, 171501/50000⟩
def last : NineSteps := ⟨[⟨1490851038/4322527741, 7904317601/6281259358, 2232459/25000000⟩, ⟨1490851038/4322527741, 16196537/12500000, 8314317/100000000⟩, ⟨1490851038/4322527741, 131014071/100000000, 8243521/100000000⟩, ⟨1490851038/4322527741, 131380037/100000000, 8220883/100000000⟩, ⟨1490851038/4322527741, 8217319/6250000, 8215051/100000000⟩, ⟨1490851038/4322527741, 65751303/50000000, 821351/10000000⟩, ⟨1490851038/4322527741, 2054833/1562500, 4106553/50000000⟩, ⟨1490851038/4322527741, 65755537/50000000, 8212999/100000000⟩], ⟨1490851038/4322527741, 65755537/50000000, 8212999/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip212.Node003
