module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip217.Node003
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨101/210, 29/60⟩
  | .rho => ⟨5898537974671/4200000000000, 338193233657/240000000000⟩
  | .gamma => ⟨2303972126507/2100000000000, 662526713107/600000000000⟩
  | .fourth => ⟨74703/33899, 6123/2759⟩
def t : StripProblem Step15.step.index := ⟨⟨31/120, 109/420⟩, ⟨⟨⟨12961/9600, 9761/6400⟩, ⟨268065747/800000000, 4887919639/10000000000⟩, ⟨19704809803/20000000000, 8928515749/7500000000⟩⟩, ⟨72694968610474829089/195220000000000000000, 9421889037/20000000000⟩, 11014207596836649322879803220255566422564064398369/3035913876592188175655718376591904000000000000000, ⟨-6311334752231147181138842250363213502667150377/3077472044914251490171185752064000000000000000, -11185100583328034328958777380049693980763/182704657183259066503249795200000000000000⟩, ⟨3509379413/8888272286, 7904317601/6281259358⟩, 899308843355436969738787122437501588664839/3229799124779000000000000000000000000000000, ⟨18692853/10000000, 16152463/20000000, 3775357/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨35599/20000, 329753/100000⟩
def last : NineSteps := ⟨[⟨3509379413/8888272286, 7904317601/6281259358, 7123547/100000000⟩, ⟨3509379413/8888272286, 67586123/50000000, 6652949/100000000⟩, ⟨3509379413/8888272286, 137125681/100000000, 1635517/25000000⟩, ⟨3509379413/8888272286, 13752627/10000000, 3259699/50000000⟩, ⟨3509379413/8888272286, 137607511/100000000, 3257391/50000000⟩, ⟨3509379413/8888272286, 137623971/100000000, 6513847/100000000⟩, ⟨3509379413/8888272286, 17203413/12500000, 3256829/50000000⟩, ⟨3509379413/8888272286, 137627979/100000000, 6513619/100000000⟩], ⟨3509379413/8888272286, 137627979/100000000, 6513619/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip217.Node003
