module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip212.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨69/140, 52/105⟩
  | .rho => ⟨3999657377939/2800000000000, 3010101496837/2100000000000⟩
  | .gamma => ⟨793002961111/700000000000, 42754009169/37500000000⟩
  | .fourth => ⟨33883/14839, 19137/8321⟩
def t : StripProblem Eighteen.step.index := ⟨⟨53/210, 71/280⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨2881781983/10000000000, 2818107487/5000000000⟩, ⟨10802779457/15000000000, 8187876911/6000000000⟩⟩, ⟨7072678059201016395409/20866400000000000000000, 9575767991/20000000000⟩, 21877703320318171777588259003786877319921393479/5016040394927544357832300013900800000000000000, ⟨-12839026728651506818777512308132378503021387/5334350545899816982441527984000000000000000, 2371482785114307744164678154525004444127/4967940139415800521646341600000000000000⟩, ⟨3359746925/8489985639, 12011549988/9575767991⟩, 1587008568422330656996786770179223855622413231/4038124539948400000000000000000000000000000000, ⟨18321867/10000000, -5852191/20000000, 55632627/40000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨7987/4000, 57/16⟩
def last : NineSteps := ⟨[⟨3359746925/8489985639, 12011549988/9575767991, 1732113/25000000⟩, ⟨3359746925/8489985639, 140014879/100000000, 617439/10000000⟩, ⟨3359746925/8489985639, 28569767/20000000, 3007403/50000000⟩, ⟨3359746925/8489985639, 17921529/12500000, 2992561/50000000⟩, ⟨3359746925/8489985639, 28693559/20000000, 5979689/100000000⟩, ⟨3359746925/8489985639, 143485213/100000000, 5978699/100000000⟩, ⟨3359746925/8489985639, 71744193/50000000, 2989259/50000000⟩, ⟨3359746925/8489985639, 28697793/20000000, 1195697/20000000⟩], ⟨3359746925/8489985639, 28697793/20000000, 1195697/20000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip212.Node002
