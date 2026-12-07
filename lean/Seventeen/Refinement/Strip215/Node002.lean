module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip215.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨17/35, 41/84⟩
  | .rho => ⟨123716595243/87500000000, 476686763527/336000000000⟩
  | .gamma => ⟨388963667991/350000000000, 313171800693/280000000000⟩
  | .fourth => ⟨523/234, 12099/5375⟩
def t : StripProblem Seventeen.step.index := ⟨⟨43/168, 9/35⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨268065747/1000000000, 2818107487/5000000000⟩, ⟨33586574533/52500000000, 8187876911/6000000000⟩⟩, ⟨108304667397543412289/326037500000000000000, 2408501551/5000000000⟩, 21877703320318171777588259003786877319921393479/5016040394927544357832300013900800000000000000, ⟨-12839026728651506818777512308132378503021387/5334350545899816982441527984000000000000000, 2371482785114307744164678154525004444127/4967940139415800521646341600000000000000⟩, ⟨1055525562/2829995213, 11836682477/9634006204⟩, 32323621318305181263663458550868463480267/76536325012500000000000000000000000000000, ⟨610439/312500, -3241889/10000000, 29008279/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨25411/12500, 358659/100000⟩
def last : NineSteps := ⟨[⟨1055525562/2829995213, 11836682477/9634006204, 4094963/50000000⟩, ⟨1055525562/2829995213, 132598279/100000000, 7218479/100000000⟩, ⟨1055525562/2829995213, 135341209/100000000, 7077993/100000000⟩, ⟨1055525562/2829995213, 135937083/100000000, 880341/12500000⟩, ⟨1055525562/2829995213, 136069429/100000000, 1758761/25000000⟩, ⟨1055525562/2829995213, 5443943/4000000, 27474/390625⟩, ⟨1055525562/2829995213, 136104997/100000000, 703297/10000000⟩, ⟨1055525562/2829995213, 136106411/100000000, 7032887/100000000⟩], ⟨1055525562/2829995213, 136106411/100000000, 7032887/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip215.Node002
