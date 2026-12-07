module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip214.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨41/84, 103/210⟩
  | .rho => ⟨2383433817467/1680000000000, 1992982383711/1400000000000⟩
  | .gamma => ⟨62634360133/56000000000, 2363863841077/2100000000000⟩
  | .fourth => ⟨12099/5375, 75927/33491⟩
def t : StripProblem Seventeen.step.index := ⟨⟨107/420, 43/168⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨5502331089/20000000000, 2818107487/5000000000⟩, ⟨33586574533/52500000000, 8187876911/6000000000⟩⟩, ⟨108304667397543412289/326037500000000000000, 9614108807/20000000000⟩, 21877703320318171777588259003786877319921393479/5016040394927544357832300013900800000000000000, ⟨-58124257901028008918309288541973369308970477/24004577456549176420986875928000000000000000, 2371482785114307744164678154525004444127/4967940139415800521646341600000000000000⟩, ⟨1055525562/2829995213, 11781069592/9575767991⟩, 3754690641350983551598624650451610227191239/8927576973571777343750000000000000000000000, ⟨610439/312500, -3241889/10000000, 29008279/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨50521/25000, 358659/100000⟩
def last : NineSteps := ⟨[⟨1055525562/2829995213, 11781069592/9575767991, 4061649/50000000⟩, ⟨1055525562/2829995213, 133462229/100000000, 895461/12500000⟩, ⟨1055525562/2829995213, 136289877/100000000, 1754067/25000000⟩, ⟨1055525562/2829995213, 68449003/50000000, 279211/4000000⟩, ⟨1055525562/2829995213, 137031169/100000000, 278901/4000000⟩, ⟨1055525562/2829995213, 535391/390625, 3485417/50000000⟩, ⟨1055525562/2829995213, 137066383/100000000, 6970467/100000000⟩, ⟨1055525562/2829995213, 137067749/100000000, 6970387/100000000⟩], ⟨1055525562/2829995213, 137067749/100000000, 6970387/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip214.Node002
