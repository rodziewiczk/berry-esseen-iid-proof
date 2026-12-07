module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip212.Node001
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨69/140, 52/105⟩
  | .rho => ⟨3999657377939/2800000000000, 3010101496837/2100000000000⟩
  | .gamma => ⟨793002961111/700000000000, 42754009169/37500000000⟩
  | .fourth => ⟨33883/14839, 19137/8321⟩
def t : StripProblem Seventeen.step.index := ⟨⟨53/210, 71/280⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨5502331089/20000000000, 2818107487/5000000000⟩, ⟨33586574533/52500000000, 8187876911/6000000000⟩⟩, ⟨108304667397543412289/326037500000000000000, 9614108807/20000000000⟩, 21877703320318171777588259003786877319921393479/5016040394927544357832300013900800000000000000, ⟨-58124257901028008918309288541973369308970477/24004577456549176420986875928000000000000000, 2371482785114307744164678154525004444127/4967940139415800521646341600000000000000⟩, ⟨1055525562/2829995213, 11781069592/9575767991⟩, 411105100986307200177624961161290025243471/985870249010839843750000000000000000000000, ⟨610439/312500, 16040723/20000000, 3241889/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨200879/100000, 176921/50000⟩
def last : NineSteps := ⟨[⟨1055525562/2829995213, 11781069592/9575767991, 7991797/100000000⟩, ⟨1055525562/2829995213, 67573097/50000000, 7055581/100000000⟩, ⟨1055525562/2829995213, 138187041/100000000, 1722789/25000000⟩, ⟨1055525562/2829995213, 694143/500000, 856653/12500000⟩, ⟨1055525562/2829995213, 34741273/25000000, 3422621/50000000⟩, ⟨1055525562/2829995213, 69496971/50000000, 136871/2000000⟩, ⟨1055525562/2829995213, 139000041/100000000, 855399/12500000⟩, ⟨1055525562/2829995213, 13900133/10000000, 6843117/100000000⟩], ⟨1055525562/2829995213, 13900133/10000000, 6843117/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip212.Node001
