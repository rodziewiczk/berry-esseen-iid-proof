module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip213.Node001
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨103/210, 69/140⟩
  | .rho => ⟨1992982383571/1400000000000, 3999657378219/2800000000000⟩
  | .gamma => ⟨2363863840867/2100000000000, 793002961181/700000000000⟩
  | .fourth => ⟨75927/33491, 33883/14839⟩
def t : StripProblem Seventeen.step.index := ⟨⟨71/280, 107/420⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨5502331089/20000000000, 2818107487/5000000000⟩, ⟨33586574533/52500000000, 8187876911/6000000000⟩⟩, ⟨108304667397543412289/326037500000000000000, 9614108807/20000000000⟩, 21877703320318171777588259003786877319921393479/5016040394927544357832300013900800000000000000, ⟨-58124257901028008918309288541973369308970477/24004577456549176420986875928000000000000000, 2371482785114307744164678154525004444127/4967940139415800521646341600000000000000⟩, ⟨1055525562/2829995213, 11781069592/9575767991⟩, 3727384712896003082848624650451610227191239/8900271045116796875000000000000000000000000, ⟨610439/312500, 16040723/20000000, 3241889/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨200879/100000, 176921/50000⟩
def last : NineSteps := ⟨[⟨1055525562/2829995213, 11781069592/9575767991, 8058067/100000000⟩, ⟨1055525562/2829995213, 67150089/50000000, 1422023/20000000⟩, ⟨1055525562/2829995213, 27447167/20000000, 6954141/100000000⟩, ⟨1055525562/2829995213, 137861243/100000000, 864643/12500000⟩, ⟨1055525562/2829995213, 68998117/50000000, 6909269/100000000⟩, ⟨1055525562/2829995213, 3450629/2500000, 276303/4000000⟩, ⟨1055525562/2829995213, 138031361/100000000, 1726803/25000000⟩, ⟨1055525562/2829995213, 13803269/10000000, 3453567/50000000⟩], ⟨1055525562/2829995213, 13803269/10000000, 3453567/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip213.Node001
