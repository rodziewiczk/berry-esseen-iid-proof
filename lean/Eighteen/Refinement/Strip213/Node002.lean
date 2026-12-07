module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip213.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨103/210, 69/140⟩
  | .rho => ⟨1992982383571/1400000000000, 3999657378219/2800000000000⟩
  | .gamma => ⟨2363863840867/2100000000000, 793002961181/700000000000⟩
  | .fourth => ⟨75927/33491, 33883/14839⟩
def t : StripProblem Eighteen.step.index := ⟨⟨71/280, 107/420⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨2818107487/10000000000, 2818107487/5000000000⟩, ⟨147455150609/210000000000, 8187876911/6000000000⟩⟩, ⟨7072678059201016395409/20866400000000000000000, 959470011/2000000000⟩, 21877703320318171777588259003786877319921393479/5016040394927544357832300013900800000000000000, ⟨-4099210323199887858873313579602739518644429/1714612675467798315784776852000000000000000, 2371482785114307744164678154525004444127/4967940139415800521646341600000000000000⟩, ⟨3359746925/8489985639, 12011549988/9575767991⟩, 14395466457063775912971080931613014700601719079/36455510200798400000000000000000000000000000000, ⟨18321867/10000000, -5852191/20000000, 55632627/40000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨200879/100000, 57/16⟩
def last : NineSteps := ⟨[⟨3359746925/8489985639, 12011549988/9575767991, 6994519/100000000⟩, ⟨3359746925/8489985639, 17396531/12500000, 6229741/100000000⟩, ⟨3359746925/8489985639, 141926553/100000000, 6076849/100000000⟩, ⟨3359746925/8489985639, 71220037/50000000, 6047669/100000000⟩, ⟨3359746925/8489985639, 14253521/10000000, 1510567/25000000⟩, ⟨3359746925/8489985639, 142552787/100000000, 6041269/100000000⟩, ⟨3359746925/8489985639, 71278017/50000000, 1510271/25000000⟩, ⟨3359746925/8489985639, 71278317/50000000, 120821/2000000⟩], ⟨3359746925/8489985639, 71278317/50000000, 120821/2000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip213.Node002
