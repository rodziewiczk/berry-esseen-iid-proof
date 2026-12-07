module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip205.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨107/210, 43/84⟩
  | .rho => ⟨6148341720937/4200000000000, 1234070966519/840000000000⟩
  | .gamma => ⟨59215518203/50000000000, 286032843899/240000000000⟩
  | .fourth => ⟨78447/32651, 12603/5207⟩
def t : StripProblem Eighteen.step.index := ⟨⟨41/168, 103/420⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨128312467/640000000, 9477695007/16000000000⟩, ⟨51785522997/70000000000, 16077626191/10000000000⟩⟩, ⟨11046740370193678361/37688320000000000000, 979696111/2000000000⟩, 2709742209141186517431398345719700421861408101/461069393662875824955878244633600000000000000, ⟨-23417206727875109882595127044464602760507/7860027993193935872326656000000000000000, 623821358067133240868362639970508270011099/438903640512624305777983056000000000000000⟩, ⟨1679448261/4876526752, 84947321119/78375688880⟩, 62129035049487612177001311704643835972439/115944473557139456000000000000000000000000, ⟨27177259/10000000, 952803/500000, 12445109/5000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨30831/12500, 8209/2000⟩
def last : NineSteps := ⟨[⟨1679448261/4876526752, 84947321119/78375688880, 900813/6250000⟩, ⟨1679448261/4876526752, 84947321119/78375688880, 12166269/100000000⟩, ⟨1679448261/4876526752, 55332279/50000000, 2415291/20000000⟩, ⟨1679448261/4876526752, 55810059/50000000, 2403737/20000000⟩, ⟨1679448261/4876526752, 112037349/100000000, 749623/6250000⟩, ⟨1679448261/4876526752, 22443481/20000000, 748953/6250000⟩, ⟨1679448261/4876526752, 22458979/20000000, 11978629/100000000⟩, ⟨1679448261/4876526752, 561641/500000, 11976643/100000000⟩], ⟨1679448261/4876526752, 561641/500000, 11976643/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip205.Node000
