module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip207.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨53/105, 71/140⟩
  | .rho => ⟨381555365183/262500000000, 2042173120947/1400000000000⟩
  | .gamma => ⟨613952756167/525000000000, 3295191075363/2800000000000⟩
  | .fourth => ⟨4863/2054, 34723/14559⟩
def t : StripProblem Eighteen.step.index := ⟨⟨69/280, 26/105⟩, ⟨⟨⟨42083/32000, 7361/4000⟩, ⟨128312467/640000000, 3730269693/6400000000⟩, ⟨99062580451/140000000000, 16077626191/10000000000⟩⟩, ⟨11046740370193678361/37688320000000000000, 979696111/2000000000⟩, 2709742209141186517431398345719700421861408101/461069393662875824955878244633600000000000000, ⟨-998540233359006574438003616544226664012777/337981203707339242510046208000000000000000, 623821358067133240868362639970508270011099/438903640512624305777983056000000000000000⟩, ⟨1679448261/4876526752, 84947321119/78375688880⟩, 62885403089292540177001311704643835972439/116700841596944384000000000000000000000000, ⟨27177259/10000000, 19038027/10000000, 12445109/5000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨30831/12500, 81849/20000⟩
def last : NineSteps := ⟨[⟨1679448261/4876526752, 84947321119/78375688880, 3636909/25000000⟩, ⟨1679448261/4876526752, 84947321119/78375688880, 12267171/100000000⟩, ⟨1679448261/4876526752, 54453121/50000000, 1521909/12500000⟩, ⟨1679448261/4876526752, 109217843/100000000, 12159077/100000000⟩, ⟨1679448261/4876526752, 109355313/100000000, 151887/1250000⟩, ⟨1679448261/4876526752, 54708497/50000000, 6073673/50000000⟩, ⟨1679448261/4876526752, 54722301/50000000, 12145727/100000000⟩, ⟨1679448261/4876526752, 109456953/100000000, 6072501/50000000⟩], ⟨1679448261/4876526752, 109456953/100000000, 6072501/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip207.Node000
