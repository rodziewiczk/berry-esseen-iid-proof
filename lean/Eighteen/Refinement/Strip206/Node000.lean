module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip206.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨71/140, 107/210⟩
  | .rho => ⟨2042173120807/1400000000000, 6148341721357/4200000000000⟩
  | .gamma => ⟨3295191075083/2800000000000, 115655309/97656250⟩
  | .fourth => ⟨34723/14559, 78447/32651⟩
def t : StripProblem Eighteen.step.index := ⟨⟨103/420, 69/280⟩, ⟨⟨⟨42083/32000, 7361/4000⟩, ⟨128312467/640000000, 9477695007/16000000000⟩, ⟨99062580451/140000000000, 16077626191/10000000000⟩⟩, ⟨11046740370193678361/37688320000000000000, 979696111/2000000000⟩, 2709742209141186517431398345719700421861408101/461069393662875824955878244633600000000000000, ⟨-1003370900261150628242253309258027484573289/337981203707339242510046208000000000000000, 623821358067133240868362639970508270011099/438903640512624305777983056000000000000000⟩, ⟨1679448261/4876526752, 84947321119/78375688880⟩, 6945345202811704464111256856071537330271/12924838370328576000000000000000000000000, ⟨27177259/10000000, 19038027/10000000, 12445109/5000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨30831/12500, 8209/2000⟩
def last : NineSteps := ⟨[⟨1679448261/4876526752, 84947321119/78375688880, 14480901/100000000⟩, ⟨1679448261/4876526752, 84947321119/78375688880, 12217227/100000000⟩, ⟨1679448261/4876526752, 54890453/50000000, 12126367/100000000⟩, ⟨1679448261/4876526752, 27604171/25000000, 12089367/100000000⟩, ⟨1679448261/4876526752, 22139451/20000000, 12072813/100000000⟩, ⟨1679448261/4876526752, 5541033/5000000, 12065523/100000000⟩, ⟨1679448261/4876526752, 110874817/100000000, 12062321/100000000⟩, ⟨1679448261/4876526752, 110898561/100000000, 3015229/25000000⟩], ⟨1679448261/4876526752, 110898561/100000000, 3015229/25000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip206.Node000
