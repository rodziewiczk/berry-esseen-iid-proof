module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip223.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨7/15, 197/420⟩
  | .rho => ⟨8261410841/6000000000, 11603671131523/8400000000000⟩
  | .gamma => ⟨158293455893/150000000000, 185882821939/175000000000⟩
  | .fourth => ⟨93/44, 292827/137591⟩
def t : StripProblem Step16.step.index := ⟨⟨223/840, 4/15⟩, ⟨⟨⟨15361/12000, 139693/96000⟩, ⟨5054996251/20000000000, 15164988753/32000000000⟩, ⟨5419057577/8750000000, 8414904167/8750000000⟩⟩, ⟨83009375864722645365243/223508800000000000000000, 9675316699/20000000000⟩, 13380400637046514766321238579227042299890283087223/4142059612205233791392865798170112000000000000000, ⟨-77953547383530071/40320000000000000, 68724251160911114340452289667777816953857/439759460451930848741544084000000000000000⟩, ⟨69290163735/144627851248, 23240613483/19350633398⟩, 25907874939237214148214292576575699300147958559/87922883272294400000000000000000000000000000000, ⟨1585639/1000000, 16164471/20000000, 1686901/5000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨45101/25000, 19631/6250⟩
def last : NineSteps := ⟨[⟨69290163735/144627851248, 23240613483/19350633398, 135729/2500000⟩, ⟨69290163735/144627851248, 8721923/6250000, 2517237/50000000⟩, ⟨69290163735/144627851248, 8886273/6250000, 4881757/100000000⟩, ⟨69290163735/144627851248, 1782429/1250000, 2430231/50000000⟩, ⟨69290163735/144627851248, 142656147/100000000, 4857161/100000000⟩, ⟨69290163735/144627851248, 3566637/2500000, 2428333/50000000⟩, ⟨69290163735/144627851248, 28533377/20000000, 303537/6250000⟩, ⟨69290163735/144627851248, 17833387/12500000, 4856581/100000000⟩], ⟨69290163735/144627851248, 17833387/12500000, 4856581/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip223.Node002
