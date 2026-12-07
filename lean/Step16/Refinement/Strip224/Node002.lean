module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip224.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨13/28, 7/15⟩
  | .rho => ⟨6148587041/4480000000, 322711361/234375000⟩
  | .gamma => ⟨14677896661/14000000000, 39573363977/37500000000⟩
  | .fourth => ⟨1291/615, 93/44⟩
def t : StripProblem Step16.step.index := ⟨⟨4/15, 15/56⟩, ⟨⟨⟨15361/12000, 139693/96000⟩, ⟨5054996251/20000000000, 14663758917/32000000000⟩, ⟨5419057577/8750000000, 66654049489/70000000000⟩⟩, ⟨83009375864722645365243/223508800000000000000000, 9675316699/20000000000⟩, 13380400637046514766321238579227042299890283087223/4142059612205233791392865798170112000000000000000, ⟨-695589700594921955288690718993662433795928003/362095090788591832067711529984000000000000000, 68724251160911114340452289667777816953857/439759460451930848741544084000000000000000⟩, ⟨69290163735/144627851248, 23240613483/19350633398⟩, 47470144978103625676388901342674417248416665533/160015900841800000000000000000000000000000000000, ⟨15259823/10000000, 16164471/20000000, 1686901/5000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨45101/25000, 311687/100000⟩
def last : NineSteps := ⟨[⟨69290163735/144627851248, 23240613483/19350633398, 5138781/100000000⟩, ⟨69290163735/144627851248, 140493763/100000000, 951601/20000000⟩, ⟨69290163735/144627851248, 71537637/50000000, 2303543/50000000⟩, ⟨69290163735/144627851248, 17933037/12500000, 45873/1000000⟩, ⟨69290163735/144627851248, 35879879/25000000, 4584369/100000000⟩, ⟨69290163735/144627851248, 143527457/100000000, 4583951/100000000⟩, ⟨69290163735/144627851248, 28705719/20000000, 4583891/100000000⟩, ⟨69290163735/144627851248, 71764379/50000000, 4583883/100000000⟩], ⟨69290163735/144627851248, 71764379/50000000, 4583883/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip224.Node002
