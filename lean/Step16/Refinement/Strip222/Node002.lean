module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip222.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨197/420, 33/70⟩
  | .rho => ⟨11603671130683/8400000000000, 970140954493/700000000000⟩
  | .gamma => ⟨371765643843/350000000000, 1496761131987/1400000000000⟩
  | .fourth => ⟨292827/137591, 8167/3811⟩
def t : StripProblem Step16.step.index := ⟨⟨37/140, 223/840⟩, ⟨⟨⟨15361/12000, 139693/96000⟩, ⟨5054996251/20000000000, 15164988753/32000000000⟩, ⟨5419057577/8750000000, 19247422309/20000000000⟩⟩, ⟨83009375864722645365243/223508800000000000000000, 9675316699/20000000000⟩, 13380400637046514766321238579227042299890283087223/4142059612205233791392865798170112000000000000000, ⟨-77953547383530071/40320000000000000, 68724251160911114340452289667777816953857/439759460451930848741544084000000000000000⟩, ⟨68773706951/144627851248, 23240613483/19350633398⟩, 1257215384406852293262500336252209265707249969391/4295950792726654400000000000000000000000000000000, ⟨1585639/1000000, 16164471/20000000, 1686901/5000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨45101/25000, 19631/6250⟩
def last : NineSteps := ⟨[⟨68773706951/144627851248, 23240613483/19350633398, 2694583/50000000⟩, ⟨68773706951/144627851248, 28052203/20000000, 249981/5000000⟩, ⟨68773706951/144627851248, 17868039/12500000, 4842531/100000000⟩, ⟨68773706951/144627851248, 71682053/50000000, 4820969/100000000⟩, ⟨68773706951/144627851248, 71713087/50000000, 4817651/100000000⟩, ⟨68773706951/144627851248, 71717729/50000000, 4817159/100000000⟩, ⟨68773706951/144627851248, 71718421/50000000, 963417/20000000⟩, ⟨68773706951/144627851248, 143437049/100000000, 2408537/50000000⟩], ⟨68773706951/144627851248, 143437049/100000000, 2408537/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip222.Node002
