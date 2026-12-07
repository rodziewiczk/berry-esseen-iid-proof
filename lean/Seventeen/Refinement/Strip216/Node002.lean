module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip216.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨29/60, 17/35⟩
  | .rho => ⟨338193233633/240000000000, 494866381007/350000000000⟩
  | .gamma => ⟨662526713047/600000000000, 194481834013/175000000000⟩
  | .fourth => ⟨6123/2759, 523/234⟩
def t : StripProblem Seventeen.step.index := ⟨⟨9/35, 31/120⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨20172473881/80000000000, 2818107487/5000000000⟩, ⟨33586574533/52500000000, 8187876911/6000000000⟩⟩, ⟨108304667397543412289/326037500000000000000, 4838433089/10000000000⟩, 21877703320318171777588259003786877319921393479/5016040394927544357832300013900800000000000000, ⟨-4099210323199887858873313579602739518644429/1714612675467798315784776852000000000000000, 140614159630553218617204562861331271033438263/236657154573371113830565599744000000000000000⟩, ⟨1055525562/2829995213, 13261438879/11059275632⟩, 77732732072819817379563768376563474024311/183301840893652343750000000000000000000000, ⟨610439/312500, -3241889/10000000, 29008279/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨205697/100000, 358659/100000⟩
def last : NineSteps := ⟨[⟨1055525562/2829995213, 13261438879/11059275632, 4148399/50000000⟩, ⟨1055525562/2829995213, 32789227/25000000, 913649/12500000⟩, ⟨1055525562/2829995213, 134259379/100000000, 7146723/100000000⟩, ⟨1055525562/2829995213, 33737297/25000000, 1776553/25000000⟩, ⟨1055525562/2829995213, 135104381/100000000, 1419443/20000000⟩, ⟨1055525562/2829995213, 67569521/50000000, 7095199/100000000⟩, ⟨1055525562/2829995213, 135146783/100000000, 7094749/100000000⟩, ⟨1055525562/2829995213, 4223391/3125000, 886831/12500000⟩], ⟨1055525562/2829995213, 4223391/3125000, 886831/12500000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip216.Node002
