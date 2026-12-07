module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip414.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨1/84, 1/70⟩
  | .rho => ⟨1680357172283/1680000000000, 12503826987/12500000000⟩
  | .gamma => ⟨208348097/8750000000, 5714868897/200000000000⟩
  | .fourth => ⟨7059/7055, 4903/4899⟩
def t : StripProblem Eighteen.step.index := ⟨⟨69/140, 83/168⟩, ⟨⟨⟨1, 99361/96000⟩, ⟨1517409239/160000000000, 1517409239/40000000000⟩, ⟨1036841729/30000000000, 3593016199/35000000000⟩⟩, ⟨76806907592395807677363/158977600000000000000000, 9999550277/20000000000⟩, 643829158797701505009758521655908241161900775431/555839611665476271238081190436096000000000000000, ⟨-143823458719158153078263248592487595152869893/880533222783263278265108249856000000000000000, 24114431327/240000000000⟩, ⟨37897967389/39983807056, 160560442919/159992804432⟩, 184458303413288514254414862827012091718138507871/2786050068186200000000000000000000000000000000000, ⟨37453/250000, 6183613/10000000, 154633/250000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨81169/50000, 81771/50000⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
def last : NineSteps := ⟨[⟨94999851/100000000, 160560442919/159992804432, 23893/50000000⟩, ⟨49152327/50000000, 25230047/25000000, 22671/50000000⟩, ⟨49155391/50000000, 25231587/25000000, 44763/100000000⟩, ⟨24577771/25000000, 100926657/100000000, 1119/2500000⟩, ⟨49155543/50000000, 100926659/100000000, 1119/2500000⟩, ⟨49155543/50000000, 100926659/100000000, 1119/2500000⟩, ⟨49155543/50000000, 100926659/100000000, 1119/2500000⟩, ⟨49155543/50000000, 100926659/100000000, 1119/2500000⟩], ⟨49155543/50000000, 100926659/100000000, 1119/2500000⟩⟩
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem impossible : ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).feasible = false := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit s0 rays_ok last_ok impossible
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip414.Node000
