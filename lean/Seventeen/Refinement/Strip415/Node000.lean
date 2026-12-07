module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip415.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨1/105, 1/84⟩
  | .rho => ⟨820424113/820312500, 1680357172451/1680000000000⟩
  | .gamma => ⟨5000226767/262500000000, 1666784783/70000000000⟩
  | .fourth => ⟨2757/2756, 7059/7055⟩
def t : StripProblem Seventeen.step.index := ⟨⟨83/168, 52/105⟩, ⟨⟨⟨1, 99361/96000⟩, ⟨0, 4552227717/160000000000⟩, ⟨282528387/10000000000, 108865811/1200000000⟩⟩, ⟨76806907592395807677363/158977600000000000000000, 10000000001/20000000000⟩, 644170176766121765179319804338412118917353630961/556011994825333517250395704884096000000000000000, ⟨-45723860300785061278342384676665203942254327/293511074261087759421702749952000000000000000, 6790741837/52500000000⟩, ⟨153434917291/159971215776, 9975464226/10000000001⟩, 184600468973110914254414862827012091718138507871/2786192233746022400000000000000000000000000000000, ⟨74233/500000, 6045601/10000000, 1524297/2500000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨164747/100000, 161133/100000⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
def last : NineSteps := ⟨[⟨153434917291/159971215776, 9975464226/10000000001, 28909/100000000⟩, ⟨49323437/50000000, 50393499/50000000, 107/390625⟩, ⟨49325279/50000000, 50395349/50000000, 3377/12500000⟩, ⟨394603/400000, 50395447/50000000, 5403/20000000⟩, ⟨394603/400000, 50395447/50000000, 5403/20000000⟩, ⟨394603/400000, 50395447/50000000, 5403/20000000⟩, ⟨394603/400000, 50395447/50000000, 5403/20000000⟩, ⟨394603/400000, 50395447/50000000, 5403/20000000⟩], ⟨394603/400000, 50395447/50000000, 5403/20000000⟩⟩
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem impossible : ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).feasible = false := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit s0 rays_ok last_ok impossible
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip415.Node000
