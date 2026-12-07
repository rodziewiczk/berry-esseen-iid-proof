module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip416.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨1/140, 1/105⟩
  | .rho => ⟨2800214292007/2800000000000, 210028572949/210000000000⟩
  | .gamma => ⟨5000127533/350000000000, 20000907173/1050000000000⟩
  | .fourth => ⟨19603/19599, 2757/2756⟩
def t : StripProblem Seventeen.step.index := ⟨⟨52/105, 139/280⟩, ⟨⟨⟨1, 99361/96000⟩, ⟨0, 4552227717/160000000000⟩, ⟨282528387/10000000000, 108865811/1200000000⟩⟩, ⟨76806907592395807677363/158977600000000000000000, 10000000001/20000000000⟩, 644170176766121765179319804338412118917353630961/556011994825333517250395704884096000000000000000, ⟨-11809761645299545154014572550634896233931/82462060381575224543658595200000000000000, 6790741837/52500000000⟩, ⟨153434917291/159971215776, 9975464226/10000000001⟩, 6841149710603930157570920845444892285856981773/103196400257748800000000000000000000000000000000, ⟨74233/500000, 1494243/2500000, 1524297/2500000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨164747/100000, 161133/100000⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
def last : NineSteps := ⟨[⟨153434917291/159971215776, 9975464226/10000000001, 7437/50000000⟩, ⟨98965121/100000000, 100629741/100000000, 881/6250000⟩, ⟨98967073/100000000, 100631699/100000000, 13901/100000000⟩, ⟨98967171/100000000, 100631799/100000000, 13901/100000000⟩, ⟨98967171/100000000, 100631799/100000000, 13901/100000000⟩, ⟨98967171/100000000, 100631799/100000000, 13901/100000000⟩, ⟨98967171/100000000, 100631799/100000000, 13901/100000000⟩, ⟨98967171/100000000, 100631799/100000000, 13901/100000000⟩], ⟨98967171/100000000, 100631799/100000000, 13901/100000000⟩⟩
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem impossible : ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).feasible = false := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit s0 rays_ok last_ok impossible
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip416.Node000
