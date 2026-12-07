module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip418.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨1/420, 1/210⟩
  | .rho => ⟨2800023809521/2800000000000, 840028571881/840000000000⟩
  | .gamma => ⟨4000011313/840000000000, 6666742287/700000000000⟩
  | .fourth => ⟨176403/176399, 44103/44099⟩
def t : StripProblem Seventeen.step.index := ⟨⟨209/420, 419/840⟩, ⟨⟨⟨1, 99361/96000⟩, ⟨0, 1517409239/80000000000⟩, ⟨3654392677/105000000000, 2172381137/30000000000⟩⟩, ⟨684390783617622506569/1395944346880000000000, 10000000001/20000000000⟩, 64627222870810450132030324642084201999507/56119463747769050975481901440000000000000, ⟨-3071801023711370269402787058490334121529/27487353460525074847886198400000000000000, 6790741837/52500000000⟩, ⟨77883890553/79996402216, 9975464226/10000000001⟩, 8278296983466754794773983555512668365073399/214838615396494590278614016000000000000000000, ⟨1355459/10000000, 5673611/10000000, 1474417/2500000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨81771/50000, 39681/25000⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
def exitGeometry : GeometryExit := ⟨[], ⟨77883890553/79996402216, 9975464226/10000000001, 8278296983466754794773983555512668365073399/214838615396494590278614016000000000000000000⟩⟩
theorem stopped : exitGeometry.check (t.data state0 rays) (t.firstGeometry state0 rays) state0.moments.rho.lo state0.moments.gamma.hi := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.geometryExit s0 rays_ok stopped
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip418.Node000
