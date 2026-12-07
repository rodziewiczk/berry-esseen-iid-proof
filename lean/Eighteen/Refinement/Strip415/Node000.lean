module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip415.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨1/105, 1/84⟩
  | .rho => ⟨820424113/820312500, 1680357172451/1680000000000⟩
  | .gamma => ⟨5000226767/262500000000, 1666784783/70000000000⟩
  | .fourth => ⟨2757/2756, 7059/7055⟩
def t : StripProblem Eighteen.step.index := ⟨⟨83/168, 52/105⟩, ⟨⟨⟨1, 99361/96000⟩, ⟨1517409239/160000000000, 4552227717/160000000000⟩, ⟨1036841729/30000000000, 108865811/1200000000⟩⟩, ⟨76806907592395807677363/158977600000000000000000, 9999550277/20000000000⟩, 479611834345953794968473152981739887850502319609/414736549168430445386636626780416000000000000000, ⟨-130434911255966705192981986971158199713456069/880533222783263278265108249856000000000000000, 24114431327/240000000000⟩, ⟨153725518907/159971215776, 160560442919/159992804432⟩, 184600468973110914254414862827012091718138507871/2786192233746022400000000000000000000000000000000, ⟨1376937/10000000, 372357/625000, 6020261/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨81169/50000, 161133/100000⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
def exitGeometry : GeometryExit := ⟨[], ⟨153725518907/159971215776, 160560442919/159992804432, 184600468973110914254414862827012091718138507871/2786192233746022400000000000000000000000000000000⟩⟩
theorem stopped : exitGeometry.check (t.data state0 rays) (t.firstGeometry state0 rays) state0.moments.rho.lo state0.moments.gamma.hi := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.geometryExit s0 rays_ok stopped
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip415.Node000
