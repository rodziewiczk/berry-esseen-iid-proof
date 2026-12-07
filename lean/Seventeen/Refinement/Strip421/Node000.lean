module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip421.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨-1/210, -1/420⟩
  | .rho => ⟨2800023809521/2800000000000, 840028571881/840000000000⟩
  | .gamma => ⟨-6666742287/700000000000, -4000011313/840000000000⟩
  | .fourth => ⟨176403/176399, 44103/44099⟩
def t : StripProblem Seventeen.step.index := ⟨⟨421/840, 211/420⟩, ⟨⟨⟨1, 99361/96000⟩, ⟨0, 1517409239/160000000000⟩, ⟨1662402797/35000000000, 100957433/1875000000⟩⟩, ⟨527451363060690653741541/1061774186076160000000000, 10000000001/20000000000⟩, 14902919742377869513966594932648161773316839/12957662773431568358569707427200000000000000, ⟨-348409569300207657277100180203396376894411/5265897552896421229137821001600000000000000, 8767023133/70000000000⟩, ⟨158097231321/160000000016, 9975464226/10000000001⟩, 1602844232726658614829095672761343559148786885679/124291222946736661354384557277184000000000000000000, ⟨1231371/10000000, 2646361/5000000, 88951/156250⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨81771/50000, 39079/25000⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
def exitGeometry : GeometryExit := ⟨[], ⟨158097005129/159999546496, 1246931261/1249996457, 1602844232726658614829095672761343559148786885679/124291222946736661354384557277184000000000000000000⟩⟩
theorem stopped : exitGeometry.check (t.data state0 rays) (t.firstGeometry state0 rays) state0.moments.rho.lo state0.moments.gamma.hi := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.geometryExit s0 rays_ok stopped
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip421.Node000
