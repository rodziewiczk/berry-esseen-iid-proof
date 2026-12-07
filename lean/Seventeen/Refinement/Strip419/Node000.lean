module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip419.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨0, 1/420⟩
  | .rho => ⟨1, 2800023809801/2800000000000⟩
  | .gamma => ⟨-1/20000000000, 4000011397/840000000000⟩
  | .fourth => ⟨1, 176403/176399⟩
def t : StripProblem Seventeen.step.index := ⟨⟨419/840, 1/2⟩, ⟨⟨⟨1, 99361/96000⟩, ⟨0, 1517409239/80000000000⟩, ⟨3654392677/105000000000, 2172381137/30000000000⟩⟩, ⟨175817121020230217913847/358474072995840000000000, 10000000001/20000000000⟩, 30546767646331341321582825705080729448357337/26532357107502735210404639017600000000000000, ⟨-1574173885185390126996885566884801677983/16492412076315044908731719040000000000000, 6790741837/52500000000⟩, ⟨77883890553/79996402216, 9975464226/10000000001⟩, 1214255208714427836124653534184263935285660591/32125915252556706178164326400000000000000000000, ⟨1355459/10000000, 5603393/10000000, 586347/1000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨81771/50000, 39681/25000⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
def exitGeometry : GeometryExit := ⟨[], ⟨77883890553/79996402216, 9975464226/10000000001, 1214255208714427836124653534184263935285660591/32125915252556706178164326400000000000000000000⟩⟩
theorem stopped : exitGeometry.check (t.data state0 rays) (t.firstGeometry state0 rays) state0.moments.rho.lo state0.moments.gamma.hi := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.geometryExit s0 rays_ok stopped
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip419.Node000
