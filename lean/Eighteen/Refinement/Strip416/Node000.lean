module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip416.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨1/140, 1/105⟩
  | .rho => ⟨2800214292007/2800000000000, 210028572949/210000000000⟩
  | .gamma => ⟨5000127533/350000000000, 20000907173/1050000000000⟩
  | .fourth => ⟨19603/19599, 2757/2756⟩
def t : StripProblem Eighteen.step.index := ⟨⟨52/105, 139/280⟩, ⟨⟨⟨1, 99361/96000⟩, ⟨1517409239/160000000000, 4552227717/160000000000⟩, ⟨1036841729/30000000000, 108865811/1200000000⟩⟩, ⟨76806907592395807677363/158977600000000000000000, 9999550277/20000000000⟩, 95909380910453699733530484075601623498931802213/82947309833686089077327325356083200000000000000, ⟨-744867372752619821176215108014012301773/5497470692105014969577239680000000000000, 24114431327/240000000000⟩, ⟨153725518907/159971215776, 160560442919/159992804432⟩, 6841149710603930157570920845444892285856981773/103196400257748800000000000000000000000000000000, ⟨1376937/10000000, 2944533/5000000, 6020261/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨81169/50000, 161133/100000⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
def exitGeometry : GeometryExit := ⟨[], ⟨153725518907/159971215776, 160560442919/159992804432, 6841149710603930157570920845444892285856981773/103196400257748800000000000000000000000000000000⟩⟩
theorem stopped : exitGeometry.check (t.data state0 rays) (t.firstGeometry state0 rays) state0.moments.rho.lo state0.moments.gamma.hi := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.geometryExit s0 rays_ok stopped
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip416.Node000
