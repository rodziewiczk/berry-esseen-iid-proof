module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip417.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨1/210, 1/140⟩
  | .rho => ⟨840028571797/840000000000, 2800214292287/2800000000000⟩
  | .gamma => ⟨6666742217/700000000000, 312507973/21875000000⟩
  | .fourth => ⟨44103/44099, 19603/19599⟩
def t : StripProblem Eighteen.step.index := ⟨⟨139/280, 209/420⟩, ⟨⟨⟨1, 99361/96000⟩, ⟨1517409239/160000000000, 1517409239/80000000000⟩, ⟨94356991/2000000000, 2172381137/30000000000⟩⟩, ⟨18478551157675807677363/37932745772800000000000, 9999550277/20000000000⟩, 5236169015767914194005210719190703047656067/4545676563569293129014034016640000000000000, ⟨-9875831304206580144740120932628237591923/82462060381575224543658595200000000000000, 24114431327/240000000000⟩, ⟨78014964913/79996402216, 160560442919/159992804432⟩, 8051906149390406923094926747968735238138507871/158634378272487698990814310400000000000000000000, ⟨314451/2500000, 5655983/10000000, 5839257/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨81169/50000, 39681/25000⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
def exitGeometry : GeometryExit := ⟨[], ⟨78014964913/79996402216, 160560442919/159992804432, 8051906149390406923094926747968735238138507871/158634378272487698990814310400000000000000000000⟩⟩
theorem stopped : exitGeometry.check (t.data state0 rays) (t.firstGeometry state0 rays) state0.moments.rho.lo state0.moments.gamma.hi := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.geometryExit s0 rays_ok stopped
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip417.Node000
