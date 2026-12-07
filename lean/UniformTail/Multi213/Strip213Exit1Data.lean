module

public import UniformTail.RefinementReplay
public import UniformTail.Predecessor

/-! Generated from a branch rejected by disjoint moment bounds. -/

@[expose] public section
namespace Sharp.UniformTail.Strip213Exit1
open Sharp.ClusterSide Sharp.ConservationBudget BerryEsseen MeasureTheory
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cap : ℚ := 66563/156250
def idx : StripIndex := ⟨⟨18, RationalRoot.upper (19/18), RationalRoot.lower 18⟩, cap, fun _ => cap, by decide +kernel, by decide +kernel⟩
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨103/210, 69/140⟩
  | .rho => ⟨1992982383571/1400000000000, 3999657378219/2800000000000⟩
  | .gamma => ⟨2363863840867/2100000000000, 793002961181/700000000000⟩
  | .fourth => ⟨75927/33491, 33883/14839⟩
def problem : StripProblem idx := ⟨⟨71/280, 107/420⟩, ⟨⟨⟨11361/8000, 9761/6400⟩, ⟨5054996251/16000000000, 3484854711/8000000000⟩, ⟨20710511981/28000000000, 85149763507/84000000000⟩⟩, ⟨711859244714668009/1952200000000000000, 9487800821/20000000000⟩, 9897087714678615999536970755407758019816769252939/2836985731999053036531436442264864000000000000000, ⟨-158711560295179552729612223908751495709067/79181779532095728978419825280000000000000, -266072630115067682818584829383883022381561/1546092337437335522103079458816000000000000⟩, ⟨82957691429/147266889488, 99799484663/75902406568⟩, 95618685271089721175565467006181380279/319092605941100000000000000000000000000, ⟨6775307/5000000, 16870859/20000000, -1099/31250⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid problem.p (problem.base k) := by cases k <;> decide +kernel
def state0 := problem.start

def history : List RefinementLink := []
abbrev final := state0
theorem checked : problem.replay state0 history final := by decide +kernel
theorem guarded : refinementGuards problem state0 history := rfl
def lastRadii : RefinementRadii := ⟨224/125, 318913/100000⟩
def lastSteps : NineSteps := ⟨[⟨82957691429/147266889488, 92980159639/69716367392, 101529/3125000⟩, ⟨82957691429/147266889488, 2438267/1562500, 749927/25000000⟩, ⟨82957691429/147266889488, 157580591/100000000, 2903627/100000000⟩, ⟨82957691429/147266889488, 19718393/12500000, 362087/12500000⟩, ⟨82957691429/147266889488, 78880967/50000000, 723993/25000000⟩, ⟨82957691429/147266889488, 157763347/100000000, 2895907/100000000⟩, ⟨82957691429/147266889488, 78881739/50000000, 2895901/100000000⟩, ⟨82957691429/147266889488, 157763491/100000000, 2895901/100000000⟩], ⟨82957691429/147266889488, 157763491/100000000, 2895901/100000000⟩⟩
theorem last_radii : problem.checkRadii final lastRadii := by decide +kernel
theorem last_geometry : lastSteps.check (problem.data final lastRadii) (problem.firstGeometry final lastRadii) := by decide +kernel
theorem impossible : ((problem.data final lastRadii).encloseMoments lastSteps.penultimate problem.base
    problem.seed final.moments.rho.hi (FixedIndex.absCeiling final.moments.beta)).feasible = false := by decide +kernel

end Sharp.UniformTail.Strip213Exit1
