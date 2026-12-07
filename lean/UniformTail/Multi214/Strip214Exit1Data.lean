module

public import UniformTail.RefinementReplay
public import UniformTail.Predecessor

/-! Generated from a branch rejected by disjoint moment bounds. -/

@[expose] public section
namespace Sharp.UniformTail.Strip214Exit1
open Sharp.ClusterSide Sharp.ConservationBudget BerryEsseen MeasureTheory
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cap : ℚ := 66563/156250
def idx : StripIndex := ⟨⟨18, RationalRoot.upper (19/18), RationalRoot.lower 18⟩, cap, fun _ => cap, by decide +kernel, by decide +kernel⟩
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨41/84, 103/210⟩
  | .rho => ⟨2383433817467/1680000000000, 1992982383711/1400000000000⟩
  | .gamma => ⟨62634360133/56000000000, 2363863841077/2100000000000⟩
  | .fourth => ⟨12099/5375, 75927/33491⟩
def problem : StripProblem idx := ⟨⟨107/420, 43/168⟩, ⟨⟨⟨11361/8000, 9761/6400⟩, ⟨5054996251/16000000000, 3484854711/8000000000⟩, ⟨20710511981/28000000000, 85149763507/84000000000⟩⟩, ⟨711859244714668009/1952200000000000000, 9487800821/20000000000⟩, 9897087714678615999536970755407758019816769252939/2836985731999053036531436442264864000000000000000, ⟨-158711560295179552729612223908751495709067/79181779532095728978419825280000000000000, -266072630115067682818584829383883022381561/1546092337437335522103079458816000000000000⟩, ⟨82957691429/147266889488, 99799484663/75902406568⟩, 96597657689364721175565467006181380279/320071578359375000000000000000000000000, ⟨168739/125000, 16870859/20000000, -1099/31250⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid problem.p (problem.base k) := by cases k <;> decide +kernel
def state0 := problem.start

def history : List RefinementLink := []
abbrev final := state0
theorem checked : problem.replay state0 history final := by decide +kernel
theorem guarded : refinementGuards problem state0 history := rfl
def lastRadii : RefinementRadii := ⟨224/125, 318913/100000⟩
def lastSteps : NineSteps := ⟨[⟨82957691429/147266889488, 93095526431/69823230000, 3281659/100000000⟩, ⟨82957691429/147266889488, 155365387/100000000, 3027849/100000000⟩, ⟨82957691429/147266889488, 156881257/100000000, 183329/6250000⟩, ⟨82957691429/147266889488, 39261693/25000000, 2926319/100000000⟩, ⟨82957691429/147266889488, 39265413/25000000, 292559/10000000⟩, ⟨82957691429/147266889488, 78531543/50000000, 731381/25000000⟩, ⟨82957691429/147266889488, 7853161/5000000, 2925517/100000000⟩, ⟨82957691429/147266889488, 157063233/100000000, 2925517/100000000⟩], ⟨82957691429/147266889488, 157063233/100000000, 2925517/100000000⟩⟩
theorem last_radii : problem.checkRadii final lastRadii := by decide +kernel
theorem last_geometry : lastSteps.check (problem.data final lastRadii) (problem.firstGeometry final lastRadii) := by decide +kernel
theorem impossible : ((problem.data final lastRadii).encloseMoments lastSteps.penultimate problem.base
    problem.seed final.moments.rho.hi (FixedIndex.absCeiling final.moments.beta)).feasible = false := by decide +kernel

end Sharp.UniformTail.Strip214Exit1
