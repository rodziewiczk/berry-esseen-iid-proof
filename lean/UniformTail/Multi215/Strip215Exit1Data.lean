module

public import UniformTail.RefinementReplay
public import UniformTail.Predecessor

/-! Generated from a branch rejected by disjoint moment bounds. -/

@[expose] public section
namespace Sharp.UniformTail.Strip215Exit1
open Sharp.ClusterSide Sharp.ConservationBudget BerryEsseen MeasureTheory
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cap : ℚ := 66563/156250
def idx : StripIndex := ⟨⟨18, RationalRoot.upper (19/18), RationalRoot.lower 18⟩, cap, fun _ => cap, by decide +kernel, by decide +kernel⟩
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨17/35, 41/84⟩
  | .rho => ⟨123716595243/87500000000, 476686763527/336000000000⟩
  | .gamma => ⟨388963667991/350000000000, 313171800693/280000000000⟩
  | .fourth => ⟨523/234, 12099/5375⟩
def problem : StripProblem idx := ⟨⟨43/168, 9/35⟩, ⟨⟨⟨11361/8000, 9761/6400⟩, ⟨5054996251/16000000000, 3484854711/8000000000⟩, ⟨20710511981/28000000000, 85149763507/84000000000⟩⟩, ⟨711859244714668009/1952200000000000000, 9487800821/20000000000⟩, 9897087714678615999536970755407758019816769252939/2836985731999053036531436442264864000000000000000, ⟨-158711560295179552729612223908751495709067/79181779532095728978419825280000000000000, -266072630115067682818584829383883022381561/1546092337437335522103079458816000000000000⟩, ⟨82957691429/147266889488, 99799484663/75902406568⟩, 10841318472398857908396163000686820031/35671754102400000000000000000000000000, ⟨168739/125000, 16870859/20000000, -1099/31250⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid problem.p (problem.base k) := by cases k <;> decide +kernel
def state0 := problem.start

def history : List RefinementLink := []
abbrev final := state0
theorem checked : problem.replay state0 history final := by decide +kernel
theorem guarded : refinementGuards problem state0 history := rfl
def lastRadii : RefinementRadii := ⟨224/125, 318913/100000⟩
def lastSteps : NineSteps := ⟨[⟨82957691429/147266889488, 93139917383/69929410480, 3342187/100000000⟩, ⟨82957691429/147266889488, 77274939/50000000, 308183/10000000⟩, ⟨82957691429/147266889488, 78030669/50000000, 2988127/100000000⟩, ⟨82957691429/147266889488, 156227787/100000000, 2981059/100000000⟩, ⟨82957691429/147266889488, 156243047/100000000, 298031/10000000⟩, ⟨82957691429/147266889488, 156244539/100000000, 37253/1250000⟩, ⟨82957691429/147266889488, 78122341/50000000, 1490117/50000000⟩, ⟨82957691429/147266889488, 31248939/20000000, 2980233/100000000⟩], ⟨82957691429/147266889488, 31248939/20000000, 2980233/100000000⟩⟩
theorem last_radii : problem.checkRadii final lastRadii := by decide +kernel
theorem last_geometry : lastSteps.check (problem.data final lastRadii) (problem.firstGeometry final lastRadii) := by decide +kernel
theorem impossible : ((problem.data final lastRadii).encloseMoments lastSteps.penultimate problem.base
    problem.seed final.moments.rho.hi (FixedIndex.absCeiling final.moments.beta)).feasible = false := by decide +kernel

end Sharp.UniformTail.Strip215Exit1
