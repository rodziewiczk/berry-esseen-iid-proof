module

public import UniformTail.RefinementReplay
public import UniformTail.Predecessor

/-! Generated from a branch rejected by disjoint moment bounds. -/

@[expose] public section
namespace Sharp.UniformTail.Strip212Exit1
open Sharp.ClusterSide Sharp.ConservationBudget BerryEsseen MeasureTheory
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cap : ℚ := 66563/156250
def idx : StripIndex := ⟨⟨18, RationalRoot.upper (19/18), RationalRoot.lower 18⟩, cap, fun _ => cap, by decide +kernel, by decide +kernel⟩
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨69/140, 52/105⟩
  | .rho => ⟨3999657377939/2800000000000, 3010101496837/2100000000000⟩
  | .gamma => ⟨793002961111/700000000000, 42754009169/37500000000⟩
  | .fourth => ⟨33883/14839, 19137/8321⟩
def problem : StripProblem idx := ⟨⟨53/210, 71/280⟩, ⟨⟨⟨11361/8000, 9761/6400⟩, ⟨5054996251/16000000000, 3484854711/8000000000⟩, ⟨20710511981/28000000000, 146183212537/140000000000⟩⟩, ⟨711859244714668009/1952200000000000000, 9487800821/20000000000⟩, 10067586932118088231477324471506692279687873047883/2836985731999053036531436442264864000000000000000, ⟨-158711560295179552729612223908751495709067/79181779532095728978419825280000000000000, -417095061916306983090913055646535431436333/3112140971878622568205092072000000000000000⟩, ⟨82957691429/147266889488, 99799484663/75902406568⟩, 10514994332973857908396163000686820031/35345429962975000000000000000000000000, ⟨13524881/10000000, 16870859/20000000, -1099/31250⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid problem.p (problem.base k) := by cases k <;> decide +kernel
def state0 := problem.start

def history : List RefinementLink := []
abbrev final := state0
theorem checked : problem.replay state0 history final := by decide +kernel
theorem guarded : refinementGuards problem state0 history := rfl
def lastRadii : RefinementRadii := ⟨224/125, 318913/100000⟩
def lastSteps : NineSteps := ⟨[⟨82957691429/147266889488, 92551330903/69608819536, 3175049/100000000⟩, ⟨82957691429/147266889488, 78453967/50000000, 2933237/100000000⟩, ⟨82957691429/147266889488, 79235117/50000000, 2834481/100000000⟩, ⟨82957691429/147266889488, 158638379/100000000, 2827591/100000000⟩, ⟨82957691429/147266889488, 158652947/100000000, 2826881/100000000⟩, ⟨82957691429/147266889488, 158654313/100000000, 1413409/50000000⟩, ⟨82957691429/147266889488, 79327219/50000000, 2826813/100000000⟩, ⟨82957691429/147266889488, 9915903/6250000, 706703/25000000⟩], ⟨82957691429/147266889488, 9915903/6250000, 706703/25000000⟩⟩
theorem last_radii : problem.checkRadii final lastRadii := by decide +kernel
theorem last_geometry : lastSteps.check (problem.data final lastRadii) (problem.firstGeometry final lastRadii) := by decide +kernel
theorem impossible : ((problem.data final lastRadii).encloseMoments lastSteps.penultimate problem.base
    problem.seed final.moments.rho.hi (FixedIndex.absCeiling final.moments.beta)).feasible = false := by decide +kernel

end Sharp.UniformTail.Strip212Exit1
