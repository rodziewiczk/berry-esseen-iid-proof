module

public import UniformTail.RefinementReplay
public import UniformTail.Predecessor

/-! Generated from a branch rejected by disjoint moment bounds. -/

@[expose] public section
namespace Sharp.UniformTail.Strip211Exit1
open Sharp.ClusterSide Sharp.ConservationBudget BerryEsseen MeasureTheory
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cap : ℚ := 66563/156250
def idx : StripIndex := ⟨⟨18, RationalRoot.upper (19/18), RationalRoot.lower 18⟩, cap, fun _ => cap, by decide +kernel, by decide +kernel⟩
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨52/105, 209/420⟩
  | .rho => ⟨3010101496627/2100000000000, 6041099660207/4200000000000⟩
  | .gamma => ⟨171016036661/150000000000, 458954595449/400000000000⟩
  | .fourth => ⟨19137/8321, 307443/132719⟩
def problem : StripProblem idx := ⟨⟨211/840, 53/210⟩, ⟨⟨⟨11361/8000, 9761/6400⟩, ⟨5054996251/16000000000, 3484854711/8000000000⟩, ⟨53057453751/70000000000, 146183212537/140000000000⟩⟩, ⟨711859244714668009/1952200000000000000, 9487800821/20000000000⟩, 10067586932118088231477324471506692279687873047883/2836985731999053036531436442264864000000000000000, ⟨-1577496495550660077281934538040566249401799/791817795320957289784198252800000000000000, -417095061916306983090913055646535431436333/3112140971878622568205092072000000000000000⟩, ⟨82957691429/147266889488, 99799484663/75902406568⟩, 93646448866389721175565467006181380279/317120369536400000000000000000000000000, ⟨13575043/10000000, 16870859/20000000, -1099/31250⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid problem.p (problem.base k) := by cases k <;> decide +kernel
def state0 := problem.start

def history : List RefinementLink := []
abbrev final := state0
theorem checked : problem.replay state0 history final := by decide +kernel
theorem guarded : refinementGuards problem state0 history := rfl
def lastRadii : RefinementRadii := ⟨224/125, 318913/100000⟩
def lastSteps : NineSteps := ⟨[⟨82957691429/147266889488, 30812405965/23166861072, 3139919/100000000⟩, ⟨82957691429/147266889488, 15760993/10000000, 2902761/100000000⟩, ⟨82957691429/147266889488, 159184717/100000000, 2802709/100000000⟩, ⟨82957691429/147266889488, 39838367/25000000, 2795857/100000000⟩, ⟨82957691429/147266889488, 31873579/20000000, 559031/20000000⟩, ⟨82957691429/147266889488, 31873847/20000000, 1397547/50000000⟩, ⟨82957691429/147266889488, 39842339/25000000, 174693/6250000⟩, ⟨82957691429/147266889488, 159369367/100000000, 2795087/100000000⟩], ⟨82957691429/147266889488, 159369367/100000000, 2795087/100000000⟩⟩
theorem last_radii : problem.checkRadii final lastRadii := by decide +kernel
theorem last_geometry : lastSteps.check (problem.data final lastRadii) (problem.firstGeometry final lastRadii) := by decide +kernel
theorem impossible : ((problem.data final lastRadii).encloseMoments lastSteps.penultimate problem.base
    problem.seed final.moments.rho.hi (FixedIndex.absCeiling final.moments.beta)).feasible = false := by decide +kernel

end Sharp.UniformTail.Strip211Exit1
