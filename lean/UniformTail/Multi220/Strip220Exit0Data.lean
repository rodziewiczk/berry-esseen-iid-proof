module

public import UniformTail.RefinementReplay
public import UniformTail.Predecessor

/-! Generated from a branch rejected by disjoint moment bounds. -/

@[expose] public section
namespace Sharp.UniformTail.Strip220Exit0
open Sharp.ClusterSide Sharp.ConservationBudget BerryEsseen MeasureTheory
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cap : ℚ := 66563/156250
def idx : StripIndex := ⟨⟨18, RationalRoot.upper (19/18), RationalRoot.lower 18⟩, cap, fun _ => cap, by decide +kernel, by decide +kernel⟩
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨199/420, 10/21⟩
  | .rho => ⟨2920009771297/2100000000000, 292967925353/210000000000⟩
  | .gamma => ⟨1291287231779/1200000000000, 151628501111/140000000000⟩
  | .fourth => ⟨295203/136799, 741/341⟩
def problem : StripProblem idx := ⟨⟨11/42, 221/840⟩, ⟨⟨⟨132971/96000, 9761/6400⟩, ⟨2412591723/8000000000, 67762160219/160000000000⟩, ⟨303001280359/420000000000, 14007943933/14000000000⟩⟩, ⟨711859244714668009/1952200000000000000, 4767213923/10000000000⟩, 4709059336968784632171807141439881863828274307/1311656268416734194284381936192000000000000000, ⟨-22843689175451703192352694672989027322909363597/11941109268611942886981342377472000000000000000, 145112990430171342867048855050356509614579/2706087190101588024740559936000000000000000⟩, ⟨85063152437/148860964640, 49534201115/38137711384⟩, 102371451221964721175565467006181380279/325845371891975000000000000000000000000, ⟨13004921/10000000, 1338661/1600000, -428167/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid problem.p (problem.base k) := by cases k <;> decide +kernel
def state0 := problem.start

def history : List RefinementLink := []
abbrev final := state0
theorem checked : problem.replay state0 history final := by decide +kernel
theorem guarded : refinementGuards problem state0 history := rfl
def lastRadii : RefinementRadii := ⟨181609/100000, 317709/100000⟩
def lastSteps : NineSteps := ⟨[⟨85063152437/148860964640, 49534201115/38137711384, 3358309/100000000⟩, ⟨85063152437/148860964640, 2370529/1562500, 1543743/50000000⟩, ⟨85063152437/148860964640, 153299369/100000000, 2992453/100000000⟩, ⟨85063152437/148860964640, 153472011/100000000, 746283/25000000⟩, ⟨85063152437/148860964640, 76743987/50000000, 1492181/50000000⟩, ⟨85063152437/148860964640, 76744767/50000000, 298429/10000000⟩, ⟨85063152437/148860964640, 153489683/100000000, 2984283/100000000⟩, ⟨85063152437/148860964640, 153489697/100000000, 1492141/50000000⟩], ⟨85063152437/148860964640, 153489697/100000000, 1492141/50000000⟩⟩
theorem last_radii : problem.checkRadii final lastRadii := by decide +kernel
theorem last_geometry : lastSteps.check (problem.data final lastRadii) (problem.firstGeometry final lastRadii) := by decide +kernel
theorem impossible : ((problem.data final lastRadii).encloseMoments lastSteps.penultimate problem.base
    problem.seed final.moments.rho.hi (FixedIndex.absCeiling final.moments.beta)).feasible = false := by decide +kernel

end Sharp.UniformTail.Strip220Exit0
