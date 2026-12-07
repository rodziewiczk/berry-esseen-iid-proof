module

public import UniformTail.RefinementReplay
public import UniformTail.Predecessor

/-! Generated from a branch rejected by disjoint moment bounds. -/

@[expose] public section
namespace Sharp.UniformTail.Strip215Exit2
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
def problem : StripProblem idx := ⟨⟨43/168, 9/35⟩, ⟨⟨⟨11361/8000, 9761/6400⟩, ⟨804197241/2000000000, 15637421589/32000000000⟩, ⟨114539150427/140000000000, 401595776779/420000000000⟩⟩, ⟨55044655165024084567/137816364484000000000, 2288990907/5000000000⟩, 29437244010763527528150656973530122361341763/9546009986095675560238974435680000000000000, ⟨-81936251439397162480092698914007769511126913/39026914163034246483558981408000000000000000, -72321464744465140424566037516422125730871/84114864889489789642287100800000000000000⟩, ⟨74158144343/142389264992, 214560875007/145881956336⟩, 29311969941747635548170424398357988703039/177777758991331854447356160000000000000000, ⟨22707/16000, 16870859/20000000, -1099/31250⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid problem.p (problem.base k) := by cases k <;> decide +kernel
def state0 := problem.start

def history : List RefinementLink := []
abbrev final := state0
theorem checked : problem.replay state0 history final := by decide +kernel
theorem guarded : refinementGuards problem state0 history := rfl
def lastRadii : RefinementRadii := ⟨81771/50000, 64987/20000⟩
def lastSteps : NineSteps := ⟨[⟨74158144343/142389264992, 214560875007/145881956336, 3576863/100000000⟩, ⟨74158144343/142389264992, 38396727/25000000, 3428017/100000000⟩, ⟨74158144343/142389264992, 154146913/100000000, 3390151/100000000⟩, ⟨74158144343/142389264992, 77108577/50000000, 3386649/100000000⟩, ⟨74158144343/142389264992, 38556197/25000000, 211639/6250000⟩, ⟨74158144343/142389264992, 154225659/100000000, 3386177/100000000⟩, ⟨74158144343/142389264992, 154225757/100000000, 846543/25000000⟩, ⟨74158144343/142389264992, 154225767/100000000, 3386171/100000000⟩], ⟨74158144343/142389264992, 154225767/100000000, 3386171/100000000⟩⟩
theorem last_radii : problem.checkRadii final lastRadii := by decide +kernel
theorem last_geometry : lastSteps.check (problem.data final lastRadii) (problem.firstGeometry final lastRadii) := by decide +kernel
theorem impossible : ((problem.data final lastRadii).encloseMoments lastSteps.penultimate problem.base
    problem.seed final.moments.rho.hi (FixedIndex.absCeiling final.moments.beta)).feasible = false := by decide +kernel

end Sharp.UniformTail.Strip215Exit2
