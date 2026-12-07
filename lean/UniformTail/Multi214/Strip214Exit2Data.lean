module

public import UniformTail.RefinementReplay
public import UniformTail.Predecessor

/-! Generated from a branch rejected by disjoint moment bounds. -/

@[expose] public section
namespace Sharp.UniformTail.Strip214Exit2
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
def problem : StripProblem idx := ⟨⟨107/420, 43/168⟩, ⟨⟨⟨11361/8000, 9761/6400⟩, ⟨804197241/2000000000, 15637421589/32000000000⟩, ⟨114539150427/140000000000, 401595776779/420000000000⟩⟩, ⟨55044655165024084567/137816364484000000000, 2288990907/5000000000⟩, 29437244010763527528150656973530122361341763/9546009986095675560238974435680000000000000, ⟨-81936251439397162480092698914007769511126913/39026914163034246483558981408000000000000000, -72321464744465140424566037516422125730871/84114864889489789642287100800000000000000⟩, ⟨74158144343/142389264992, 214560875007/145881956336⟩, 258952554300284360393672129585221898327351/1595144655746542330486343750000000000000000, ⟨22707/16000, 16870859/20000000, -1099/31250⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid problem.p (problem.base k) := by cases k <;> decide +kernel
def state0 := problem.start

def history : List RefinementLink := []
abbrev final := state0
theorem checked : problem.replay state0 history final := by decide +kernel
theorem guarded : refinementGuards problem state0 history := rfl
def lastRadii : RefinementRadii := ⟨81771/50000, 64987/20000⟩
def lastSteps : NineSteps := ⟨[⟨74158144343/142389264992, 214560875007/145881956336, 140811/4000000⟩, ⟨74158144343/142389264992, 154376549/100000000, 211033/6250000⟩, ⟨74158144343/142389264992, 154973529/100000000, 3335083/100000000⟩, ⟨74158144343/142389264992, 77524279/50000000, 208213/6250000⟩, ⟨74158144343/142389264992, 77528271/50000000, 832741/25000000⟩, ⟨74158144343/142389264992, 969109/625000, 832729/25000000⟩, ⟨74158144343/142389264992, 7752877/5000000, 333091/10000000⟩, ⟨74158144343/142389264992, 155057551/100000000, 333091/10000000⟩], ⟨74158144343/142389264992, 155057551/100000000, 333091/10000000⟩⟩
theorem last_radii : problem.checkRadii final lastRadii := by decide +kernel
theorem last_geometry : lastSteps.check (problem.data final lastRadii) (problem.firstGeometry final lastRadii) := by decide +kernel
theorem impossible : ((problem.data final lastRadii).encloseMoments lastSteps.penultimate problem.base
    problem.seed final.moments.rho.hi (FixedIndex.absCeiling final.moments.beta)).feasible = false := by decide +kernel

end Sharp.UniformTail.Strip214Exit2
