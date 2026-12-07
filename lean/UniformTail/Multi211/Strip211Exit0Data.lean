module

public import UniformTail.RefinementReplay
public import UniformTail.Predecessor

/-! Generated from a branch rejected by disjoint moment bounds. -/

@[expose] public section
namespace Sharp.UniformTail.Strip211Exit0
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
def problem : StripProblem idx := ⟨⟨211/840, 53/210⟩, ⟨⟨⟨42083/32000, 139693/96000⟩, ⟨24860454839/80000000000, 14663758917/32000000000⟩, ⟨46174510891/60000000000, 20416689561/20000000000⟩⟩, ⟨86075734316437531965363/223508800000000000000000, 1188112279/2500000000⟩, 510538932239142887563350224997062451213596680033/170047804365322431672974750631936000000000000000, ⟨-3444762135678570885208062122958495675231769817/1835820720706943151135671278464000000000000000, -3498806689378377532443478081954055918988130843/8843729100632626653536667284736000000000000000⟩, ⟨74437345175/144627851248, 99245274879/76039185856⟩, 889470914991534084604307137506568489440610699871/4156854043799782400000000000000000000000000000000, ⟨12519571/10000000, 16870859/20000000, -1099/31250⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid problem.p (problem.base k) := by cases k <;> decide +kernel
def state0 := problem.start

def history : List RefinementLink := []
abbrev final := state0
theorem checked : problem.replay state0 history final := by decide +kernel
theorem guarded : refinementGuards problem state0 history := rfl
def lastRadii : RefinementRadii := ⟨42391/25000, 154639/50000⟩
def lastSteps : NineSteps := ⟨[⟨74437345175/144627851248, 35379831/25000000, 2587339/100000000⟩, ⟨74437345175/144627851248, 4011943/2500000, 1201399/50000000⟩, ⟨74437345175/144627851248, 20185859/12500000, 2331797/100000000⟩, ⟨74437345175/144627851248, 80796147/50000000, 581921/25000000⟩, ⟨74437345175/144627851248, 161600261/100000000, 29091/1250000⟩, ⟨74437345175/144627851248, 40400237/25000000, 145453/6250000⟩, ⟨74437345175/144627851248, 32320201/20000000, 1163623/50000000⟩, ⟨74437345175/144627851248, 161601009/100000000, 465449/20000000⟩], ⟨74437345175/144627851248, 161601009/100000000, 465449/20000000⟩⟩
theorem last_radii : problem.checkRadii final lastRadii := by decide +kernel
theorem last_geometry : lastSteps.check (problem.data final lastRadii) (problem.firstGeometry final lastRadii) := by decide +kernel
theorem impossible : ((problem.data final lastRadii).encloseMoments lastSteps.penultimate problem.base
    problem.seed final.moments.rho.hi (FixedIndex.absCeiling final.moments.beta)).feasible = false := by decide +kernel

end Sharp.UniformTail.Strip211Exit0
