module

public import UniformTail.RefinementReplay
public import UniformTail.Predecessor

/-! Generated from a branch rejected by disjoint moment bounds. -/

@[expose] public section
namespace Sharp.UniformTail.Wing166To178
open Sharp.ClusterSide Sharp.ConservationBudget BerryEsseen MeasureTheory
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cap : ℚ := 66563/156250
def idx : StripIndex := ⟨⟨18, RationalRoot.upper (19/18), RationalRoot.lower 18⟩, cap, fun _ => cap, by decide +kernel, by decide +kernel⟩
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨241/420, 127/210⟩
  | .rho => ⟨2272265934397/1400000000000, 300103050411/175000000000⟩
  | .gamma => ⟨11770612947553/8400000000000, 6378653489381/4200000000000⟩
  | .fourth => ⟨350643/118319, 92487/27971⟩
def problem : StripProblem idx := ⟨⟨83/420, 179/840⟩, ⟨⟨⟨139693/96000, 9761/6400⟩, ⟨57337212493/160000000000, 804197241/1600000000⟩, ⟨201254891743/210000000000, 6810298039/5600000000⟩⟩, ⟨72694968610474829089/195220000000000000000, 9335844077/20000000000⟩, 92018773016529486594661621053160425727368004603/26385019801745305262113865378656000000000000000, ⟨-4010840239208134401664234027257659043785617/1949353204929781247155536768000000000000000, -813413552331735346023591749328902934173887/2370681452065671658496425248000000000000000⟩, ⟨3331071931/7065096464, 204763566333/149373505232⟩, 487783138476186969738787122437501588664839/2818273419899750000000000000000000000000000, ⟨2974421/2000000, 15733259/10000000, 15482237/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid problem.p (problem.base k) := by cases k <;> decide +kernel
def state0 := problem.start

def history : List RefinementLink := []
abbrev final := state0
theorem checked : problem.replay state0 history final := by decide +kernel
theorem guarded : refinementGuards problem state0 history := rfl
def lastRadii : RefinementRadii := ⟨86589/50000, 329753/100000⟩
def lastSteps : NineSteps := ⟨[⟨3331071931/7065096464, 84852953/50000000, 1330761/100000000⟩, ⟨3331071931/7065096464, 186745003/100000000, 1229479/100000000⟩, ⟨3331071931/7065096464, 187146297/100000000, 300229/25000000⟩, ⟨3331071931/7065096464, 46795257/25000000, 1200171/100000000⟩, ⟨3331071931/7065096464, 18718233/10000000, 75007/6250000⟩, ⟨3331071931/7065096464, 18718241/10000000, 120011/10000000⟩, ⟨3331071931/7065096464, 187182413/100000000, 1200109/100000000⟩, ⟨3331071931/7065096464, 93591207/50000000, 1200109/100000000⟩], ⟨3331071931/7065096464, 93591207/50000000, 1200109/100000000⟩⟩
theorem last_radii : problem.checkRadii final lastRadii := by decide +kernel
theorem last_geometry : lastSteps.check (problem.data final lastRadii) (problem.firstGeometry final lastRadii) := by decide +kernel
theorem impossible : ((problem.data final lastRadii).encloseMoments lastSteps.penultimate problem.base
    problem.seed final.moments.rho.hi (FixedIndex.absCeiling final.moments.beta)).feasible = false := by decide +kernel

end Sharp.UniformTail.Wing166To178
