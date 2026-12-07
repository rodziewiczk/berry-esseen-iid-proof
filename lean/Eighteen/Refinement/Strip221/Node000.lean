module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip221.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨33/70, 199/420⟩
  | .rho => ⟨970140954423/700000000000, 2920009771507/2100000000000⟩
  | .gamma => ⟨1496761131847/1400000000000, 1291287231899/1200000000000⟩
  | .fourth => ⟨8167/3811, 295203/136799⟩
def t : StripProblem Eighteen.step.index := ⟨⟨221/840, 37/140⟩, ⟨⟨⟨15361/12000, 153137/96000⟩, ⟨2818107487/10000000000, 5502331089/10000000000⟩, ⟨46102226217/70000000000, 7907436631/6000000000⟩⟩, ⟨21129840343413365606067/61254800000000000000000, 959470011/2000000000⟩, 495630725789771617216665166221286340838268561/120319183470531691137439270348800000000000000, ⟨-178125581647007/78750000000000, 190406737083810313382476723734350653621/469365035137621988224286250000000000000⟩, ⟨3484558805/8566828134, 2408897387/1918940022⟩, 13871576614294786247761279383134184226866784039/35748614108263600000000000000000000000000000000, ⟨8685067/5000000, 675837/400000, -7863491/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨98633/50000, 87557/25000⟩
def last : NineSteps := ⟨[⟨3484558805/8566828134, 2408897387/1918940022, 675043/10000000⟩, ⟨3484558805/8566828134, 135901443/100000000, 3016429/50000000⟩, ⟨3484558805/8566828134, 138091641/100000000, 2959899/50000000⟩, ⟨3484558805/8566828134, 34623157/25000000, 5897447/100000000⟩, ⟨3484558805/8566828134, 138566853/100000000, 5893357/100000000⟩, ⟨3484558805/8566828134, 138580519/100000000, 2946301/50000000⟩, ⟨3484558805/8566828134, 34645759/25000000, 5892463/100000000⟩, ⟨3484558805/8566828134, 138583499/100000000, 5892437/100000000⟩], ⟨3484558805/8566828134, 138583499/100000000, 5892437/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip221.Node000
