module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip219.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨10/21, 67/140⟩
  | .rho => ⟨73241981333/52500000000, 1959621378977/1400000000000⟩
  | .gamma => ⟨151628501097/140000000000, 3052222763091/2800000000000⟩
  | .fourth => ⟨741/341, 33067/15111⟩
def t : StripProblem Eighteen.step.index := ⟨⟨73/280, 11/42⟩, ⟨⟨⟨15361/12000, 153137/96000⟩, ⟨2818107487/10000000000, 5502331089/10000000000⟩, ⟨70241539279/105000000000, 7907436631/6000000000⟩⟩, ⟨21129840343413365606067/61254800000000000000000, 959470011/2000000000⟩, 495630725789771617216665166221286340838268561/120319183470531691137439270348800000000000000, ⟨-9465105512534669023378487432328080007583/4123108790132233474359454500000000000000, 190406737083810313382476723734350653621/469365035137621988224286250000000000000⟩, ⟨3484558805/8566828134, 2408897387/1918940022⟩, 122977494643440676229851514448207658041801056351/319870832089160000000000000000000000000000000000, ⟨8704757/5000000, -2999591/10000000, 27889809/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨98031/50000, 10907/3125⟩
def last : NineSteps := ⟨[⟨3484558805/8566828134, 2408897387/1918940022, 1664337/25000000⟩, ⟨3484558805/8566828134, 137357709/100000000, 5956651/100000000⟩, ⟨3484558805/8566828134, 139701239/100000000, 1166327/20000000⟩, ⟨3484558805/8566828134, 35031157/25000000, 1452027/25000000⟩, ⟨3484558805/8566828134, 35050291/25000000, 1450969/25000000⟩, ⟨3484558805/8566828134, 140214951/100000000, 725389/12500000⟩, ⟨3484558805/8566828134, 28043487/20000000, 232119/4000000⟩, ⟨3484558805/8566828134, 70108941/50000000, 116059/2000000⟩], ⟨3484558805/8566828134, 70108941/50000000, 116059/2000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip219.Node002
