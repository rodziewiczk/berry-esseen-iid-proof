module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip220.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨199/420, 10/21⟩
  | .rho => ⟨2920009771297/2100000000000, 292967925353/210000000000⟩
  | .gamma => ⟨1291287231779/1200000000000, 151628501111/140000000000⟩
  | .fourth => ⟨295203/136799, 741/341⟩
def t : StripProblem Eighteen.step.index := ⟨⟨11/42, 221/840⟩, ⟨⟨⟨15361/12000, 153137/96000⟩, ⟨2818107487/10000000000, 5502331089/10000000000⟩, ⟨70241539279/105000000000, 7907436631/6000000000⟩⟩, ⟨21129840343413365606067/61254800000000000000000, 959470011/2000000000⟩, 495630725789771617216665166221286340838268561/120319183470531691137439270348800000000000000, ⟨-3668657560297805289155557501390468189848749/1616258645731835521948906164000000000000000, 190406737083810313382476723734350653621/469365035137621988224286250000000000000⟩, ⟨3484558805/8566828134, 2408897387/1918940022⟩, 123913187180123776229851514448207658041801056351/320806524625843100000000000000000000000000000000, ⟨17408193/10000000, -2999591/10000000, 27889809/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨98031/50000, 10907/3125⟩
def last : NineSteps := ⟨[⟨3484558805/8566828134, 2408897387/1918940022, 839493/12500000⟩, ⟨3484558805/8566828134, 136571029/100000000, 3002877/50000000⟩, ⟨3484558805/8566828134, 138835459/100000000, 5886973/100000000⟩, ⟨3484558805/8566828134, 139247979/100000000, 1172801/20000000⟩, ⟨3484558805/8566828134, 34830897/25000000, 585983/10000000⟩, ⟨3484558805/8566828134, 17417173/12500000, 2929533/50000000⟩, ⟨3484558805/8566828134, 69669951/50000000, 5858927/100000000⟩, ⟨3484558805/8566828134, 69670181/50000000, 2929451/50000000⟩], ⟨3484558805/8566828134, 69670181/50000000, 2929451/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip220.Node002
