module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip216.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨29/60, 17/35⟩
  | .rho => ⟨338193233633/240000000000, 494866381007/350000000000⟩
  | .gamma => ⟨662526713047/600000000000, 194481834013/175000000000⟩
  | .fourth => ⟨6123/2759, 523/234⟩
def t : StripProblem Eighteen.step.index := ⟨⟨9/35, 31/120⟩, ⟨⟨⟨42083/32000, 153137/96000⟩, ⟨2818107487/10000000000, 5502331089/10000000000⟩, ⟨24335602063/35000000000, 7907436631/6000000000⟩⟩, ⟨21129840343413365606067/61254800000000000000000, 959470011/2000000000⟩, 774318273387522163979020677615864515347788246521/188933985906794532614587164623360000000000000000, ⟨-189734242620429443/80640000000000000, 3376506433313677145388552043680874841/9677629590466432746892500000000000000⟩, ⟨3484558805/8566828134, 2408897387/1918940022⟩, 2451883181723848494486765600983829755955123599/6470114558167100000000000000000000000000000000, ⟨8782851/5000000, -5852191/20000000, 55632627/40000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨98031/50000, 10907/3125⟩
def last : NineSteps := ⟨[⟨3484558805/8566828134, 2408897387/1918940022, 3286497/50000000⟩, ⟨3484558805/8566828134, 435323/312500, 589273/10000000⟩, ⟨3484558805/8566828134, 14185283/10000000, 718919/12500000⟩, ⟨3484558805/8566828134, 71153719/50000000, 5726151/100000000⟩, ⟨3484558805/8566828134, 14238751/10000000, 178803/3125000⟩, ⟨3484558805/8566828134, 142401599/100000000, 5720913/100000000⟩, ⟨3484558805/8566828134, 35601019/25000000, 228831/4000000⟩, ⟨3484558805/8566828134, 4450141/3125000, 5720751/100000000⟩], ⟨3484558805/8566828134, 4450141/3125000, 5720751/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip216.Node002
