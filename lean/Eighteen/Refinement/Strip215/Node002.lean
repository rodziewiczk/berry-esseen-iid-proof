module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip215.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨17/35, 41/84⟩
  | .rho => ⟨123716595243/87500000000, 476686763527/336000000000⟩
  | .gamma => ⟨388963667991/350000000000, 313171800693/280000000000⟩
  | .fourth => ⟨523/234, 12099/5375⟩
def t : StripProblem Eighteen.step.index := ⟨⟨43/168, 9/35⟩, ⟨⟨⟨42083/32000, 153137/96000⟩, ⟨2818107487/10000000000, 5502331089/10000000000⟩, ⟨24335602063/35000000000, 7907436631/6000000000⟩⟩, ⟨21129840343413365606067/61254800000000000000000, 959470011/2000000000⟩, 774318273387522163979020677615864515347788246521/188933985906794532614587164623360000000000000000, ⟨-189734242620429443/80640000000000000, 3376506433313677145388552043680874841/9677629590466432746892500000000000000⟩, ⟨3484558805/8566828134, 2408897387/1918940022⟩, 1471454600187287360862364375903798247429642671/3902236543961600000000000000000000000000000000, ⟨17646031/10000000, -5852191/20000000, 55632627/40000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨98031/50000, 10907/3125⟩
def last : NineSteps := ⟨[⟨3484558805/8566828134, 2408897387/1918940022, 6561277/100000000⟩, ⟨3484558805/8566828134, 139880571/100000000, 2943213/50000000⟩, ⟨3484558805/8566828134, 142493769/100000000, 1147987/20000000⟩, ⟨3484558805/8566828134, 142958711/100000000, 1142833/20000000⟩, ⟨3484558805/8566828134, 35760031/25000000, 45677/800000⟩, ⟨3484558805/8566828134, 17881797/12500000, 5708831/100000000⟩, ⟨3484558805/8566828134, 143056869/100000000, 1427173/25000000⟩, ⟨3484558805/8566828134, 28611461/20000000, 1427167/25000000⟩], ⟨3484558805/8566828134, 28611461/20000000, 1427167/25000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip215.Node002
