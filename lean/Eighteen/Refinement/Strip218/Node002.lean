module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip218.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨67/140, 101/210⟩
  | .rho => ⟨1959621378837/1400000000000, 5898537975091/4200000000000⟩
  | .gamma => ⟨3052222762811/2800000000000, 2303972126717/2100000000000⟩
  | .fourth => ⟨33067/15111, 74703/33899⟩
def t : StripProblem Eighteen.step.index := ⟨⟨109/420, 73/280⟩, ⟨⟨⟨15361/12000, 153137/96000⟩, ⟨2818107487/10000000000, 5502331089/10000000000⟩, ⟨2041169387/3000000000, 7907436631/6000000000⟩⟩, ⟨21129840343413365606067/61254800000000000000000, 959470011/2000000000⟩, 774318273387522163979020677615864515347788246521/188933985906794532614587164623360000000000000000, ⟨-3746706461899259705323961507099019729996323/1616258645731835521948906164000000000000000, 3376506433313677145388552043680874841/9677629590466432746892500000000000000⟩, ⟨3484558805/8566828134, 2408897387/1918940022⟩, 1506631011340787360862364375903798247429642671/3937412955115100000000000000000000000000000000, ⟨8704757/5000000, -5852191/20000000, 55632627/40000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨98031/50000, 10907/3125⟩
def last : NineSteps := ⟨[⟨3484558805/8566828134, 2408897387/1918940022, 1319397/20000000⟩, ⟨3484558805/8566828134, 138155713/100000000, 5905913/100000000⟩, ⟨3484558805/8566828134, 140576309/100000000, 1443683/25000000⟩, ⟨3484558805/8566828134, 28201969/20000000, 1437673/25000000⟩, ⟨3484558805/8566828134, 70543559/50000000, 5746413/100000000⟩, ⟨3484558805/8566828134, 141100857/100000000, 5745651/100000000⟩, ⟨3484558805/8566828134, 1411033/1000000, 1436379/25000000⟩, ⟨3484558805/8566828134, 70551867/50000000, 1436373/25000000⟩], ⟨3484558805/8566828134, 70551867/50000000, 1436373/25000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip218.Node002
