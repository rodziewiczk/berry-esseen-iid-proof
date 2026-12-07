module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip214.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨41/84, 103/210⟩
  | .rho => ⟨2383433817467/1680000000000, 1992982383711/1400000000000⟩
  | .gamma => ⟨62634360133/56000000000, 2363863841077/2100000000000⟩
  | .fourth => ⟨12099/5375, 75927/33491⟩
def t : StripProblem Eighteen.step.index := ⟨⟨107/420, 43/168⟩, ⟨⟨⟨42083/32000, 153137/96000⟩, ⟨2818107487/10000000000, 2818107487/5000000000⟩, ⟨147455150609/210000000000, 8187876911/6000000000⟩⟩, ⟨21129840343413365606067/61254800000000000000000, 959470011/2000000000⟩, 774318273387522163979020677615864515347788246521/188933985906794532614587164623360000000000000000, ⟨-226950437584115197936806577948961683349642611/96018309826196705683947503712000000000000000, 3376506433313677145388552043680874841/9677629590466432746892500000000000000⟩, ⟨3359746925/8489985639, 2408897387/1918940022⟩, 118228679137718176229851514448207658041801056351/315122016583437500000000000000000000000000000000, ⟨18321867/10000000, -5852191/20000000, 55632627/40000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨98031/50000, 87557/25000⟩
def last : NineSteps := ⟨[⟨3359746925/8489985639, 2408897387/1918940022, 3496557/50000000⟩, ⟨3359746925/8489985639, 138420727/100000000, 157047/2500000⟩, ⟨3359746925/8489985639, 141023133/100000000, 6137193/100000000⟩, ⟨3359746925/8489985639, 141515081/100000000, 6109279/100000000⟩, ⟨3359746925/8489985639, 141607449/100000000, 6104039/100000000⟩, ⟨3359746925/8489985639, 566499/400000, 6103057/100000000⟩, ⟨3359746925/8489985639, 141627989/100000000, 6102873/100000000⟩, ⟨3359746925/8489985639, 35407149/25000000, 6102839/100000000⟩], ⟨3359746925/8489985639, 35407149/25000000, 6102839/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip214.Node002
