module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip206.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨71/140, 107/210⟩
  | .rho => ⟨2042173120807/1400000000000, 6148341721357/4200000000000⟩
  | .gamma => ⟨3295191075083/2800000000000, 115655309/97656250⟩
  | .fourth => ⟨34723/14559, 78447/32651⟩
def t : StripProblem Seventeen.step.index := ⟨⟨103/420, 69/280⟩, ⟨⟨⟨42083/32000, 159859/96000⟩, ⟨20597143/80000000, 2881781983/5000000000⟩, ⟨9645883061/14000000000, 7052832731/5000000000⟩⟩, ⟨7950585813483/24368750000000, 9662878147/20000000000⟩, 836687940101831415193761848504858535804258444139/183553229625193075363894722305076000000000000000, ⟨-249383754407903995263959664520782998932813/99055700428430050256522592000000000000000, 289052910096405494021676626945269188823481/428635717385670063798399864000000000000000⟩, ⟨1009263901/2804835184, 11478190443/9662878147⟩, 15688145000905433545136237/36758749926757812500000000, ⟨20626369/10000000, 1756569/1000000, -8025637/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨42103/20000, 369499/100000⟩
def last : NineSteps := ⟨[⟨1009263901/2804835184, 11478190443/9662878147, 8568049/100000000⟩, ⟨1009263901/2804835184, 27095567/20000000, 7530491/100000000⟩, ⟨1009263901/2804835184, 139674253/100000000, 1457629/20000000⟩, ⟨1009263901/2804835184, 70305641/50000000, 3615759/50000000⟩, ⟨1009263901/2804835184, 70409229/50000000, 3609507/50000000⟩, ⟨1009263901/2804835184, 140864021/100000000, 7216259/100000000⟩, ⟨1009263901/2804835184, 35218509/25000000, 7215653/100000000⟩, ⟨1009263901/2804835184, 140876237/100000000, 45097/625000⟩], ⟨1009263901/2804835184, 140876237/100000000, 45097/625000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip206.Node000
