module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip204.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨43/84, 18/35⟩
  | .rho => ⟨246814193287/168000000000, 258023360163/175000000000⟩
  | .gamma => ⟨2288262751/1920000000, 839533721909/700000000000⟩
  | .fourth => ⟨12603/5207, 2197/901⟩
def t : StripProblem Seventeen.step.index := ⟨⟨17/70, 41/168⟩, ⟨⟨⟨12961/9600, 159859/96000⟩, ⟨20597143/80000000, 2881781983/5000000000⟩, ⟨9645883061/14000000000, 7052832731/5000000000⟩⟩, ⟨7950585813483/24368750000000, 9662878147/20000000000⟩, 2829057042144204957399242584638364979527108107899/617680141122670604151217616661138000000000000000, ⟨-249383754407903995263959664520782998932813/99055700428430050256522592000000000000000, 289052910096405494021676626945269188823481/428635717385670063798399864000000000000000⟩, ⟨1009263901/2804835184, 11478190443/9662878147⟩, 417096195688509205718678399/986002528686523437500000000, ⟨20626369/10000000, 1756569/1000000, -8025637/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨42103/20000, 369499/100000⟩
def last : NineSteps := ⟨[⟨1009263901/2804835184, 11478190443/9662878147, 2104687/25000000⟩, ⟨1009263901/2804835184, 68655429/50000000, 7407713/100000000⟩, ⟨1009263901/2804835184, 70858199/50000000, 7147051/100000000⟩, ⟨1009263901/2804835184, 71338841/50000000, 7088949/100000000⟩, ⟨1009263901/2804835184, 35720981/25000000, 7076447/100000000⟩, ⟨1009263901/2804835184, 142927993/100000000, 7073773/100000000⟩, ⟨1009263901/2804835184, 142937403/100000000, 3536601/50000000⟩, ⟨1009263901/2804835184, 142939411/100000000, 176827/2500000⟩], ⟨1009263901/2804835184, 142939411/100000000, 176827/2500000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip204.Node000
