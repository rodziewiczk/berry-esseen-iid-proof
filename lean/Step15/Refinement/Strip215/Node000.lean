module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip215.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨17/35, 41/84⟩
  | .rho => ⟨123716595243/87500000000, 476686763527/336000000000⟩
  | .gamma => ⟨388963667991/350000000000, 313171800693/280000000000⟩
  | .fourth => ⟨523/234, 12099/5375⟩
def t : StripProblem Step15.step.index := ⟨⟨43/168, 9/35⟩, ⟨⟨⟨15361/12000, 26083/16000⟩, ⟨1876460229/8000000000, 8454322461/16000000000⟩, ⟨44538094987/84000000000, 5164660421/5000000000⟩⟩, ⟨40117451164222020687/118600318850000000000, 2430255601/5000000000⟩, 497908853636373595651800493902624142310045355017/121191222267719464881716552012688000000000000000, ⟨-21943061555890515674501155518764436154719/9656436672272864378842075600000000000000, 14012130376689754093293010279081145117446111/25594047733532127713576750394000000000000000⟩, ⟨58892031761/140235420304, 88804186737/77529705536⟩, 5866334333488620892224200236272073150391/14628677056574531935400000000000000000000, ⟨21111707/10000000, 8793797/5000000, -16152463/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨42103/20000, 362273/100000⟩
def last : NineSteps := ⟨[⟨58892031761/140235420304, 88804186737/77529705536, 223413/2500000⟩, ⟨58892031761/140235420304, 5082957/4000000, 7997781/100000000⟩, ⟨58892031761/140235420304, 32669341/25000000, 7808577/100000000⟩, ⟨58892031761/140235420304, 131552567/100000000, 7758651/100000000⟩, ⟨58892031761/140235420304, 32941213/25000000, 1936649/25000000⟩, ⟨58892031761/140235420304, 131816027/100000000, 7743683/100000000⟩, ⟨58892031761/140235420304, 32957089/25000000, 7742981/100000000⟩, ⟨58892031761/140235420304, 65915663/50000000, 7742811/100000000⟩], ⟨58892031761/140235420304, 65915663/50000000, 7742811/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip215.Node000
