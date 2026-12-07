module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip220.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨199/420, 10/21⟩
  | .rho => ⟨2920009771297/2100000000000, 292967925353/210000000000⟩
  | .gamma => ⟨1291287231779/1200000000000, 151628501111/140000000000⟩
  | .fourth => ⟨295203/136799, 741/341⟩
def t : StripProblem Step16.step.index := ⟨⟨11/42, 221/840⟩, ⟨⟨⟨15361/12000, 26083/16000⟩, ⟨19726752409/80000000000, 16506993267/32000000000⟩, ⟨31395356431/52500000000, 34935859863/35000000000⟩⟩, ⟨118227731387601295341/358029746470000000000, 1211401649/2500000000⟩, 2418391316139262740123134182899342825131838461781/567949927226258812430542676471296000000000000000, ⟨-21943061555890515674501155518764436154719/9656436672272864378842075600000000000000, 14012130376689754093293010279081145117446111/25594047733532127713576750394000000000000000⟩, ⟨64742819249/140235420304, 91137206833/77529705536⟩, 4795554736388315675365326226318691236930079/10959762979243248465108536937500000000000000, ⟨9582817/5000000, 16164471/20000000, 1686901/5000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨205697/100000, 351433/100000⟩
def last : NineSteps := ⟨[⟨64742819249/140235420304, 91137206833/77529705536, 7760263/100000000⟩, ⟨64742819249/140235420304, 26180397/20000000, 6833481/100000000⟩, ⟨64742819249/140235420304, 33523569/25000000, 6672923/100000000⟩, ⟨64742819249/140235420304, 67371323/50000000, 3318743/50000000⟩, ⟨64742819249/140235420304, 134874971/100000000, 3315157/50000000⟩, ⟨64742819249/140235420304, 5396073/4000000, 3314427/50000000⟩, ⟨64742819249/140235420304, 33726819/25000000, 3314279/50000000⟩, ⟨64742819249/140235420304, 67454191/50000000, 3314249/50000000⟩], ⟨64742819249/140235420304, 67454191/50000000, 3314249/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip220.Node002
