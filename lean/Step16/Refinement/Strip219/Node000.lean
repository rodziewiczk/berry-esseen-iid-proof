module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip219.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨10/21, 67/140⟩
  | .rho => ⟨73241981333/52500000000, 1959621378977/1400000000000⟩
  | .gamma => ⟨151628501097/140000000000, 3052222763091/2800000000000⟩
  | .fourth => ⟨741/341, 33067/15111⟩
def t : StripProblem Step16.step.index := ⟨⟨73/280, 11/42⟩, ⟨⟨⟨15361/12000, 26083/16000⟩, ⟨19726752409/80000000000, 16506993267/32000000000⟩, ⟨31395356431/52500000000, 34935859863/35000000000⟩⟩, ⟨118227731387601295341/358029746470000000000, 1211401649/2500000000⟩, 2418391316139262740123134182899342825131838461781/567949927226258812430542676471296000000000000000, ⟨-21943061555890515674501155518764436154719/9656436672272864378842075600000000000000, 14012130376689754093293010279081145117446111/25594047733532127713576750394000000000000000⟩, ⟨64742819249/140235420304, 91137206833/77529705536⟩, 4763588527361070913798514288818691236930079/10927796770216003703541725000000000000000000, ⟨9582817/5000000, 8679553/5000000, -16164471/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨104053/50000, 358659/100000⟩
def last : NineSteps := ⟨[⟨64742819249/140235420304, 91137206833/77529705536, 7703117/100000000⟩, ⟨64742819249/140235420304, 5267521/4000000, 1696691/25000000⟩, ⟨64742819249/140235420304, 16871613/12500000, 6619373/100000000⟩, ⟨64742819249/140235420304, 67816881/50000000, 26333/400000⟩, ⟨64742819249/140235420304, 135766913/100000000, 6576017/100000000⟩, ⟨64742819249/140235420304, 33948401/25000000, 1643641/25000000⟩, ⟨64742819249/140235420304, 67899477/50000000, 6574273/100000000⟩, ⟨64742819249/140235420304, 67900013/50000000, 3287107/50000000⟩], ⟨64742819249/140235420304, 67900013/50000000, 3287107/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip219.Node000
