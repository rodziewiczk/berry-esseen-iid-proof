module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip218.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨67/140, 101/210⟩
  | .rho => ⟨1959621378837/1400000000000, 5898537975091/4200000000000⟩
  | .gamma => ⟨3052222762811/2800000000000, 2303972126717/2100000000000⟩
  | .fourth => ⟨33067/15111, 74703/33899⟩
def t : StripProblem Step16.step.index := ⟨⟨109/420, 73/280⟩, ⟨⟨⟨15361/12000, 26083/16000⟩, ⟨19726752409/80000000000, 16506993267/32000000000⟩, ⟨31395356431/52500000000, 9984665983/10000000000⟩⟩, ⟨118227731387601295341/358029746470000000000, 1211401649/2500000000⟩, 2418391316139262740123134182899342825131838461781/567949927226258812430542676471296000000000000000, ⟨-21943061555890515674501155518764436154719/9656436672272864378842075600000000000000, 14012130376689754093293010279081145117446111/25594047733532127713576750394000000000000000⟩, ⟨64742819249/140235420304, 91137206833/77529705536⟩, 58413112181600363415245385510107299221359/134514448513142743535531937500000000000000, ⟨9582817/5000000, 8679553/5000000, -16164471/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨104053/50000, 358659/100000⟩
def last : NineSteps := ⟨[⟨64742819249/140235420304, 91137206833/77529705536, 764507/10000000⟩, ⟨64742819249/140235420304, 6624071/5000000, 6739219/100000000⟩, ⟨64742819249/140235420304, 67928307/50000000, 6565071/100000000⟩, ⟨64742819249/140235420304, 136529123/100000000, 6528309/100000000⟩, ⟨64742819249/140235420304, 136662881/100000000, 6521029/100000000⟩, ⟨64742819249/140235420304, 136689363/100000000, 1303917/20000000⟩, ⟨64742819249/140235420304, 27338921/20000000, 6519299/100000000⟩, ⟨64742819249/140235420304, 136695643/100000000, 6519243/100000000⟩], ⟨64742819249/140235420304, 136695643/100000000, 6519243/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip218.Node000
