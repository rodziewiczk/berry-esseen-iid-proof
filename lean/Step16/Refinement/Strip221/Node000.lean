module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip221.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨33/70, 199/420⟩
  | .rho => ⟨970140954423/700000000000, 2920009771507/2100000000000⟩
  | .gamma => ⟨1496761131847/1400000000000, 1291287231899/1200000000000⟩
  | .fourth => ⟨8167/3811, 295203/136799⟩
def t : StripProblem Step16.step.index := ⟨⟨221/840, 37/140⟩, ⟨⟨⟨15361/12000, 26083/16000⟩, ⟨38516317623/160000000000, 16506993267/32000000000⟩, ⟨124004350349/210000000000, 138949587381/140000000000⟩⟩, ⟨118227731387601295341/358029746470000000000, 9705928697/20000000000⟩, 2418391316139262740123134182899342825131838461781/567949927226258812430542676471296000000000000000, ⟨-21943061555890515674501155518764436154719/9656436672272864378842075600000000000000, 14012130376689754093293010279081145117446111/25594047733532127713576750394000000000000000⟩, ⟨64742819249/140235420304, 91137206833/77529705536⟩, 536373412643484857926145782090965692992231/1221285439627366279008724750000000000000000, ⟨9582817/5000000, 8679553/5000000, -16164471/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨104053/50000, 358659/100000⟩
def last : NineSteps := ⟨[⟨64742819249/140235420304, 91137206833/77529705536, 7816521/100000000⟩, ⟨64742819249/140235420304, 130123207/100000000, 343969/5000000⟩, ⟨64742819249/140235420304, 66610343/50000000, 210179/3125000⟩, ⟨64742819249/140235420304, 133855721/100000000, 6691027/100000000⟩, ⟨64742819249/140235420304, 33496747/25000000, 6683927/100000000⟩, ⟨64742819249/140235420304, 67006979/50000000, 208827/3125000⟩, ⟨64742819249/140235420304, 268039/200000, 1670541/25000000⟩, ⟨64742819249/140235420304, 67010319/50000000, 3341051/50000000⟩], ⟨64742819249/140235420304, 67010319/50000000, 3341051/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip221.Node000
