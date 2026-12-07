module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip221.Node001
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨33/70, 199/420⟩
  | .rho => ⟨970140954423/700000000000, 2920009771507/2100000000000⟩
  | .gamma => ⟨1496761131847/1400000000000, 1291287231899/1200000000000⟩
  | .fourth => ⟨8167/3811, 295203/136799⟩
def t : StripProblem Seventeen.step.index := ⟨⟨221/840, 37/140⟩, ⟨⟨⟨15361/12000, 153137/96000⟩, ⟨268065747/1000000000, 16506993267/32000000000⟩, ⟨124004350349/210000000000, 138949587381/140000000000⟩⟩, ⟨323825189424856365507/957106250000000000000, 2408501551/5000000000⟩, 160586546174576360413747896478815246696084187/40106394490177230379146423449600000000000000, ⟨-21943061555890515674501155518764436154719/9656436672272864378842075600000000000000, 1316091294034630019407526219593695598678837/4244551928651711854503830196000000000000000⟩, ⟨723444077/1509625935, 11836682477/9634006204⟩, 3589414079279131730805935495066938611014599/8727688991275292968750000000000000000000000, ⟨4475653/2500000, 16040723/20000000, 3241889/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨98633/50000, 171501/50000⟩
def last : NineSteps := ⟨[⟨723444077/1509625935, 11836682477/9634006204, 3394077/50000000⟩, ⟨723444077/1509625935, 67658709/50000000, 3018743/50000000⟩, ⟨723444077/1509625935, 137812123/100000000, 5911793/100000000⟩, ⟨723444077/1509625935, 27651461/20000000, 1177611/20000000⟩, ⟨723444077/1509625935, 34584269/25000000, 735479/12500000⟩, ⟨723444077/1509625935, 13835131/10000000, 5883077/100000000⟩, ⟨723444077/1509625935, 2767077/2000000, 2941471/50000000⟩, ⟨723444077/1509625935, 138354303/100000000, 2941459/50000000⟩], ⟨723444077/1509625935, 138354303/100000000, 2941459/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip221.Node001
