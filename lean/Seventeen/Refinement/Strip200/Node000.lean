module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip200.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨73/140, 11/21⟩
  | .rho => ⟨2086784751137/1400000000000, 7854188771/5250000000⟩
  | .gamma => ⟨3422028987337/2800000000000, 17217723427/14000000000⟩
  | .fourth => ⟨35587/14271, 201/80⟩
def t : StripProblem Seventeen.step.index := ⟨⟨5/21, 67/280⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨3159231669/16000000000, 384937401/640000000⟩, ⟨41751304903/60000000000, 16414384889/10000000000⟩⟩, ⟨2708176802688634801/9422080000000000000, 9803125603/20000000000⟩, 114128153746694454685076343191124592487970791389/19272724228496436278492412594508800000000000000, ⟨-107885599494613185740009210796236576030939/36193326932109826759801489920000000000000, 6997705834197580224951517126846131997461781/4772510848802420871497070336000000000000000⟩, ⟨19759954187/66205355336, 79962920239/78375688880⟩, 432445933534362997255190856035732829551/791822791670784000000000000000000000000, ⟨14730019/5000000, 9644823/5000000, 2576639/1000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨7783/3125, 414063/100000⟩
def last : NineSteps := ⟨[⟨19759954187/66205355336, 79962920239/78375688880, 340847/2000000⟩, ⟨19759954187/66205355336, 79962920239/78375688880, 14323519/100000000⟩, ⟨19759954187/66205355336, 79962920239/78375688880, 14187147/100000000⟩, ⟨19759954187/66205355336, 79962920239/78375688880, 7090223/50000000⟩, ⟨19759954187/66205355336, 79962920239/78375688880, 14180117/100000000⟩, ⟨19759954187/66205355336, 79962920239/78375688880, 14180101/100000000⟩, ⟨19759954187/66205355336, 79962920239/78375688880, 141801/1000000⟩, ⟨19759954187/66205355336, 79962920239/78375688880, 141801/1000000⟩], ⟨19759954187/66205355336, 79962920239/78375688880, 141801/1000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip200.Node000
