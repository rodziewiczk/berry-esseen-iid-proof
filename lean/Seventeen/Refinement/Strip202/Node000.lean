module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip202.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨31/60, 109/210⟩
  | .rho => ⟨11838021209/8000000000, 3118779160937/2100000000000⟩
  | .gamma => ⟨1448282357941/1200000000000, 1700311534127/1400000000000⟩
  | .fourth => ⟨6483/2639, 79743/32219⟩
def t : StripProblem Seventeen.step.index := ⟨⟨101/420, 29/120⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨3159231669/16000000000, 384937401/640000000⟩, ⟨144959330041/210000000000, 16414384889/10000000000⟩⟩, ⟨2708176802688634801/9422080000000000000, 9803125603/20000000000⟩, 114128153746694454685076343191124592487970791389/19272724228496436278492412594508800000000000000, ⟨-23417206727875109882595127044464602760507/7860027993193935872326656000000000000000, 6997705834197580224951517126846131997461781/4772510848802420871497070336000000000000000⟩, ⟨19759954187/66205355336, 79962920239/78375688880⟩, 2772974031802360995986430474540179779/5049111768064000000000000000000000000, ⟨14730019/5000000, 9644823/5000000, 2576639/1000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨7783/3125, 414063/100000⟩
def last : NineSteps := ⟨[⟨19759954187/66205355336, 79962920239/78375688880, 42963/250000⟩, ⟨19759954187/66205355336, 79962920239/78375688880, 14428647/100000000⟩, ⟨19759954187/66205355336, 79962920239/78375688880, 1786181/12500000⟩, ⟨19759954187/66205355336, 79962920239/78375688880, 14282563/100000000⟩, ⟨19759954187/66205355336, 79962920239/78375688880, 14282223/100000000⟩, ⟨19759954187/66205355336, 79962920239/78375688880, 7141103/50000000⟩, ⟨19759954187/66205355336, 79962920239/78375688880, 2856441/20000000⟩, ⟨19759954187/66205355336, 79962920239/78375688880, 2856441/20000000⟩], ⟨19759954187/66205355336, 79962920239/78375688880, 2856441/20000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip202.Node000
