module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip198.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨221/420, 37/70⟩
  | .rho => ⟨98539855217/65625000000, 2109985188761/1400000000000⟩
  | .gamma => ⟨10395514832609/8400000000000, 108965976209/87500000000⟩
  | .fourth => ⟨322923/127559, 9007/3531⟩
def t : StripProblem Seventeen.step.index := ⟨⟨33/140, 199/840⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨3159231669/16000000000, 763911641/1250000000⟩, ⟨12262694147/17500000000, 16414384889/10000000000⟩⟩, ⟨2708176802688634801/9422080000000000000, 9803125603/20000000000⟩, 114128153746694454685076343191124592487970791389/19272724228496436278492412594508800000000000000, ⟨-19111931230021838612041116111291150830428469/6333832213119219682965260736000000000000000, 6997705834197580224951517126846131997461781/4772510848802420871497070336000000000000000⟩, ⟨19759954187/66205355336, 79962920239/78375688880⟩, 3843186826469746975296717704321595465959/7077578549697536000000000000000000000000, ⟨14730019/5000000, 9644823/5000000, 2576639/1000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨7783/3125, 415267/100000⟩
def last : NineSteps := ⟨[⟨19759954187/66205355336, 79962920239/78375688880, 4223571/25000000⟩, ⟨19759954187/66205355336, 79962920239/78375688880, 14213839/100000000⟩, ⟨19759954187/66205355336, 51186239/50000000, 7040171/50000000⟩, ⟨19759954187/66205355336, 102719013/100000000, 3515757/25000000⟩, ⟨19759954187/66205355336, 10290853/10000000, 7025721/50000000⟩, ⟨19759954187/66205355336, 103014623/100000000, 1755627/12500000⟩, ⟨19759954187/66205355336, 20614763/20000000, 7020713/50000000⟩, ⟨19759954187/66205355336, 103106809/100000000, 109683/781250⟩], ⟨19759954187/66205355336, 103106809/100000000, 109683/781250⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip198.Node000
