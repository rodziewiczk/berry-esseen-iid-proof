module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip197.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨37/70, 223/420⟩
  | .rho => ⟨2109985188621/1400000000000, 12707135422307/8400000000000⟩
  | .gamma => ⟨435863904801/350000000000, 219297816669/175000000000⟩
  | .fourth => ⟨9007/3531, 325587/126671⟩
def t : StripProblem Seventeen.step.index := ⟨⟨197/840, 33/140⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨3159231669/16000000000, 763911641/1250000000⟩, ⟨12262694147/17500000000, 16414384889/10000000000⟩⟩, ⟨2708176802688634801/9422080000000000000, 9803125603/20000000000⟩, 114128153746694454685076343191124592487970791389/19272724228496436278492412594508800000000000000, ⟨-19208620223948695342273865497470210278033141/6333832213119219682965260736000000000000000, 6997705834197580224951517126846131997461781/4772510848802420871497070336000000000000000⟩, ⟨19759954187/66205355336, 79962920239/78375688880⟩, 424289676062874997255190856035732829551/783666534199296000000000000000000000000, ⟨14730019/5000000, 9644823/5000000, 2576639/1000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨7783/3125, 415267/100000⟩
def last : NineSteps := ⟨[⟨19759954187/66205355336, 79962920239/78375688880, 8409121/50000000⟩, ⟨19759954187/66205355336, 79962920239/78375688880, 14157241/100000000⟩, ⟨19759954187/66205355336, 103345811/100000000, 14025199/100000000⟩, ⟨19759954187/66205355336, 104151881/100000000, 13977967/100000000⟩, ⟨19759954187/66205355336, 52296361/50000000, 871937/6250000⟩, ⟨19759954187/66205355336, 104833327/100000000, 13936257/100000000⟩, ⟨19759954187/66205355336, 104964067/100000000, 2785647/20000000⟩, ⟨19759954187/66205355336, 105034953/100000000, 6961941/50000000⟩], ⟨19759954187/66205355336, 105034953/100000000, 6961941/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip197.Node000
