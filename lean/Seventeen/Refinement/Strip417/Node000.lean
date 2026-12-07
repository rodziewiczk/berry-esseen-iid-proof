module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip417.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨1/210, 1/140⟩
  | .rho => ⟨840028571797/840000000000, 2800214292287/2800000000000⟩
  | .gamma => ⟨6666742217/700000000000, 312507973/21875000000⟩
  | .fourth => ⟨44103/44099, 19603/19599⟩
def t : StripProblem Seventeen.step.index := ⟨⟨139/280, 209/420⟩, ⟨⟨⟨1, 99361/96000⟩, ⟨0, 4552227717/160000000000⟩, ⟨3654392677/105000000000, 108865811/1200000000⟩⟩, ⟨18478551157675807677363/38174994179840000000000, 10000000001/20000000000⟩, 644142222074618590443841274617731025218305485297/556011994825333517250395704884096000000000000000, ⟨-10528367144258308981218409414207964979259/82462060381575224543658595200000000000000, 6790741837/52500000000⟩, ⟨153434917291/159971215776, 9975464226/10000000001⟩, 205806876857118398469946585387117045676296079/3278918552838695787607076864000000000000000000, ⟨74233/500000, 1476777/2500000, 1512311/2500000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨164747/100000, 161133/100000⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
def last : NineSteps := ⟨[⟨96118977/100000000, 9975464226/10000000001, 63/12500000⟩, ⟨24821327/25000000, 25118597/25000000, 479/100000000⟩, ⟨99285373/100000000, 25118613/25000000, 59/12500000⟩, ⟨775667/781250, 12559307/12500000, 59/12500000⟩, ⟨775667/781250, 12559307/12500000, 59/12500000⟩, ⟨775667/781250, 12559307/12500000, 59/12500000⟩, ⟨775667/781250, 12559307/12500000, 59/12500000⟩, ⟨775667/781250, 12559307/12500000, 59/12500000⟩], ⟨775667/781250, 12559307/12500000, 59/12500000⟩⟩
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem impossible : ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).feasible = false := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit s0 rays_ok last_ok impossible
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip417.Node000
