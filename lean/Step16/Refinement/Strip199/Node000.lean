module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip199.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨11/21, 221/420⟩
  | .rho => ⟨314167550819/210000000000, 1576637683577/1050000000000⟩
  | .gamma => ⟨10761077141/8750000000, 10395514833449/8400000000000⟩
  | .fourth => ⟨201/80, 322923/127559⟩
def t : StripProblem Step16.step.index := ⟨⟨199/840, 5/21⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨128312467/800000000, 3730269693/6400000000⟩, ⟨130489451039/210000000000, 15975245953/14000000000⟩⟩, ⟨426064089187626089/1507532800000000000, 9870536261/20000000000⟩, 104836117824481165886315545067077651567055378519/17968033767732966882691249737984000000000000000, ⟨-41723546308013361117474144881714878477849/13913679720402977686993612800000000000000, 1792545656477088697255936648588699132771/1101395234725813833405831000000000000000⟩, ⟨56179872107/134253876960, 18813036149/19741072522⟩, 101757413276048103305582628448414758839/181812411446067200000000000000000000000, ⟨31369711/10000000, 19605333/10000000, -16265061/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨250261/100000, 414063/100000⟩
def last : NineSteps := ⟨[⟨56179872107/134253876960, 18813036149/19741072522, 8405821/50000000⟩, ⟨56179872107/134253876960, 18813036149/19741072522, 14222051/100000000⟩, ⟨56179872107/134253876960, 49024099/50000000, 1410349/10000000⟩, ⟨56179872107/134253876960, 49768747/50000000, 14022487/100000000⟩, ⟨56179872107/134253876960, 100344441/100000000, 1747317/12500000⟩, ⟨56179872107/134253876960, 50387671/50000000, 2790983/20000000⟩, ⟨56179872107/134253876960, 12625479/12500000, 278847/2000000⟩, ⟨56179872107/134253876960, 50562269/50000000, 6967851/50000000⟩], ⟨56179872107/134253876960, 50562269/50000000, 6967851/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip199.Node000
