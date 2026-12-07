module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip205.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨107/210, 43/84⟩
  | .rho => ⟨6148341720937/4200000000000, 1234070966519/840000000000⟩
  | .gamma => ⟨59215518203/50000000000, 286032843899/240000000000⟩
  | .fourth => ⟨78447/32651, 12603/5207⟩
def t : StripProblem Step16.step.index := ⟨⟨41/168, 103/420⟩, ⟨⟨⟨42083/32000, 7361/4000⟩, ⟨128312467/800000000, 1800201993/3200000000⟩, ⟨19227928753/35000000000, 22352466893/20000000000⟩⟩, ⟨426064089187626089/1507532800000000000, 9870536261/20000000000⟩, 342652462374897809973624965840638749288275837537/59089001800355318619870455285376000000000000000, ⟨-41723546308013361117474144881714878477849/13913679720402977686993612800000000000000, 1792545656477088697255936648588699132771/1101395234725813833405831000000000000000⟩, ⟨29674422639/69081728344, 18813036149/19741072522⟩, 105456159521404032905582628448414758839/185511157691423129600000000000000000000, ⟨15403987/5000000, 19605333/10000000, -16265061/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨250261/100000, 205827/50000⟩
def last : NineSteps := ⟨[⟨29674422639/69081728344, 18813036149/19741072522, 3318551/20000000⟩, ⟨29674422639/69081728344, 18813036149/19741072522, 13984349/100000000⟩, ⟨29674422639/69081728344, 95606423/100000000, 13868497/100000000⟩, ⟨29674422639/69081728344, 374648/390625, 1385523/10000000⟩, ⟨29674422639/69081728344, 48036887/50000000, 6923281/50000000⟩, ⟨29674422639/69081728344, 12020501/12500000, 432557/3125000⟩, ⟨29674422639/69081728344, 2405339/2500000, 13839219/100000000⟩, ⟨29674422639/69081728344, 96240751/100000000, 13837789/100000000⟩], ⟨29674422639/69081728344, 96240751/100000000, 13837789/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip205.Node000
