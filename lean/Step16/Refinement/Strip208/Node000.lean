module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip208.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨211/420, 53/105⟩
  | .rho => ⟨3041719640531/2100000000000, 1526221460837/1050000000000⟩
  | .gamma => ⟨650747720183/560000000000, 1227905512439/1050000000000⟩
  | .fourth => ⟨309963/131879, 4863/2054⟩
def t : StripProblem Step16.step.index := ⟨⟨26/105, 209/840⟩, ⟨⟨⟨42083/32000, 7361/4000⟩, ⟨128312467/800000000, 1800201993/3200000000⟩, ⟨19227928753/35000000000, 154294869567/140000000000⟩⟩, ⟨426064089187626089/1507532800000000000, 9870536261/20000000000⟩, 342652462374897809973624965840638749288275837537/59089001800355318619870455285376000000000000000, ⟨-41723546308013361117474144881714878477849/13913679720402977686993612800000000000000, 1792545656477088697255936648588699132771/1101395234725813833405831000000000000000⟩, ⟨3737060338/8805754933, 18813036149/19741072522⟩, 107267181588542592905582628448414758839/187322179758561689600000000000000000000, ⟨15403987/5000000, 19605333/10000000, -16265061/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨250261/100000, 205827/50000⟩
def last : NineSteps := ⟨[⟨3737060338/8805754933, 18813036149/19741072522, 8427391/50000000⟩, ⟨3737060338/8805754933, 18813036149/19741072522, 7089117/50000000⟩, ⟨3737060338/8805754933, 18813036149/19741072522, 14057221/100000000⟩, ⟨3737060338/8805754933, 18813036149/19741072522, 7025927/50000000⟩, ⟨3737060338/8805754933, 18813036149/19741072522, 439113/3125000⟩, ⟨3737060338/8805754933, 18813036149/19741072522, 7025803/50000000⟩, ⟨3737060338/8805754933, 18813036149/19741072522, 2810321/20000000⟩, ⟨3737060338/8805754933, 18813036149/19741072522, 2810321/20000000⟩], ⟨3737060338/8805754933, 18813036149/19741072522, 2810321/20000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip208.Node000
