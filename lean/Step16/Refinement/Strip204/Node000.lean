module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip204.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨43/84, 18/35⟩
  | .rho => ⟨246814193287/168000000000, 258023360163/175000000000⟩
  | .gamma => ⟨2288262751/1920000000, 839533721909/700000000000⟩
  | .fourth => ⟨12603/5207, 2197/901⟩
def t : StripProblem Step16.step.index := ⟨⟨17/70, 41/168⟩, ⟨⟨⟨42083/32000, 7361/4000⟩, ⟨128312467/800000000, 2291734923/4000000000⟩, ⟨19227928753/35000000000, 22352466893/20000000000⟩⟩, ⟨426064089187626089/1507532800000000000, 9870536261/20000000000⟩, 342652462374897809973624965840638749288275837537/59089001800355318619870455285376000000000000000, ⟨-41723546308013361117474144881714878477849/13913679720402977686993612800000000000000, 1792545656477088697255936648588699132771/1101395234725813833405831000000000000000⟩, ⟨7196949387/16900356356, 18813036149/19741072522⟩, 104846803861166823305582628448414758839/184901802031185920000000000000000000000, ⟨15403987/5000000, 19605333/10000000, -16265061/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨250261/100000, 412859/100000⟩
def last : NineSteps := ⟨[⟨7196949387/16900356356, 18813036149/19741072522, 2073719/12500000⟩, ⟨7196949387/16900356356, 18813036149/19741072522, 2797083/20000000⟩, ⟨7196949387/16900356356, 96242741/100000000, 3467347/25000000⟩, ⟨7196949387/16900356356, 6053313/6250000, 6919503/50000000⟩, ⟨7196949387/16900356356, 24296117/25000000, 6910707/50000000⟩, ⟨7196949387/16900356356, 97364837/100000000, 3452961/25000000⟩, ⟨7196949387/16900356356, 19492531/20000000, 6903323/50000000⟩, ⟨7196949387/16900356356, 97515619/100000000, 13803829/100000000⟩], ⟨7196949387/16900356356, 97515619/100000000, 13803829/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip204.Node000
