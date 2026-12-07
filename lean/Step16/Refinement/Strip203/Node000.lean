module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip203.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨18/35, 31/60⟩
  | .rho => ⟨516046720291/350000000000, 59190106049/40000000000⟩
  | .gamma => ⟨839533721839/700000000000, 1448282358061/1200000000000⟩
  | .fourth => ⟨2197/901, 6483/2639⟩
def t : StripProblem Step16.step.index := ⟨⟨29/120, 17/70⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨128312467/800000000, 2291734923/4000000000⟩, ⟨19227928753/35000000000, 158299388603/140000000000⟩⟩, ⟨426064089187626089/1507532800000000000, 9870536261/20000000000⟩, 104836117824481165886315545067077651567055378519/17968033767732966882691249737984000000000000000, ⟨-41723546308013361117474144881714878477849/13913679720402977686993612800000000000000, 1792545656477088697255936648588699132771/1101395234725813833405831000000000000000⟩, ⟨7196949387/16900356356, 18813036149/19741072522⟩, 218521189480085469403737166558521507/386351374322892800000000000000000000, ⟨15403987/5000000, 19605333/10000000, -16265061/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨250261/100000, 412859/100000⟩
def last : NineSteps := ⟨[⟨7196949387/16900356356, 18813036149/19741072522, 1032917/6250000⟩, ⟨7196949387/16900356356, 18813036149/19741072522, 1742431/12500000⟩, ⟨7196949387/16900356356, 48565183/50000000, 13824557/100000000⟩, ⟨7196949387/16900356356, 98157467/100000000, 13770691/100000000⟩, ⟨7196949387/16900356356, 98708923/100000000, 13741249/100000000⟩, ⟨7196949387/16900356356, 99002679/100000000, 3431377/25000000⟩, ⟨7196949387/16900356356, 99158387/100000000, 6858573/50000000⟩, ⟨7196949387/16900356356, 24810177/25000000, 171409/1250000⟩], ⟨7196949387/16900356356, 24810177/25000000, 171409/1250000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip203.Node000
