module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip198.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨221/420, 37/70⟩
  | .rho => ⟨98539855217/65625000000, 2109985188761/1400000000000⟩
  | .gamma => ⟨10395514832609/8400000000000, 108965976209/87500000000⟩
  | .fourth => ⟨322923/127559, 9007/3531⟩
def t : StripProblem Step16.step.index := ⟨⟨33/140, 199/840⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨128312467/800000000, 3730269693/6400000000⟩, ⟨130489451039/210000000000, 161556372529/140000000000⟩⟩, ⟨426064089187626089/1507532800000000000, 9870536261/20000000000⟩, 104836117824481165886315545067077651567055378519/17968033767732966882691249737984000000000000000, ⟨-41723546308013361117474144881714878477849/13913679720402977686993612800000000000000, 1792545656477088697255936648588699132771/1101395234725813833405831000000000000000⟩, ⟨7010835185/16900356356, 18813036149/19741072522⟩, 101131012702237824905582628448414758839/181186010872256921600000000000000000000, ⟨31369711/10000000, 19605333/10000000, -16265061/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨250261/100000, 414063/100000⟩
def last : NineSteps := ⟨[⟨7010835185/16900356356, 18813036149/19741072522, 8401743/50000000⟩, ⟨7010835185/16900356356, 18813036149/19741072522, 3554787/25000000⟩, ⟨7010835185/16900356356, 98738853/100000000, 14100487/100000000⟩, ⟨7010835185/16900356356, 50277417/50000000, 14000159/100000000⟩, ⟨7010835185/16900356356, 101530919/100000000, 13946531/100000000⟩, ⟨7010835185/16900356356, 1594467/1562500, 13918007/100000000⟩, ⟨7010835185/16900356356, 20463067/20000000, 13903027/100000000⟩, ⟨7010835185/16900356356, 51227849/50000000, 13895209/100000000⟩], ⟨7010835185/16900356356, 51227849/50000000, 13895209/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip198.Node000
