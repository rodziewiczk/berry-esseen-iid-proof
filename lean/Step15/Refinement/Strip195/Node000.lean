module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip195.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨8/15, 15/28⟩
  | .rho => ⟨15184260493/10000000000, 853523057707/560000000000⟩
  | .gamma => ⟨378292994981/300000000000, 44410268117/35000000000⟩
  | .fourth => ⟨417/161, 1459/559⟩
def t : StripProblem Step15.step.index := ⟨⟨13/56, 7/30⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨384937401/3200000000, 3730269693/6400000000⟩, ⟨116526467653/210000000000, 15975245953/14000000000⟩⟩, ⟨426064089187626089/1507532800000000000, 1985476879/4000000000⟩, 753547201837093925151486675764410513797561594353/128171602956019879138698156456192000000000000000, ⟨-41723546308013361117474144881714878477849/13913679720402977686993612800000000000000, 4429054899101955413373511283552908609663211/2542303800719668183650224976000000000000000⟩, ⟨1184131728/3199334585, 17407065213/19741072522⟩, 2025199307494569814399645478539076711/3658974780352102400000000000000000000, ⟨17303587/5000000, 996391/500000, -8078951/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨256283/100000, 418881/100000⟩
def last : NineSteps := ⟨[⟨1184131728/3199334585, 17407065213/19741072522, 10156059/50000000⟩, ⟨1184131728/3199334585, 17407065213/19741072522, 17335529/100000000⟩, ⟨1184131728/3199334585, 17407065213/19741072522, 536147/3125000⟩, ⟨1184131728/3199334585, 17407065213/19741072522, 3429241/20000000⟩, ⟨1184131728/3199334585, 17407065213/19741072522, 1714559/10000000⟩, ⟨1184131728/3199334585, 17407065213/19741072522, 8572777/50000000⟩, ⟨1184131728/3199334585, 17407065213/19741072522, 1071597/6250000⟩, ⟨1184131728/3199334585, 17407065213/19741072522, 1071597/6250000⟩], ⟨1184131728/3199334585, 17407065213/19741072522, 1071597/6250000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip195.Node000
