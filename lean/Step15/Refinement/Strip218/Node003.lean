module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip218.Node003
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨67/140, 101/210⟩
  | .rho => ⟨1959621378837/1400000000000, 5898537975091/4200000000000⟩
  | .gamma => ⟨3052222762811/2800000000000, 2303972126717/2100000000000⟩
  | .fourth => ⟨33067/15111, 74703/33899⟩
def t : StripProblem Step15.step.index := ⟨⟨109/420, 73/280⟩, ⟨⟨⟨12961/9600, 9761/6400⟩, ⟨5212473863/16000000000, 4887919639/10000000000⟩, ⟨136512331471/140000000000, 8928515749/7500000000⟩⟩, ⟨72694968610474829089/195220000000000000000, 945445737/2000000000⟩, 11014207596836649322879803220255566422564064398369/3035913876592188175655718376591904000000000000000, ⟨-6311334752231147181138842250363213502667150377/3077472044914251490171185752064000000000000000, -11185100583328034328958777380049693980763/182704657183259066503249795200000000000000⟩, ⟨56316310087/142389264992, 31544262113/25211886320⟩, 100989779255131885526531902493055732073871/359933143857750000000000000000000000000000, ⟨18432701/10000000, 16152229/20000000, 755087/2000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨224/125, 329753/100000⟩
def last : NineSteps := ⟨[⟨56316310087/142389264992, 31544262113/25211886320, 1756569/25000000⟩, ⟨56316310087/142389264992, 27008811/20000000, 6555287/100000000⟩, ⟨56316310087/142389264992, 68536769/50000000, 3219851/50000000⟩, ⟨56316310087/142389264992, 137485259/100000000, 6416547/100000000⟩, ⟨56316310087/142389264992, 137567609/100000000, 400743/6250000⟩, ⟨56316310087/142389264992, 17198009/12500000, 6410957/100000000⟩, ⟨56316310087/142389264992, 68793681/50000000, 6410771/100000000⟩, ⟨56316310087/142389264992, 137588019/100000000, 3205367/50000000⟩], ⟨56316310087/142389264992, 137588019/100000000, 3205367/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip218.Node003
