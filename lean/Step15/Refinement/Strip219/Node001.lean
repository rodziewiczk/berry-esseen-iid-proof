module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip219.Node001
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨10/21, 67/140⟩
  | .rho => ⟨73241981333/52500000000, 1959621378977/1400000000000⟩
  | .gamma => ⟨151628501097/140000000000, 3052222763091/2800000000000⟩
  | .fourth => ⟨741/341, 33067/15111⟩
def t : StripProblem Step15.step.index := ⟨⟨73/280, 11/42⟩, ⟨⟨⟨12961/9600, 9761/6400⟩, ⟨5212473863/16000000000, 4887919639/10000000000⟩, ⟨58362564661/60000000000, 8928515749/7500000000⟩⟩, ⟨72694968610474829089/195220000000000000000, 945445737/2000000000⟩, 11014207596836649322879803220255566422564064398369/3035913876592188175655718376591904000000000000000, ⟨-6311334752231147181138842250363213502667150377/3077472044914251490171185752064000000000000000, -11185100583328034328958777380049693980763/182704657183259066503249795200000000000000⟩, ⟨56316310087/142389264992, 31544262113/25211886320⟩, 918459544676436969738787122437501588664839/3248949826100000000000000000000000000000000, ⟨4658261/2500000, 8341069/5000000, -16152229/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨45101/25000, 13431/4000⟩
def last : NineSteps := ⟨[⟨56316310087/142389264992, 31544262113/25211886320, 7206789/100000000⟩, ⟨56316310087/142389264992, 133645047/100000000, 6722153/100000000⟩, ⟨56316310087/142389264992, 27103653/20000000, 1654607/25000000⟩, ⟨56316310087/142389264992, 67953899/50000000, 1649101/25000000⟩, ⟨56316310087/142389264992, 135988447/100000000, 3295923/50000000⟩, ⟨56316310087/142389264992, 34001277/25000000, 823863/12500000⟩, ⟨56316310087/142389264992, 136008549/100000000, 6590709/100000000⟩, ⟨56316310087/142389264992, 6800463/5000000, 6590669/100000000⟩], ⟨56316310087/142389264992, 6800463/5000000, 6590669/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip219.Node001
