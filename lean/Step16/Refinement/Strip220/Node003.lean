module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip220.Node003
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨199/420, 10/21⟩
  | .rho => ⟨2920009771297/2100000000000, 292967925353/210000000000⟩
  | .gamma => ⟨1291287231779/1200000000000, 151628501111/140000000000⟩
  | .fourth => ⟨295203/136799, 741/341⟩
def t : StripProblem Step16.step.index := ⟨⟨11/42, 221/840⟩, ⟨⟨⟨42083/32000, 9761/6400⟩, ⟨2412591723/8000000000, 5212473863/10000000000⟩, ⟨9410201107/10000000000, 18323551091/15000000000⟩⟩, ⟨72694968610474829089/195220000000000000000, 4767213923/10000000000⟩, 4867876960358695376827463847661387313404576819/1347485919616129043975934531008000000000000000, ⟨-776962193134529/358400000000000, 211348422352334341067817107734393536456179/2780007593237026891375817664000000000000000⟩, ⟨3379674071/8724690215, 47433550259/38137711384⟩, 927963437496186969738787122437501588664839/3258453718919750000000000000000000000000000, ⟨1802953/1000000, 16164471/20000000, 1686901/5000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨182813/100000, 166081/50000⟩
def last : NineSteps := ⟨[⟨3379674071/8724690215, 47433550259/38137711384, 3473263/50000000⟩, ⟨3379674071/8724690215, 26873331/20000000, 1293421/20000000⟩, ⟨3379674071/8724690215, 136410349/100000000, 635121/10000000⟩, ⟨3379674071/8724690215, 34205771/25000000, 6328027/100000000⟩, ⟨3379674071/8724690215, 136905321/100000000, 6323383/100000000⟩, ⟨3379674071/8724690215, 136921697/100000000, 6322459/100000000⟩, ⟨3379674071/8724690215, 27384991/20000000, 252891/4000000⟩, ⟨3379674071/8724690215, 34231401/25000000, 3161119/50000000⟩], ⟨3379674071/8724690215, 34231401/25000000, 3161119/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip220.Node003
