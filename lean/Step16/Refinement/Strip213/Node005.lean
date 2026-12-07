module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip213.Node005
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨103/210, 69/140⟩
  | .rho => ⟨1992982383571/1400000000000, 3999657378219/2800000000000⟩
  | .gamma => ⟨2363863840867/2100000000000, 793002961181/700000000000⟩
  | .fourth => ⟨75927/33491, 33883/14839⟩
def t : StripProblem Step16.step.index := ⟨⟨71/280, 107/420⟩, ⟨⟨⟨12961/9600, 159859/96000⟩, ⟨2881781983/10000000000, 2881781983/5000000000⟩, ⟨34935859863/35000000000, 7052832731/5000000000⟩⟩, ⟨21303895486577043/63943600000000000, 9575767991/20000000000⟩, 181426605778694383370842976865141564933567431/39367130452307350459551395410800000000000000, ⟨-73553954383889650176607279233774250363/29049422287653176828119680000000000000, 21173211634546127924449169701994298907/38291571084029226768201600000000000000⟩, ⟨464679333/1402417592, 11429100279/9557300555⟩, 2901901655624620666500301028385359/6986605321751600000000000000000000, ⟨11055243/5000000, -1686901/5000000, 29659679/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨205697/100000, 369499/100000⟩
def last : NineSteps := ⟨[⟨464679333/1402417592, 11429100279/9557300555, 2554141/25000000⟩, ⟨464679333/1402417592, 61845421/50000000, 2264491/25000000⟩, ⟨464679333/1402417592, 125976483/100000000, 1791219/20000000⟩, ⟨464679333/1402417592, 7913851/6250000, 891589/10000000⟩, ⟨464679333/1402417592, 1981459/1562500, 890433/10000000⟩, ⟨464679333/1402417592, 63434851/50000000, 1780183/20000000⟩, ⟨464679333/1402417592, 126886247/100000000, 1112489/12500000⟩, ⟨464679333/1402417592, 25378221/20000000, 8899617/100000000⟩], ⟨464679333/1402417592, 25378221/20000000, 8899617/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip213.Node005
