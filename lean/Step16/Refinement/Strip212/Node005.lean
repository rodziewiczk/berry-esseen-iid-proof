module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip212.Node005
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨69/140, 52/105⟩
  | .rho => ⟨3999657377939/2800000000000, 3010101496837/2100000000000⟩
  | .gamma => ⟨793002961111/700000000000, 42754009169/37500000000⟩
  | .fourth => ⟨33883/14839, 19137/8321⟩
def t : StripProblem Step16.step.index := ⟨⟨53/210, 71/280⟩, ⟨⟨⟨12961/9600, 159859/96000⟩, ⟨2881781983/10000000000, 2881781983/5000000000⟩, ⟨34935859863/35000000000, 7052832731/5000000000⟩⟩, ⟨21303895486577043/63943600000000000, 9575767991/20000000000⟩, 181426605778694383370842976865141564933567431/39367130452307350459551395410800000000000000, ⟨-73553954383889650176607279233774250363/29049422287653176828119680000000000000, 21173211634546127924449169701994298907/38291571084029226768201600000000000000⟩, ⟨464679333/1402417592, 11429100279/9557300555⟩, 320040280636102296277811225376151/773896243539100000000000000000000, ⟨11070761/5000000, -208767/625000, 29626149/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨205697/100000, 369499/100000⟩
def last : NineSteps := ⟨[⟨464679333/1402417592, 11429100279/9557300555, 5087021/50000000⟩, ⟨464679333/1402417592, 972123/781250, 9026057/100000000⟩, ⟨464679333/1402417592, 31719017/25000000, 1782521/20000000⟩, ⟨464679333/1402417592, 63781157/50000000, 4434903/50000000⟩, ⟨464679333/1402417592, 25552753/20000000, 1107201/12500000⟩, ⟨464679333/1402417592, 63911117/50000000, 276689/3125000⟩, ⟨464679333/1402417592, 127839203/100000000, 1770603/20000000⟩, ⟨464679333/1402417592, 63922063/50000000, 2213179/25000000⟩], ⟨464679333/1402417592, 63922063/50000000, 2213179/25000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip212.Node005
