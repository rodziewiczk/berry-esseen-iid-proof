module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip214.Node005
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨41/84, 103/210⟩
  | .rho => ⟨2383433817467/1680000000000, 1992982383711/1400000000000⟩
  | .gamma => ⟨62634360133/56000000000, 2363863841077/2100000000000⟩
  | .fourth => ⟨12099/5375, 75927/33491⟩
def t : StripProblem Step16.step.index := ⟨⟨107/420, 43/168⟩, ⟨⟨⟨12961/9600, 159859/96000⟩, ⟨2881781983/10000000000, 2881781983/5000000000⟩, ⟨34935859863/35000000000, 7052832731/5000000000⟩⟩, ⟨21303895486577043/63943600000000000, 9575767991/20000000000⟩, 596351505457120285415784169618245261008916181/131223768174357834865171318036000000000000000, ⟨-73553954383889650176607279233774250363/29049422287653176828119680000000000000, 205402785028777934993775329728500641/418814058731569667777205000000000000⟩, ⟨464679333/1402417592, 11429100279/9557300555⟩, 2923336479810520666500301028385359/7008040145937500000000000000000000, ⟨5527147/2500000, -1686901/5000000, 29659679/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨205697/100000, 369499/100000⟩
def last : NineSteps := ⟨[⟨464679333/1402417592, 11429100279/9557300555, 10278627/100000000⟩, ⟨464679333/1402417592, 7678619/6250000, 2276941/25000000⟩, ⟨464679333/1402417592, 124963439/100000000, 9018887/100000000⟩, ⟨464679333/1402417592, 31390393/25000000, 898161/10000000⟩, ⟨464679333/1402417592, 62871077/50000000, 1121347/12500000⟩, ⟨464679333/1402417592, 125795993/100000000, 358701/4000000⟩, ⟨464679333/1402417592, 7863253/6250000, 2241639/25000000⟩, ⟨464679333/1402417592, 125816833/100000000, 8966267/100000000⟩], ⟨464679333/1402417592, 125816833/100000000, 8966267/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip214.Node005
