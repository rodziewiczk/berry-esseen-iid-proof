module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip217.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨101/210, 29/60⟩
  | .rho => ⟨5898537974671/4200000000000, 338193233657/240000000000⟩
  | .gamma => ⟨2303972126507/2100000000000, 662526713107/600000000000⟩
  | .fourth => ⟨74703/33899, 6123/2759⟩
def t : StripProblem Step16.step.index := ⟨⟨31/120, 109/420⟩, ⟨⟨⟨15361/12000, 26083/16000⟩, ⟨19726752409/80000000000, 2818107487/5000000000⟩, ⟨31395356431/52500000000, 8187876911/6000000000⟩⟩, ⟨118227731387601295341/358029746470000000000, 1211401649/2500000000⟩, 21877703320318171777588259003786877319921393479/5016040394927544357832300013900800000000000000, ⟨-58124257901028008918309288541973369308970477/24004577456549176420986875928000000000000000, 140614159630553218617204562861331271033438263/236657154573371113830565599744000000000000000⟩, ⟨2941327729/8489985639, 90524517225/77414929424⟩, 4699175414433991243874412038818691236930079/10863383657288924033617622750000000000000000, ⟨10458703/5000000, -1686901/5000000, 29659679/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨103451/50000, 90267/25000⟩
def last : NineSteps := ⟨[⟨2941327729/8489985639, 90524517225/77414929424, 4797357/50000000⟩, ⟨2941327729/8489985639, 124202157/100000000, 4216721/50000000⟩, ⟨2941327729/8489985639, 63558521/50000000, 207303/2500000⟩, ⟨2941327729/8489985639, 63944927/50000000, 8245591/100000000⟩, ⟨2941327729/8489985639, 5124019/4000000, 8233171/100000000⟩, ⟨2941327729/8489985639, 128157317/100000000, 2057451/25000000⟩, ⟨2941327729/8489985639, 128172653/100000000, 1645779/20000000⟩, ⟨2941327729/8489985639, 128176789/100000000, 164573/2000000⟩], ⟨2941327729/8489985639, 128176789/100000000, 164573/2000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip217.Node002
