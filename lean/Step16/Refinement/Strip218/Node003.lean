module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip218.Node003
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨67/140, 101/210⟩
  | .rho => ⟨1959621378837/1400000000000, 5898537975091/4200000000000⟩
  | .gamma => ⟨3052222762811/2800000000000, 2303972126717/2100000000000⟩
  | .fourth => ⟨33067/15111, 74703/33899⟩
def t : StripProblem Step16.step.index := ⟨⟨109/420, 73/280⟩, ⟨⟨⟨12961/9600, 26083/16000⟩, ⟨20172473881/80000000000, 15637421589/32000000000⟩, ⟨2061362403/2187500000, 18969854657/15000000000⟩⟩, ⟨7072678059201016395409/20866400000000000000000, 4838433089/10000000000⟩, 21877703320318171777588259003786877319921393479/5016040394927544357832300013900800000000000000, ⟨-267991510024382487851858564285324149964329/125112946016474482717453454400000000000000, 140614159630553218617204562861331271033438263/236657154573371113830565599744000000000000000⟩, ⟨30977140369/71560141824, 90524517225/77414929424⟩, 1661027698745530656996786770179223855622413231/4112143670271600000000000000000000000000000000, ⟨19584109/10000000, 16164471/20000000, 1686901/5000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨204493/100000, 17391/5000⟩
def last : NineSteps := ⟨[⟨30977140369/71560141824, 90524517225/77414929424, 7996713/100000000⟩, ⟨30977140369/71560141824, 8152511/6250000, 356773/5000000⟩, ⟨30977140369/71560141824, 8358989/6250000, 1740477/25000000⟩, ⟨30977140369/71560141824, 134453921/100000000, 3461143/50000000⟩, ⟨30977140369/71560141824, 134606183/100000000, 3456911/50000000⟩, ⟨30977140369/71560141824, 5385547/4000000, 1728003/25000000⟩, ⟨30977140369/71560141824, 134645607/100000000, 3455813/50000000⟩, ⟨30977140369/71560141824, 67323543/50000000, 863943/12500000⟩], ⟨30977140369/71560141824, 67323543/50000000, 863943/12500000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip218.Node003
