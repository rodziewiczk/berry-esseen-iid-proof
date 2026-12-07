module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip219.Node003
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨10/21, 67/140⟩
  | .rho => ⟨73241981333/52500000000, 1959621378977/1400000000000⟩
  | .gamma => ⟨151628501097/140000000000, 3052222763091/2800000000000⟩
  | .fourth => ⟨741/341, 33067/15111⟩
def t : StripProblem Step16.step.index := ⟨⟨73/280, 11/42⟩, ⟨⟨⟨12961/9600, 26083/16000⟩, ⟨20172473881/80000000000, 38516317623/80000000000⟩, ⟨9410201107/10000000000, 18969854657/15000000000⟩⟩, ⟨7072678059201016395409/20866400000000000000000, 4838433089/10000000000⟩, 21877703320318171777588259003786877319921393479/5016040394927544357832300013900800000000000000, ⟨-267991510024382487851858564285324149964329/125112946016474482717453454400000000000000, 140614159630553218617204562861331271033438263/236657154573371113830565599744000000000000000⟩, ⟨1956104551/4486132475, 90524517225/77414929424⟩, 15058373080105375912971080931613014700601719079/37118416823840000000000000000000000000000000000, ⟨3875929/2000000, 16164471/20000000, 1686901/5000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨204493/100000, 69323/20000⟩
def last : NineSteps := ⟨[⟨1956104551/4486132475, 90524517225/77414929424, 3952219/50000000⟩, ⟨1956104551/4486132475, 1042923/800000, 7047733/100000000⟩, ⟨1956104551/4486132475, 33404267/25000000, 1719483/25000000⟩, ⟨1956104551/4486132475, 2686163/2000000, 3419783/50000000⟩, ⟨1956104551/4486132475, 67227379/50000000, 6831459/100000000⟩, ⟨1956104551/4486132475, 134485713/100000000, 426859/6250000⟩, ⟨1956104551/4486132475, 16811531/12500000, 3414691/50000000⟩, ⟨1956104551/4486132475, 134493627/100000000, 3414653/50000000⟩], ⟨1956104551/4486132475, 134493627/100000000, 3414653/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip219.Node003
