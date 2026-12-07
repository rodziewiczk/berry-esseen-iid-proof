module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip217.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨101/210, 29/60⟩
  | .rho => ⟨5898537974671/4200000000000, 338193233657/240000000000⟩
  | .gamma => ⟨2303972126507/2100000000000, 662526713107/600000000000⟩
  | .fourth => ⟨74703/33899, 6123/2759⟩
def t : StripProblem Seventeen.step.index := ⟨⟨31/120, 109/420⟩, ⟨⟨⟨15361/12000, 26083/16000⟩, ⟨20172473881/80000000000, 2818107487/5000000000⟩, ⟨12559123707/20000000000, 8187876911/6000000000⟩⟩, ⟨108304667397543412289/326037500000000000000, 4838433089/10000000000⟩, 21877703320318171777588259003786877319921393479/5016040394927544357832300013900800000000000000, ⟨-226950437584115197936806577948961683349642611/96018309826196705683947503712000000000000000, 140614159630553218617204562861331271033438263/236657154573371113830565599744000000000000000⟩, ⟨1055525562/2829995213, 13261438879/11059275632⟩, 3835811173330378082848624650451610227191239/9008697505551171875000000000000000000000000, ⟨610439/312500, -3241889/10000000, 29008279/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨205697/100000, 358659/100000⟩
def last : NineSteps := ⟨[⟨1055525562/2829995213, 13261438879/11059275632, 2089821/25000000⟩, ⟨1055525562/2829995213, 32584301/25000000, 3680107/50000000⟩, ⟨1055525562/2829995213, 26665137/20000000, 7206491/100000000⟩, ⟨1055525562/2829995213, 133996717/100000000, 1433419/20000000⟩, ⟨1055525562/2829995213, 134149823/100000000, 3579121/50000000⟩, ⟨1055525562/2829995213, 26836897/20000000, 7156231/100000000⟩, ⟨1055525562/2829995213, 33548083/25000000, 286231/4000000⟩, ⟨1055525562/2829995213, 134194109/100000000, 894459/12500000⟩], ⟨1055525562/2829995213, 134194109/100000000, 894459/12500000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip217.Node002
