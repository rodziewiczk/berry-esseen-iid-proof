module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip207.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨53/105, 71/140⟩
  | .rho => ⟨381555365183/262500000000, 2042173120947/1400000000000⟩
  | .gamma => ⟨613952756167/525000000000, 3295191075363/2800000000000⟩
  | .fourth => ⟨4863/2054, 34723/14559⟩
def t : StripProblem Seventeen.step.index := ⟨⟨69/280, 26/105⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨5502331089/20000000000, 2881781983/5000000000⟩, ⟨9645883061/14000000000, 6895410849/5000000000⟩⟩, ⟨108304667397543412289/326037500000000000000, 9614108807/20000000000⟩, 38007476841452587877635536726381093147081755971/8765638100720807186057017765632000000000000000, ⟨-249383754407903995263959664520782998932813/99055700428430050256522592000000000000000, 203370048905147777843674977691211539494877/486858133662748451121341476800000000000000⟩, ⟨1055525562/2829995213, 11781069592/9575767991⟩, 273904519639746631372971126957816171322403/671818852887500000000000000000000000000000, ⟨2050267/1000000, 1756569/1000000, -8025637/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨25411/12500, 363477/100000⟩
def last : NineSteps := ⟨[⟨1055525562/2829995213, 11781069592/9575767991, 1661553/20000000⟩, ⟨1055525562/2829995213, 68178439/50000000, 7370261/100000000⟩, ⟨1055525562/2829995213, 34924053/25000000, 1436561/20000000⟩, ⟨1055525562/2829995213, 70211641/50000000, 7139209/100000000⟩, ⟨1055525562/2829995213, 140581701/100000000, 1782443/25000000⟩, ⟨1055525562/2829995213, 140616023/100000000, 7127723/100000000⟩, ⟨1055525562/2829995213, 140623457/100000000, 7127279/100000000⟩, ⟨1055525562/2829995213, 140625067/100000000, 7127183/100000000⟩], ⟨1055525562/2829995213, 140625067/100000000, 7127183/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip207.Node000
