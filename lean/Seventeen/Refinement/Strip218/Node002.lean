module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip218.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨67/140, 101/210⟩
  | .rho => ⟨1959621378837/1400000000000, 5898537975091/4200000000000⟩
  | .gamma => ⟨3052222762811/2800000000000, 2303972126717/2100000000000⟩
  | .fourth => ⟨33067/15111, 74703/33899⟩
def t : StripProblem Seventeen.step.index := ⟨⟨109/420, 73/280⟩, ⟨⟨⟨15361/12000, 153137/96000⟩, ⟨268065747/1000000000, 2818107487/5000000000⟩, ⟨12559123707/20000000000, 8187876911/6000000000⟩⟩, ⟨323825189424856365507/957106250000000000000, 2408501551/5000000000⟩, 774318273387522163979020677615864515347788246521/188933985906794532614587164623360000000000000000, ⟨-189923892264333443/80640000000000000, 3376506433313677145388552043680874841/9677629590466432746892500000000000000⟩, ⟨1055525562/2829995213, 11836682477/9634006204⟩, 390363025078657323388159499451882067890511/961282459744897460937500000000000000000000, ⟨610439/312500, -3241889/10000000, 29008279/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨198471/100000, 352637/100000⟩
def last : NineSteps := ⟨[⟨1055525562/2829995213, 11836682477/9634006204, 2073713/25000000⟩, ⟨1055525562/2829995213, 130239997/100000000, 3684513/50000000⟩, ⟨1055525562/2829995213, 66283089/50000000, 7255747/100000000⟩, ⟨1055525562/2829995213, 66543527/50000000, 722497/10000000⟩, ⟨1055525562/2829995213, 66603837/50000000, 7218021/100000000⟩, ⟨1055525562/2829995213, 6661767/5000000, 7216419/100000000⟩, ⟨1055525562/2829995213, 133241689/100000000, 1804013/25000000⟩, ⟨1055525562/2829995213, 66621573/50000000, 7215967/100000000⟩], ⟨1055525562/2829995213, 66621573/50000000, 7215967/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip218.Node002
