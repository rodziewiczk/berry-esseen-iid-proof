module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip210.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨209/420, 1/2⟩
  | .rho => ⟨6041099659787/4200000000000, 1443375673/1000000000⟩
  | .gamma => ⟨458954595409/400000000000, 46188021537/40000000000⟩
  | .fourth => ⟨307443/132719, 7/3⟩
def t : StripProblem Seventeen.step.index := ⟨⟨1/4, 211/840⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨5502331089/20000000000, 2818107487/5000000000⟩, ⟨136596690827/210000000000, 8187876911/6000000000⟩⟩, ⟨108304667397543412289/326037500000000000000, 9614108807/20000000000⟩, 38007476841452587877635536726381093147081755971/8765638100720807186057017765632000000000000000, ⟨-58124257901028008918309288541973369308970477/24004577456549176420986875928000000000000000, 203370048905147777843674977691211539494877/486858133662748451121341476800000000000000⟩, ⟨1055525562/2829995213, 11781069592/9575767991⟩, 3644669674145514801598624650451610227191239/8817556006366308593750000000000000000000000, ⟨610439/312500, -3241889/10000000, 29008279/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨50521/25000, 358659/100000⟩
def last : NineSteps := ⟨[⟨1055525562/2829995213, 11781069592/9575767991, 3928041/50000000⟩, ⟨1055525562/2829995213, 34215711/25000000, 277743/4000000⟩, ⟨1055525562/2829995213, 140105399/100000000, 6762569/100000000⟩, ⟨1055525562/2829995213, 70387981/50000000, 3361487/50000000⟩, ⟨1055525562/2829995213, 140914527/100000000, 1678709/25000000⟩, ⟨1055525562/2829995213, 140943017/100000000, 167829/2500000⟩, ⟨1055525562/2829995213, 140948873/100000000, 1342563/20000000⟩, ⟨1055525562/2829995213, 140950077/100000000, 839093/12500000⟩], ⟨1055525562/2829995213, 140950077/100000000, 839093/12500000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip210.Node002
