module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip211.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨52/105, 209/420⟩
  | .rho => ⟨3010101496627/2100000000000, 6041099660207/4200000000000⟩
  | .gamma => ⟨171016036661/150000000000, 458954595449/400000000000⟩
  | .fourth => ⟨19137/8321, 307443/132719⟩
def t : StripProblem Eighteen.step.index := ⟨⟨211/840, 53/210⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨2881781983/10000000000, 2818107487/5000000000⟩, ⟨10802779457/15000000000, 8187876911/6000000000⟩⟩, ⟨7072678059201016395409/20866400000000000000000, 9575767991/20000000000⟩, 38007476841452587877635536726381093147081755971/8765638100720807186057017765632000000000000000, ⟨-58124257901028008918309288541973369308970477/24004577456549176420986875928000000000000000, 203370048905147777843674977691211539494877/486858133662748451121341476800000000000000⟩, ⟨3359746925/8489985639, 12011549988/9575767991⟩, 14170143516226975912971080931613014700601719079/36230187259961600000000000000000000000000000000, ⟨18321867/10000000, -5852191/20000000, 55632627/40000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨7987/4000, 57/16⟩
def last : NineSteps := ⟨[⟨3359746925/8489985639, 12011549988/9575767991, 3430677/50000000⟩, ⟨3359746925/8489985639, 14086557/10000000, 3059037/50000000⟩, ⟨3359746925/8489985639, 71888257/50000000, 5951911/100000000⟩, ⟨3359746925/8489985639, 28861797/20000000, 370111/6250000⟩, ⟨3359746925/8489985639, 28880957/20000000, 2958161/50000000⟩, ⟨3359746925/8489985639, 14442201/10000000, 2957671/50000000⟩, ⟨3359746925/8489985639, 72212553/50000000, 2957583/50000000⟩, ⟨3359746925/8489985639, 72212831/50000000, 2957567/50000000⟩], ⟨3359746925/8489985639, 72212831/50000000, 2957567/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip211.Node002
