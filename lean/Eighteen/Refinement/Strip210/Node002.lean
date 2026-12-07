module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip210.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨209/420, 1/2⟩
  | .rho => ⟨6041099659787/4200000000000, 1443375673/1000000000⟩
  | .gamma => ⟨458954595409/400000000000, 46188021537/40000000000⟩
  | .fourth => ⟨307443/132719, 7/3⟩
def t : StripProblem Eighteen.step.index := ⟨⟨1/4, 211/840⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨2881781983/10000000000, 2818107487/5000000000⟩, ⟨10916770553/15000000000, 8187876911/6000000000⟩⟩, ⟨7072678059201016395409/20866400000000000000000, 9575767991/20000000000⟩, 38007476841452587877635536726381093147081755971/8765638100720807186057017765632000000000000000, ⟨-58124257901028008918309288541973369308970477/24004577456549176420986875928000000000000000, 203370048905147777843674977691211539494877/486858133662748451121341476800000000000000⟩, ⟨3359746925/8489985639, 12011549988/9575767991⟩, 14056665658341775912971080931613014700601719079/36116709402076400000000000000000000000000000000, ⟨18321867/10000000, -5852191/20000000, 55632627/40000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨7987/4000, 57/16⟩
def last : NineSteps := ⟨[⟨3359746925/8489985639, 12011549988/9575767991, 1698303/25000000⟩, ⟨3359746925/8489985639, 141724423/100000000, 6060777/100000000⟩, ⟨3359746925/8489985639, 36177411/25000000, 1177631/20000000⟩, ⟨3359746925/8489985639, 145250399/100000000, 5857619/100000000⟩, ⟨3359746925/8489985639, 9084141/6250000, 1463039/25000000⟩, ⟨3359746925/8489985639, 18170407/12500000, 1462797/25000000⟩, ⟨3359746925/8489985639, 36341567/25000000, 5851017/100000000⟩, ⟨3359746925/8489985639, 145366801/100000000, 2925493/50000000⟩], ⟨3359746925/8489985639, 145366801/100000000, 2925493/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip210.Node002
