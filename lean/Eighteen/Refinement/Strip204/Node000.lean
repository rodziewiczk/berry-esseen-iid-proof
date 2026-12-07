module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip204.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨43/84, 18/35⟩
  | .rho => ⟨246814193287/168000000000, 258023360163/175000000000⟩
  | .gamma => ⟨2288262751/1920000000, 839533721909/700000000000⟩
  | .fourth => ⟨12603/5207, 2197/901⟩
def t : StripProblem Eighteen.step.index := ⟨⟨17/70, 41/168⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨128312467/640000000, 9477695007/16000000000⟩, ⟨39416023091/52500000000, 16077626191/10000000000⟩⟩, ⟨11046740370193678361/37688320000000000000, 979696111/2000000000⟩, 2709742209141186517431398345719700421861408101/461069393662875824955878244633600000000000000, ⟨-23417206727875109882595127044464602760507/7860027993193935872326656000000000000000, 623821358067133240868362639970508270011099/438903640512624305777983056000000000000000⟩, ⟨1679448261/4876526752, 84947321119/78375688880⟩, 61748187761839356177001311704643835972439/115563626269491200000000000000000000000000, ⟨27177259/10000000, 952803/500000, 12445109/5000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨30831/12500, 8209/2000⟩
def last : NineSteps := ⟨[⟨1679448261/4876526752, 84947321119/78375688880, 14343939/100000000⟩, ⟨1679448261/4876526752, 108759899/100000000, 6057141/50000000⟩, ⟨1679448261/4876526752, 111697299/100000000, 6008277/50000000⟩, ⟨1679448261/4876526752, 3527791/3125000, 11943399/100000000⟩, ⟨1679448261/4876526752, 22680351/20000000, 2382571/20000000⟩, ⟨1679448261/4876526752, 113618723/100000000, 11899839/100000000⟩, ⟨1679448261/4876526752, 56855147/50000000, 11894339/100000000⟩, ⟨1679448261/4876526752, 1421861/1250000, 594601/5000000⟩], ⟨1679448261/4876526752, 1421861/1250000, 594601/5000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip204.Node000
