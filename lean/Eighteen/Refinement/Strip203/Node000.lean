module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip203.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨18/35, 31/60⟩
  | .rho => ⟨516046720291/350000000000, 59190106049/40000000000⟩
  | .gamma => ⟨839533721839/700000000000, 1448282358061/1200000000000⟩
  | .fourth => ⟨2197/901, 6483/2639⟩
def t : StripProblem Eighteen.step.index := ⟨⟨29/120, 17/70⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨128312467/640000000, 384937401/640000000⟩, ⟨39416023091/52500000000, 16414384889/10000000000⟩⟩, ⟨11046740370193678361/37688320000000000000, 979696111/2000000000⟩, 2709742209141186517431398345719700421861408101/461069393662875824955878244633600000000000000, ⟨-23417206727875109882595127044464602760507/7860027993193935872326656000000000000000, 623821358067133240868362639970508270011099/438903640512624305777983056000000000000000⟩, ⟨22059094867/66205355336, 84947321119/78375688880⟩, 6818396106928952464111256856071537330271/12797889274445824000000000000000000000000, ⟨27177259/10000000, 952803/500000, 12445109/5000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨30831/12500, 205827/50000⟩
def last : NineSteps := ⟨[⟨22059094867/66205355336, 84947321119/78375688880, 7217467/50000000⟩, ⟨22059094867/66205355336, 10905187/10000000, 6093329/50000000⟩, ⟨22059094867/66205355336, 112134097/100000000, 3019877/25000000⟩, ⟨22059094867/66205355336, 113396837/100000000, 12001171/100000000⟩, ⟨22059094867/66205355336, 22788513/20000000, 1196823/10000000⟩, ⟨22059094867/66205355336, 114174763/100000000, 5977061/50000000⟩, ⟨22059094867/66205355336, 114273219/100000000, 2987033/25000000⟩, ⟨22059094867/66205355336, 57157447/50000000, 2389119/20000000⟩], ⟨22059094867/66205355336, 57157447/50000000, 2389119/20000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip203.Node000
