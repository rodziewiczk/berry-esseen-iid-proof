module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip198.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨221/420, 37/70⟩
  | .rho => ⟨98539855217/65625000000, 2109985188761/1400000000000⟩
  | .gamma => ⟨10395514832609/8400000000000, 108965976209/87500000000⟩
  | .fourth => ⟨322923/127559, 9007/3531⟩
def t : StripProblem Eighteen.step.index := ⟨⟨33/140, 199/840⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨9477695007/40000000000, 384937401/640000000⟩, ⟨159769881403/210000000000, 16414384889/10000000000⟩⟩, ⟨11046740370193678361/37688320000000000000, 4857618529/10000000000⟩, 2709742209141186517431398345719700421861408101/461069393662875824955878244633600000000000000, ⟨-23417206727875109882595127044464602760507/7860027993193935872326656000000000000000, 2445690576906251148566486972505740373441617/1963184873946418847842623072000000000000000⟩, ⟨22059094867/66205355336, 42751137577/38825114276⟩, 59425818287508732177001311704643835972439/113241256795160576000000000000000000000000, ⟨27177259/10000000, 952803/500000, 12445109/5000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨24183/10000, 205827/50000⟩
def last : NineSteps := ⟨[⟨22059094867/66205355336, 42751137577/38825114276, 14012559/100000000⟩, ⟨22059094867/66205355336, 57261121/50000000, 11860059/100000000⟩, ⟨22059094867/66205355336, 7422461/6250000, 11672291/100000000⟩, ⟨22059094867/66205355336, 3761747/3125000, 5784599/50000000⟩, ⟨22059094867/66205355336, 472696/390625, 5764741/50000000⟩, ⟨22059094867/66205355336, 2425101/2000000, 11514047/100000000⟩, ⟨22059094867/66205355336, 24269851/20000000, 5754051/50000000⟩, ⟨22059094867/66205355336, 121385437/100000000, 11505817/100000000⟩], ⟨22059094867/66205355336, 121385437/100000000, 11505817/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip198.Node000
