module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip199.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨11/21, 221/420⟩
  | .rho => ⟨314167550819/210000000000, 1576637683577/1050000000000⟩
  | .gamma => ⟨10761077141/8750000000, 10395514833449/8400000000000⟩
  | .fourth => ⟨201/80, 322923/127559⟩
def t : StripProblem Eighteen.step.index := ⟨⟨199/840, 5/21⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨9477695007/40000000000, 384937401/640000000⟩, ⟨159769881403/210000000000, 16414384889/10000000000⟩⟩, ⟨11046740370193678361/37688320000000000000, 4857618529/10000000000⟩, 2709742209141186517431398345719700421861408101/461069393662875824955878244633600000000000000, ⟨-23417206727875109882595127044464602760507/7860027993193935872326656000000000000000, 2445690576906251148566486972505740373441617/1963184873946418847842623072000000000000000⟩, ⟨22059094867/66205355336, 42751137577/38825114276⟩, 59817318646140156177001311704643835972439/113632757153792000000000000000000000000000, ⟨27177259/10000000, 952803/500000, 12445109/5000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨24183/10000, 205827/50000⟩
def last : NineSteps := ⟨[⟨22059094867/66205355336, 42751137577/38825114276, 14089381/100000000⟩, ⟨22059094867/66205355336, 56775917/50000000, 11918753/100000000⟩, ⟨22059094867/66205355336, 29372471/25000000, 11752001/100000000⟩, ⟨22059094867/66205355336, 119011127/100000000, 2913853/25000000⟩, ⟨22059094867/66205355336, 59809647/50000000, 11617591/100000000⟩, ⟨22059094867/66205355336, 119858557/100000000, 2900653/25000000⟩, ⟨22059094867/66205355336, 119952363/100000000, 11596733/100000000⟩, ⟨22059094867/66205355336, 2999727/2500000, 1159443/10000000⟩], ⟨22059094867/66205355336, 2999727/2500000, 1159443/10000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip199.Node000
