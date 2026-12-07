module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip200.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨73/140, 11/21⟩
  | .rho => ⟨2086784751137/1400000000000, 7854188771/5250000000⟩
  | .gamma => ⟨3422028987337/2800000000000, 17217723427/14000000000⟩
  | .fourth => ⟨35587/14271, 201/80⟩
def t : StripProblem Eighteen.step.index := ⟨⟨5/21, 67/280⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨9477695007/40000000000, 384937401/640000000⟩, ⟨159769881403/210000000000, 16414384889/10000000000⟩⟩, ⟨11046740370193678361/37688320000000000000, 4857618529/10000000000⟩, 2709742209141186517431398345719700421861408101/461069393662875824955878244633600000000000000, ⟨-23417206727875109882595127044464602760507/7860027993193935872326656000000000000000, 2445690576906251148566486972505740373441617/1963184873946418847842623072000000000000000⟩, ⟨22059094867/66205355336, 42751137577/38825114276⟩, 6689671499215672464111256856071537330271/12669164666732544000000000000000000000000, ⟨27177259/10000000, 952803/500000, 12445109/5000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨24183/10000, 205827/50000⟩
def last : NineSteps := ⟨[⟨22059094867/66205355336, 42751137577/38825114276, 14164903/100000000⟩, ⟨22059094867/66205355336, 56295783/50000000, 5988151/50000000⟩, ⟨22059094867/66205355336, 58112481/50000000, 11830647/100000000⟩, ⟨22059094867/66205355336, 117645009/100000000, 11740859/100000000⟩, ⟨22059094867/66205355336, 59111773/50000000, 5852567/50000000⟩, ⟨22059094867/66205355336, 59227761/50000000, 5845357/50000000⟩, ⟨22059094867/66205355336, 118548227/100000000, 730309/6250000⟩, ⟨22059094867/66205355336, 926447/781250, 11682641/100000000⟩], ⟨22059094867/66205355336, 926447/781250, 11682641/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip200.Node000
