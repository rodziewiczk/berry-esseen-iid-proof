module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip219.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨10/21, 67/140⟩
  | .rho => ⟨73241981333/52500000000, 1959621378977/1400000000000⟩
  | .gamma => ⟨151628501097/140000000000, 3052222763091/2800000000000⟩
  | .fourth => ⟨741/341, 33067/15111⟩
def t : StripProblem Seventeen.step.index := ⟨⟨73/280, 11/42⟩, ⟨⟨⟨15361/12000, 153137/96000⟩, ⟨268065747/1000000000, 5502331089/10000000000⟩, ⟨12559123707/20000000000, 7907436631/6000000000⟩⟩, ⟨323825189424856365507/957106250000000000000, 2408501551/5000000000⟩, 495630725789771617216665166221286340838268561/120319183470531691137439270348800000000000000, ⟨-189923892264333443/80640000000000000, 190406737083810313382476723734350653621/469365035137621988224286250000000000000⟩, ⟨1650297410/4283414067, 11836682477/9634006204⟩, 31848990657552126983503419455602447499131391/78093464865517578125000000000000000000000000, ⟨9380421/5000000, -3241889/10000000, 29008279/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨198471/100000, 87557/25000⟩
def last : NineSteps := ⟨[⟨1650297410/4283414067, 11836682477/9634006204, 3881021/50000000⟩, ⟨1650297410/4283414067, 66095819/50000000, 1721513/25000000⟩, ⟨1650297410/4283414067, 16833921/12500000, 1690191/25000000⟩, ⟨1650297410/4283414067, 135189559/100000000, 6730789/100000000⟩, ⟨1650297410/4283414067, 135300199/100000000, 1344901/20000000⟩, ⟨1650297410/4283414067, 67661819/50000000, 6723169/100000000⟩, ⟨1650297410/4283414067, 67664303/50000000, 1344577/20000000⟩, ⟨1650297410/4283414067, 135329659/100000000, 268913/4000000⟩], ⟨1650297410/4283414067, 135329659/100000000, 268913/4000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip219.Node002
