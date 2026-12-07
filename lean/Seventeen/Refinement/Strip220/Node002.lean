module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip220.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨199/420, 10/21⟩
  | .rho => ⟨2920009771297/2100000000000, 292967925353/210000000000⟩
  | .gamma => ⟨1291287231779/1200000000000, 151628501111/140000000000⟩
  | .fourth => ⟨295203/136799, 741/341⟩
def t : StripProblem Seventeen.step.index := ⟨⟨11/42, 221/840⟩, ⟨⟨⟨15361/12000, 153137/96000⟩, ⟨268065747/1000000000, 5502331089/10000000000⟩, ⟨31395356431/52500000000, 7907436631/6000000000⟩⟩, ⟨323825189424856365507/957106250000000000000, 2408501551/5000000000⟩, 495630725789771617216665166221286340838268561/120319183470531691137439270348800000000000000, ⟨-104379494014784304483629649962527657589007/44896073492550986720802949000000000000000, 190406737083810313382476723734350653621/469365035137621988224286250000000000000⟩, ⟨1650297410/4283414067, 11836682477/9634006204⟩, 32077431218265774444440919455602447499131391/78321905426231225585937500000000000000000000, ⟨9278369/5000000, -3241889/10000000, 29008279/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨198471/100000, 87557/25000⟩
def last : NineSteps := ⟨[⟨1650297410/4283414067, 11836682477/9634006204, 961001/12500000⟩, ⟨1650297410/4283414067, 8252193/6250000, 6813917/100000000⟩, ⟨1650297410/4283414067, 67234559/50000000, 133837/2000000⟩, ⟨1650297410/4283414067, 134973487/100000000, 1665689/25000000⟩, ⟨1650297410/4283414067, 135080421/100000000, 1331341/20000000⟩, ⟨1650297410/4283414067, 135102913/100000000, 6655427/100000000⟩, ⟨1650297410/4283414067, 67553823/50000000, 3327579/50000000⟩, ⟨1650297410/4283414067, 67554321/50000000, 3327551/50000000⟩], ⟨1650297410/4283414067, 67554321/50000000, 3327551/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip220.Node002
