module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip222.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨197/420, 33/70⟩
  | .rho => ⟨11603671130683/8400000000000, 970140954493/700000000000⟩
  | .gamma => ⟨371765643843/350000000000, 1496761131987/1400000000000⟩
  | .fourth => ⟨292827/137591, 8167/3811⟩
def t : StripProblem Eighteen.step.index := ⟨⟨37/140, 223/840⟩, ⟨⟨⟨15361/12000, 153137/96000⟩, ⟨2818107487/10000000000, 268065747/500000000⟩, ⟨46102226217/70000000000, 38596332527/30000000000⟩⟩, ⟨21129840343413365606067/61254800000000000000000, 959470011/2000000000⟩, 495630725789771617216665166221286340838268561/120319183470531691137439270348800000000000000, ⟨-178125581647007/78750000000000, 190406737083810313382476723734350653621/469365035137621988224286250000000000000⟩, ⟨1806103266/4322527741, 2408897387/1918940022⟩, 125770501689028576229851514448207658041801056351/322663839134747900000000000000000000000000000000, ⟨16745481/10000000, -763603/2500000, 2794463/2000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨98031/50000, 69323/20000⟩
def last : NineSteps := ⟨[⟨1806103266/4322527741, 2408897387/1918940022, 3178779/50000000⟩, ⟨1806103266/4322527741, 137200487/100000000, 5675557/100000000⟩, ⟨1806103266/4322527741, 13941509/10000000, 2779879/50000000⟩, ⟨1806103266/4322527741, 139798141/100000000, 5538871/100000000⟩, ⟨1806103266/4322527741, 69932259/50000000, 5535271/100000000⟩, ⟨1806103266/4322527741, 6993799/5000000, 5534649/100000000⟩, ⟨1806103266/4322527741, 139877959/100000000, 5534541/100000000⟩, ⟨1806103266/4322527741, 69939151/50000000, 2767261/50000000⟩], ⟨1806103266/4322527741, 69939151/50000000, 2767261/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip222.Node002
