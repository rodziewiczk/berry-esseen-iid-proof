module

public import SmallMoments.Controls

/-! Four consecutive conditioning steps on one moment rectangle supply
all three small-sample bounds. Each draw uses the staircase established
at the preceding draw. The three Gaussian comparisons read only the
second, third and fourth staircases. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace Sharp.SmallMoments
open BerryEsseen

theorem bounds_of_four_stages (box : Box) {d c : ℤ} {fuel : ℕ}
    (hd : 0 < d) (hc : 0 ≤ c) (stage1 stage2 stage3 stage4 : Staircase)
    (stage1_ok : stage1.pass (pointPass box start 0 fuel c d) = true)
    (stage2_ok : stage2.pass (pointPass box (fun i => stage1.lookup i (cap 1 c box.rLo)) 1 fuel c d) = true)
    (stage3_ok : stage3.pass (pointPass box (fun i => stage2.lookup i (cap 2 c box.rLo)) 2 fuel c d) = true)
    (stage4_ok : stage4.pass (pointPass box (fun i => stage3.lookup i (cap 3 c box.rLo)) 3 fuel c d) = true)
    (terminal2 : Target.two.finalPass stage2 box d c = true)
    (terminal3 : Target.three.finalPass stage3 box d c = true)
    (terminal4 : Target.four.finalPass stage4 box d c = true) :
    Target.two.holdsOn box ∧ Target.three.holdsOn box ∧ Target.four.holdsOn box := by
  have h0 := Controls.initial (c := c) box hd
  have h1 := h0.advance hd hc stage1 stage1_ok
  have h2 := h1.advance hd hc stage2 stage2_ok
  have h3 := h2.advance hd hc stage3 stage3_ok
  have h4 := h3.advance hd hc stage4 stage4_ok
  exact ⟨Controls.compare Target.two Target.two_valid hd stage2 h2 terminal2,
    Controls.compare Target.three Target.three_valid hd stage3 h3 terminal3,
    Controls.compare Target.four Target.four_valid hd stage4 h4 terminal4⟩

end Sharp.SmallMoments
