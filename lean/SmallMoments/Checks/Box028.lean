module

public import SmallMoments.Data.Box028
public import SmallMoments.Stages

public section
namespace Sharp.SmallMoments.Data.Box028
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem terminal2 : Target.two.finalPass g2 box d c = true := by decide +kernel
private theorem terminal3 : Target.three.finalPass g3 box d c = true := by decide +kernel
private theorem terminal4 : Target.four.finalPass g4 box d c = true := by decide +kernel

theorem bounds : Target.two.holdsOn box ∧ Target.three.holdsOn box ∧ Target.four.holdsOn box :=
  bounds_of_four_stages box (d := d) (c := c) (by decide) (by decide) g1 g2 g3 g4
    check1 check2 check3 check4 terminal2 terminal3 terminal4

end Sharp.SmallMoments.Data.Box028
