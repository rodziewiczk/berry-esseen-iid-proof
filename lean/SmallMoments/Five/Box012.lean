module
public import SmallMoments.Five.Box012.Stage5

public section
namespace Sharp.SmallMoments.Five.Box012
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem final_check : Target.five.finalPass g5 box d c = true := by decide +kernel

theorem bound : Target.five.holdsOn box := by
  have hd : 0 < d := by decide
  have hc : 0 ≤ c := by decide
  have h0 := Controls.initial (c := c) box hd
  have h1 := h0.advance hd hc g1 check1
  have h2 := h1.advance hd hc g2 check2
  have h3 := h2.advance hd hc g3 check3
  have h4 := h3.advance hd hc g4 check4
  have h5 := h4.advance hd hc g5 check5
  exact Controls.compare Target.five Target.five_valid hd g5 h5 final_check

end Sharp.SmallMoments.Five.Box012
