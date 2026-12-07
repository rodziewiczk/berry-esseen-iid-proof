module

public import Step15.CountPlacement.Strip324

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip324

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (27/70), (96700959888059/250000000000000), (-1/2), (-5013374751/10000000000), (589441559/312500000), (-604115186567080000000/3772425977329767347193), 2⟩],
   [⟨6, (27/70), (96700959888059/250000000000000), 0, (12130021/1000000000), (589441559/312500000), (5154750174907812500/49120129923246589227), 2⟩],
   (24934375000/67277679471)⟩

theorem checked4 : input4.check 15 strip324Cell4 strip324Box2.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (27/70), (65/168), 0, (26236507/2500000000), (377260759/200000000), (13427734375000000000/128946548487709272789), 2⟩],
   [⟨6, (27/70), (65/168), (1/2), (5095246379/10000000000), (377260759/200000000), (15869140625000000000/42982182829236424263), 3⟩],
   (321260553190384339/403666076826000000)⟩

theorem checked5 : input5.check 15 strip324Cell5 strip324Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip324Box2.domain 15)
  | 4 => some ⟨strip324Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip324Cell5, input5.certify checked5⟩
  | _ => none

theorem covers2 : strip324Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip324
