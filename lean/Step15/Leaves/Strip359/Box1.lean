module

public import Step15.CountPlacement.Strip359

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip359

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨7, (359/840), (3/7), (-1/2), (-4822847851/10000000000), (383325939/200000000), (78125000000000000000/2096313729307128687951), 2⟩],
   [⟨7, (359/840), (3/7), 0, (458581411/10000000000), (383325939/200000000), (625000000000000000000/2096313729307128687951), 3⟩],
   (132953380870603465179/213560048115303500000)⟩

theorem checked3 : input3.check 15 strip359Cell3 strip359Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip359Box1.domain 15)
  | 3 => some ⟨strip359Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip359Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip359
