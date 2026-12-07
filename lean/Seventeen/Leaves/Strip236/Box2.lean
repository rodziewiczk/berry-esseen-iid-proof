module

public import Seventeen.CountPlacement.Strip236

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip236

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (59/210), (79/280), (-1/2), (-4636766127/10000000000), (9277864127/5000000000), (-20750000000000000000000/129890097746570878093531), 2⟩],
   [⟨5, (59/210), (79/280), 0, (67549671/1250000000), (9277864127/5000000000), (142500000000000000000/1298900977754641204489), 2⟩],
   (2812597500000/5720396122379)⟩

theorem checked7 : input7.check 17 strip236Cell7 strip236Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (59/210), (79/280), 0, (67549671/1250000000), (9277864127/5000000000), (142500000000000000000/1298900977754641204489), 2⟩],
   [⟨5, (59/210), (79/280), (1/2), (2780996243/5000000000), (9277864127/5000000000), (492500000000000000000/1298900977754641204489), 3⟩],
   (1009493924547268251/715049515297375000)⟩

theorem checked8 : input8.check 17 strip236Cell8 strip236Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip236Box2.domain 17)
  | 7 => some ⟨strip236Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip236Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip236Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip236
