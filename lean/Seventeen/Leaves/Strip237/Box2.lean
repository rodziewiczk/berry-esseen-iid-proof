module

public import Seventeen.CountPlacement.Strip237

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip237

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (79/280), (17/60), (-1/2), (-4654353849/10000000000), (18579409153/10000000000), (-500000000000000000000/2933590918419922564419), 2⟩],
   [⟨5, (79/280), (17/60), 0, (254077611/5000000000), (18579409153/10000000000), (62500000000000000000/633388948435924592121), 2⟩],
   (134330000000/301528484983)⟩

theorem checked7 : input7.check 17 strip237Cell7 strip237Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (79/280), (17/60), 0, (254077611/5000000000), (18579409153/10000000000), (62500000000000000000/633388948435924592121), 2⟩],
   [⟨5, (79/280), (17/60), (1/2), (1382759093/2500000000), (18579409153/10000000000), (2562500000000000000000/6967278432795170513331), 3⟩],
   (314583149629680113/226146363737250000)⟩

theorem checked8 : input8.check 17 strip237Cell8 strip237Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip237Box2.domain 17)
  | 7 => some ⟨strip237Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip237Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip237Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip237
