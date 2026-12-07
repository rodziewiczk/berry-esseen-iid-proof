module

public import Seventeen.CountPlacement.Strip274

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip274

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (137/420), (55/168), (-1/2), (-1184310361/2500000000), (19347985153/10000000000), (-156250000000000000000/4617132820329433613433), 2⟩],
   [⟨6, (137/420), (55/168), 0, (542941053/10000000000), (19347985153/10000000000), (45625000000000000000000/203153844137836960104597), 3⟩],
   (26669807500000/30294233131223)⟩

theorem checked6 : input6.check 17 strip274Cell6 strip274Box2.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (137/420), (55/168), 0, (542941053/10000000000), (19347985153/10000000000), (45625000000000000000000/203153844137836960104597), 3⟩],
   [⟨6, (137/420), (55/168), (1/2), (2758127761/5000000000), (19347985153/10000000000), (98125000000000000000000/203153844137836960104597), 3⟩],
   (6340606401766962591/4966267726430000000)⟩

theorem checked7 : input7.check 17 strip274Cell7 strip274Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip274Box2.domain 17)
  | 6 => some ⟨strip274Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip274Cell7, input7.certify checked7⟩
  | _ => none

theorem covers2 : strip274Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip274
