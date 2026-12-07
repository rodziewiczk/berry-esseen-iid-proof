module

public import Seventeen.CountPlacement.Strip274

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip274

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (137/420), (554580060701787/1700000000000000), (1/8), (184834061/1250000000), (9665182049/5000000000), (-2104003035089350000000/9665182047579441772873), 2⟩],
   [⟨5, (137/420), (554580060701787/1700000000000000), (3/16), (1055077133/5000000000), (9665182049/5000000000), (-162863912280850000000/878652913416312888443), 2⟩],
   (-1364944120853233608175312753528181445250000/2129665928898411363083010384351459618403317)⟩

theorem checked2 : input2.check 17 strip274Cell2 strip274Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨6, (137/420), (55/168), (-13/16), (-8037062081/10000000000), (19347985153/10000000000), (-9921875000000000000000/50788461023623769747763), 2⟩],
   [⟨6, (137/420), (55/168), (-3/4), (-7382658117/10000000000), (19347985153/10000000000), (-8281250000000000000000/50788461023623769747763), 2⟩],
   (-13567413637796906363105810120124106377/25717401309245049581375000000000000000)⟩

theorem checked3 : input3.check 17 strip274Cell3 strip274Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨6, (137/420), (55/168), (-3/4), (-7382658117/10000000000), (19347985153/10000000000), (-8281250000000000000000/50788461023623769747763), 2⟩],
   [⟨6, (137/420), (55/168), (-1/2), (-1184310361/2500000000), (19347985153/10000000000), (-156250000000000000000/4617132820329433613433), 2⟩],
   (-517587191778037500000/6377915524692772296181)⟩

theorem checked4 : input4.check 17 strip274Cell4 strip274Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (137/420), (55/168), (-1/2), (-1184310361/2500000000), (19347985153/10000000000), (-156250000000000000000/4617132820329433613433), 2⟩],
   [⟨6, (137/420), (55/168), 0, (542941053/10000000000), (19347985153/10000000000), (45625000000000000000000/203153844137836960104597), 3⟩],
   (12630965488785491001/37867791414028750000)⟩

theorem checked5 : input5.check 17 strip274Cell5 strip274Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip274Box1.domain 17)
  | 2 => some ⟨strip274Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip274Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip274Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip274Cell5, input5.certify checked5⟩
  | _ => none

theorem covers1 : strip274Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip274
