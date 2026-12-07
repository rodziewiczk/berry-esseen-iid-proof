module

public import Step15.CountPlacement.Strip282

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip282

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input14 : CountLeafInput :=
  ⟨(55/64),
   [(-3/8), (1163/1024)],
   [⟨5, (47/140), (283/840), 0, (67180469/10000000000), (4576433621/2500000000), (-1250000000000000000000/42713380455657326520077), 2⟩],
   [⟨5, (47/140), (283/840), (1/2), (510805889/1000000000), (4576433621/2500000000), (381469726562500000/1564210710377391951), 3⟩],
   (18152225000000/20641591259391)⟩

theorem checked14 : input14.check 15 strip282Cell14 strip282Box2.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(21/32),
   [1],
   [⟨6, (47/140), (283/840), (-1/2), (-1967769297/5000000000), (4576433621/2500000000), (381469726562500000/1564210710377391951), 3⟩],
   [⟨6, (47/140), (283/840), 0, (1657349261/10000000000), (4576433621/2500000000), (808715820312500000/1564210710377391951), 4⟩],
   (118202290870012482/107508287809328125)⟩

theorem checked15 : input15.check 15 strip282Cell15 strip282Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip282Box2.domain 15)
  | 14 => some ⟨strip282Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip282Cell15, input15.certify checked15⟩
  | _ => none

theorem covers2 : strip282Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip282
