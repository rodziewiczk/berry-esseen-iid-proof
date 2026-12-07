module

public import Step15.CountPlacement.Strip258

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip258

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input32 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨5, (43/140), (288859760780531/937500000000000), (-13/16), (-1575194053/2000000000), (715286143/400000000), (-4342561724884960000000/17882153573630028359193), 2⟩],
   [⟨5, (43/140), (288859760780531/937500000000000), (-3/4), (-7226400483/10000000000), (715286143/400000000), (-1239187241628320000000/5960717857876676119731), 2⟩],
   (-17885275161735500268447798226044537750000000/28007992978268549640546599030767536656259103)⟩

theorem checked32 : input32.check 15 strip258Cell32 strip258Box5.domain := by decide +kernel

def input33 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (43/140), (37/120), (-3/4), (-7262513919/10000000000), (17885632037/10000000000), (-1875000000000000000000/8942816017763836991569), 2⟩],
   [⟨5, (43/140), (37/120), (-1/2), (-2312902161/5000000000), (17885632037/10000000000), (-625000000000000000000/8942816017763836991569), 2⟩],
   (-71541100646942001073791192904178151/373643363019911296949218750000000000)⟩

theorem checked33 : input33.check 15 strip258Cell33 strip258Box5.domain := by decide +kernel

def input34 : CountLeafInput :=
  ⟨(3/4),
   [(7/4)],
   [⟨5, (43/140), (37/120), (-1/2), (-2312902161/5000000000), (17885632037/10000000000), (-625000000000000000000/8942816017763836991569), 2⟩],
   [⟨5, (43/140), (37/120), 0, (336006473/5000000000), (17885632037/10000000000), (7812500000000000000/37261733415427657041), 3⟩],
   (14854896370394262609/38482408433774000000)⟩

theorem checked34 : input34.check 15 strip258Cell34 strip258Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip258Box5.domain 15)
  | 32 => some ⟨strip258Cell32, input32.certify checked32⟩
  | 33 => some ⟨strip258Cell33, input33.certify checked33⟩
  | 34 => some ⟨strip258Cell34, input34.certify checked34⟩
  | _ => none

theorem covers5 : strip258Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step15.Leaves.Strip258
