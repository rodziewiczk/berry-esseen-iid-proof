module

public import Eighteen.CountPlacement.Strip239

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip239

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨6, (239/840), (479/1680), (-3/4), (-6679188253/10000000000), (19154297621/10000000000), (4687500000000000000/76181865545536829239), 2⟩],
   [⟨6, (239/840), (479/1680), (-11/16), (-1189386317/2000000000), (19154297621/10000000000), (78906250000000000000/838000521000905121629), 2⟩],
   (5378643900000/12961619522413)⟩

theorem checked10 : input10.check 18 strip239Cell10 strip239Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨6, (479/1680), (2/7), (-3/4), (-6699194079/10000000000), (383325939/200000000), (6250000000000000000/111803398886732884023), 2⟩],
   [⟨6, (479/1680), (2/7), (-11/16), (-746118987/1250000000), (383325939/200000000), (29687500000000000000/335410196660198652069), 2⟩],
   (203081508000000/519443714062471)⟩

theorem checked11 : input11.check 18 strip239Cell11 strip239Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨6, (239/840), (2/7), (-11/16), (-152105129/250000000), (383325939/200000000), (29687500000000000000/335410196660198652069), 2⟩],
   [⟨6, (239/840), (2/7), (-5/8), (-2677103549/5000000000), (383325939/200000000), (40625000000000000000/335410196660198652069), 2⟩],
   (7138013400000/12961619522413)⟩

theorem checked12 : input12.check 18 strip239Cell12 strip239Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨6, (239/840), (2/7), (-5/8), (-2677103549/5000000000), (383325939/200000000), (40625000000000000000/335410196660198652069), 2⟩],
   [⟨6, (239/840), (2/7), (-1/2), (-487950149/1250000000), (383325939/200000000), (62500000000000000000/335410196660198652069), 2⟩],
   (10656752400000/12961619522413)⟩

theorem checked13 : input13.check 18 strip239Cell13 strip239Box2.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(11/16),
   [(7/4)],
   [⟨6, (239/840), (2/7), (-1/2), (-487950149/1250000000), (383325939/200000000), (62500000000000000000/335410196660198652069), 2⟩],
   [⟨6, (239/840), (2/7), 0, (1658793213/10000000000), (383325939/200000000), (50000000000000000000/111803398886732884023), 3⟩],
   (24731708400000/12961619522413)⟩

theorem checked14 : input14.check 18 strip239Cell14 strip239Box2.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(11/16),
   [],
   [⟨6, (239/840), (2/7), 0, (1658793213/10000000000), (383325939/200000000), (50000000000000000000/111803398886732884023), 3⟩],
   [⟨6, (239/840), (2/7), (1/2), (41214747/62500000), (383325939/200000000), (237500000000000000000/335410196660198652069), 4⟩],
   (1602414733787359393923/810101220150812500000)⟩

theorem checked15 : input15.check 18 strip239Cell15 strip239Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip239Box2.domain 18)
  | 10 => some ⟨strip239Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip239Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip239Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip239Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip239Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip239Cell15, input15.certify checked15⟩
  | _ => none

theorem covers2 : strip239Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip239
