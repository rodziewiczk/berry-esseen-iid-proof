module

public import Eighteen.CountPlacement.Strip226

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip226

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(13/16),
   [(7/4)],
   [⟨5, (113/420), (1215183581307701/4500000000000000), (-1/2), (-4568995909/10000000000), (18836501161/10000000000), (-3607343252308040000000/18836501158493630889219), 2⟩],
   [⟨5, (113/420), (1215183581307701/4500000000000000), 0, (28123439/500000000), (18836501161/10000000000), (8704104673074750000/117728132267129446139), 2⟩],
   (18431490000000/51280787197153)⟩

theorem checked10 : input10.check 18 strip226Cell10 strip226Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (113/420), (227/840), 0, (13054669/250000000), (18840834399/10000000000), (14843750000000000000/206071626258499139061), 2⟩],
   [⟨5, (113/420), (227/840), (1/2), (555130227/1000000000), (18840834399/10000000000), (781250000000000000/2315411530994372349), 3⟩],
   (712262496743785086687/512807871971530000000)⟩

theorem checked11 : input11.check 18 strip226Cell11 strip226Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip226Box2.domain 18)
  | 10 => some ⟨strip226Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip226Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip226Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip226
