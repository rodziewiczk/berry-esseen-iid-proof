module

public import Seventeen.CountPlacement.Strip259

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip259

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (37/120), (13/42), 0, (69400493/10000000000), (23826259/12500000), (-2500000000000000000000/18194597777588164487289), 2⟩],
   [⟨5, (37/120), (13/42), (1/2), (2558397379/5000000000), (23826259/12500000), (5000000000000000000000/40028115119362191929751), 2⟩],
   (3710235000000/7091016287857)⟩

theorem checked10 : input10.check 17 strip259Cell10 strip259Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨6, (37/120), (13/42), (-1/2), (-2130446183/5000000000), (23826259/12500000), (5000000000000000000000/40028115119362191929751), 2⟩],
   [⟨6, (37/120), (13/42), 0, (242766599/2000000000), (23826259/12500000), (500000000000000000000/1291229519979425546121), 3⟩],
   (20324991804080536881/17727540719642500000)⟩

theorem checked11 : input11.check 17 strip259Cell11 strip259Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip259Box2.domain 17)
  | 10 => some ⟨strip259Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip259Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip259Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip259
