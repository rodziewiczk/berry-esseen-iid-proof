module

public import Eighteen.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip245

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (7/24), (41/140), 0, (27244257/2000000000), (9653565483/5000000000), (-1900000000000000000000/13514991674896933945353), 2⟩],
   [⟨5, (7/24), (41/140), (1/2), (5177261859/10000000000), (9653565483/5000000000), (200000000000000000000/1689373959733745992553), 2⟩],
   (143622000000/270445154483)⟩

theorem checked9 : input9.check 18 strip245Cell9 strip245Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨6, (7/24), (41/140), (-1/2), (-4196915279/10000000000), (9653565483/5000000000), (200000000000000000000/1689373959733745992553), 2⟩],
   [⟨6, (7/24), (41/140), 0, (639180793/5000000000), (9653565483/5000000000), (637500000000000000000/1689373959733745992553), 3⟩],
   (21199261491538663473/16902822155187500000)⟩

theorem checked10 : input10.check 18 strip245Cell10 strip245Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip245Box2.domain 18)
  | 9 => some ⟨strip245Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip245Cell10, input10.certify checked10⟩
  | _ => none

theorem covers2 : strip245Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip245
