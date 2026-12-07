module

public import Step16.CountPlacement.Strip302

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip302

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (151/420), (101/280), (-1/2), (-62189867/125000000), (19208310277/10000000000), (-4750000000/33614542983), 2⟩],
   [⟨6, (151/420), (101/280), 0, (44869903/2500000000), (19208310277/10000000000), (1600000000000000000000/13445817196003361454299), 2⟩],
   (87130680000000/194914680570593)⟩

theorem checked3 : input3.check 16 strip302Cell3 strip302Box2.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (151/420), (101/280), 0, (44869903/2500000000), (19208310277/10000000000), (1600000000000000000000/13445817196003361454299), 2⟩],
   [⟨6, (151/420), (101/280), (1/2), (1034374189/2000000000), (19208310277/10000000000), (5100000000000000000000/13445817196003361454299), 3⟩],
   (70023088685814946101/77965872228237200000)⟩

theorem checked4 : input4.check 16 strip302Cell4 strip302Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip302Box2.domain 16)
  | 3 => some ⟨strip302Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip302Cell4, input4.certify checked4⟩
  | _ => none

theorem covers2 : strip302Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip302
