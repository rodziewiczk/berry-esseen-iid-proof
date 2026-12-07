module

public import Step16.CountPlacement.Strip254

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip254

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (127/420), (17/56), 0, (90556297/2500000000), (18391990271/10000000000), (1220703125000000000/15715812000003928953), 2⟩],
   [⟨5, (127/420), (17/56), (1/4), (363675129/1250000000), (18391990271/10000000000), (3356933593750000000/15715812000003928953), 3⟩],
   (24156422500000/28484360339649)⟩

theorem checked12 : input12.check 16 strip254Cell12 strip254Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(13/16),
   [0],
   [⟨5, (127/420), (17/56), (1/4), (363675129/1250000000), (18391990271/10000000000), (3356933593750000000/15715812000003928953), 3⟩],
   [⟨5, (127/420), (17/56), (1/2), (672974287/1250000000), (18391990271/10000000000), (1831054687500000000/5238604000001309651), 3⟩],
   (31762961519807838789/23736966949707500000)⟩

theorem checked13 : input13.check 16 strip254Cell13 strip254Box2.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(5/8),
   [1],
   [⟨6, (606258778733441/2000000000000000), (17/56), (-1/2), (-1549431633/5000000000), (18391990271/10000000000), (1831054687500000000/5238604000001309651), 3⟩],
   [⟨6, (606258778733441/2000000000000000), (17/56), 0, (656492333/2500000000), (18391990271/10000000000), (9765625000000000000/15715812000003928953), 4⟩],
   (864298272647832348000000000000000000000/647260391794369224473548707661420217533)⟩

theorem checked14 : input14.check 16 strip254Cell14 strip254Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip254Box2.domain 16)
  | 12 => some ⟨strip254Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip254Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip254Cell14, input14.certify checked14⟩
  | _ => none

theorem covers2 : strip254Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip254
