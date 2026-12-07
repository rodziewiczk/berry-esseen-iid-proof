module

public import Step16.CountPlacement.Strip286

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip286

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input15 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨6, (143/420), (41/120), (-1/2), (-935697197/2000000000), (18970737701/10000000000), (500000000000000000000/28456106556007114026639), 2⟩],
   [⟨6, (143/420), (41/120), 0, (82197331/1250000000), (18970737701/10000000000), (8000000000000000000000/28456106556007114026639), 3⟩],
   (171036570850601367681/170640350378290000000)⟩

theorem checked15 : input15.check 16 strip286Cell15 strip286Box2.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(3/4),
   [(1/8)],
   [⟨6, (5465319172761431/16000000000000000), (41/120), 0, (825198757/10000000000), (18970737701/10000000000), (8000000000000000000000/28456106556007114026639), 3⟩],
   [⟨6, (5465319172761431/16000000000000000), (41/120), (1/2), (1153962259/2000000000), (18970737701/10000000000), (15500000000000000000000/28456106556007114026639), 4⟩],
   (273037972514338691264000000000000000000000/273045727403873558739986859318189278952259)⟩

theorem checked16 : input16.check 16 strip286Cell16 strip286Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip286Box2.domain 16)
  | 15 => some ⟨strip286Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip286Cell16, input16.certify checked16⟩
  | _ => none

theorem covers2 : strip286Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip286
