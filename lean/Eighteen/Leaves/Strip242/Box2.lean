module

public import Eighteen.CountPlacement.Strip242

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip242

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨5, (121/420), (81/280), (1/4), (2694278533/10000000000), (9618719791/5000000000), (6250000000000000000/280545993922802253877), 2⟩],
   [⟨5, (121/420), (81/280), (1/2), (2605113753/5000000000), (9618719791/5000000000), (128125000000000000000/841637981768406761631), 2⟩],
   (10053540000000/14895080763277)⟩

theorem checked7 : input7.check 18 strip242Cell7 strip242Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨6, (121/420), (81/280), (-1/2), (-4057757059/10000000000), (9618719791/5000000000), (128125000000000000000/841637981768406761631), 2⟩],
   [⟨6, (121/420), (81/280), 0, (292171709/2000000000), (9618719791/5000000000), (115625000000000000000/280545993922802253877), 3⟩],
   (285640642338345908271/204807360495058750000)⟩

theorem checked8 : input8.check 18 strip242Cell8 strip242Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip242Box2.domain 18)
  | 7 => some ⟨strip242Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip242Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip242Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip242
