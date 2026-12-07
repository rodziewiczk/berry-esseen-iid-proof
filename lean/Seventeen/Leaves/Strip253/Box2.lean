module

public import Seventeen.CountPlacement.Strip253

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip253

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (253/840), (127/420), 0, (141499857/10000000000), (4734246313/2500000000), (-14750000000000000000000/198838345128753294014589), 2⟩],
   [⟨5, (253/840), (127/420), (1/2), (1295648399/2500000000), (4734246313/2500000000), (7550000000000000000000/39767669034418825693179), 3⟩],
   (48592110000000/61939252861471)⟩

theorem checked7 : input7.check 17 strip253Cell7 strip253Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨6, (253/840), (127/420), (-1/2), (-1993890869/5000000000), (4734246313/2500000000), (7550000000000000000000/39767669034418825693179), 3⟩],
   [⟨6, (253/840), (127/420), 0, (313650909/2000000000), (4734246313/2500000000), (18050000000000000000000/39767669034418825693179), 3⟩],
   (46453187217787593957/38712033038419375000)⟩

theorem checked8 : input8.check 17 strip253Cell8 strip253Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip253Box2.domain 17)
  | 7 => some ⟨strip253Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip253Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip253Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip253
