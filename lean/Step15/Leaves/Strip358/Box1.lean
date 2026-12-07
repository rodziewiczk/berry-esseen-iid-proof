module

public import Step15.CountPlacement.Strip358

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip358

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨7, (179/420), (359/840), (-1/2), (-960985893/2000000000), (19159585353/10000000000), (195312500000000000000/4191159296680558646661), 2⟩],
   [⟨7, (179/420), (359/840), 0, (485113973/10000000000), (19159585353/10000000000), (429687500000000000000/1397053098893519548887), 3⟩],
   (167194758682894600413/266664886404683750000)⟩

theorem checked3 : input3.check 15 strip358Cell3 strip358Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip358Box1.domain 15)
  | 3 => some ⟨strip358Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip358Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip358
