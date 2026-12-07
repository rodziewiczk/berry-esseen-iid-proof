module

public import Step15.CountPlacement.Strip262

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip262

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input16 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨4, (131/420), (263/840), (-1/2), (-4376615477/10000000000), (4490266661/2500000000), (-16750000000000000000000/25145493295331592505357), 4⟩],
   [⟨4, (131/420), (263/840), 0, (199220219/10000000000), (4490266661/2500000000), (-9750000000000000000000/25145493295331592505357), 3⟩],
   (-655308414773295243483048362088772121/573692943671043687500000000000000000)⟩

theorem checked16 : input16.check 15 strip262Cell16 strip262Box2.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨4, (131/420), (263/840), 0, (199220219/10000000000), (4490266661/2500000000), (-9750000000000000000000/25145493295331592505357), 3⟩],
   [⟨4, (131/420), (263/840), (1/4), (67326549/250000000), (4490266661/2500000000), (-6250000000000000000000/25145493295331592505357), 2⟩],
   (-1955203942650000000/2652756171534906011)⟩

theorem checked17 : input17.check 15 strip262Cell17 strip262Box2.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(65/64),
   [0],
   [⟨4, (131/420), (263/840), (1/4), (67326549/250000000), (4490266661/2500000000), (-6250000000000000000000/25145493295331592505357), 2⟩],
   [⟨4, (131/420), (263/840), (1/2), (1318636679/2500000000), (4490266661/2500000000), (-2750000000000000000000/25145493295331592505357), 2⟩],
   (-20266672829680789695687/31208896135704776600000)⟩

theorem checked18 : input18.check 15 strip262Cell18 strip262Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip262Box2.domain 15)
  | 16 => some ⟨strip262Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip262Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip262Cell18, input18.certify checked18⟩
  | _ => none

theorem covers2 : strip262Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip262
