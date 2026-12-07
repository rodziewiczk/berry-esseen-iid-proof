module

public import Step16.CountPlacement.Strip318

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip318

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (53/140), (91/240), 0, 0, (19407186527/10000000000), (-500000000/14555389893), 2⟩, ⟨6, (91/240), (319/840), 0, 0, (77652403/40000000), (-4000000000/101918778927), 2⟩],
   [⟨6, (53/140), (319/840), (1/2), (4957645457/10000000000), (77652403/40000000), (22250000000000000000000/101918778948025479694737), 3⟩],
   (216430375000/279559761069)⟩

theorem checked3 : input3.check 16 strip318Cell3 strip318Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(45/64),
   [1],
   [⟨7, (53/140), (319/840), (-1/2), (-4303384749/10000000000), (77652403/40000000), (22250000000000000000000/101918778948025479694737), 3⟩],
   [⟨7, (53/140), (319/840), 0, (116866311/1000000000), (77652403/40000000), (48500000000000000000000/101918778948025479694737), 3⟩],
   (183497373071623798957/223647808855200000000)⟩

theorem checked4 : input4.check 16 strip318Cell4 strip318Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip318Box1.domain 16)
  | 3 => some ⟨strip318Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip318Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip318Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip318
