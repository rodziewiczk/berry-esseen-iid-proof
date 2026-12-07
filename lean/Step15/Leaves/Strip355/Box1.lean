module

public import Step15.CountPlacement.Strip355

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip355

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨7, (71/168), (89/210), (-1/2), (-474683999/1000000000), (9569384999/5000000000), (62500000000000000000/837321187478729659839), 2⟩],
   [⟨7, (71/168), (89/210), 0, (284642439/5000000000), (9569384999/5000000000), (31250000000000000000/93035687497636628871), 3⟩],
   (454085384371161193917/708752502558500000000)⟩

theorem checked3 : input3.check 15 strip355Cell3 strip355Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip355Box1.domain 15)
  | 3 => some ⟨strip355Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip355Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip355
