module

public import Step16.CountPlacement.Strip244

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip244

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input25 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (61/210), (7/24), (-1/4), (-971955649/5000000000), (9090593429/5000000000), (500000000000000000000/10908712116002727178029), 2⟩],
   [⟨5, (61/210), (7/24), 0, (682384799/10000000000), (9090593429/5000000000), (2000000000000000000000/10908712116002727178029), 2⟩],
   (30998415000000/41262435677543)⟩

theorem checked25 : input25.check 16 strip244Cell25 strip244Box3.domain := by decide +kernel

def input26 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (61/210), (7/24), 0, (682384799/10000000000), (9090593429/5000000000), (2000000000000000000000/10908712116002727178029), 2⟩],
   [⟨5, (61/210), (7/24), (1/2), (5686727211/10000000000), (9090593429/5000000000), (5000000000000000000000/10908712116002727178029), 3⟩],
   (38423205334775942919/25789022298464375000)⟩

theorem checked26 : input26.check 16 strip244Cell26 strip244Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip244Box3.domain 16)
  | 25 => some ⟨strip244Cell25, input25.certify checked25⟩
  | 26 => some ⟨strip244Cell26, input26.certify checked26⟩
  | _ => none

theorem covers3 : strip244Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip244
