module

public import Step15.CountPlacement.Strip299

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip299

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input33 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨6, (299/840), (5/14), (-1/2), (-17877813/39062500), (2319710903/1250000000), (156250000000000000000/2029747040332078351977), 2⟩],
   [⟨6, (299/840), (5/14), 0, (820009989/10000000000), (2319710903/1250000000), (78125000000000000000/225527448925786483553), 3⟩],
   (59428500397829530443/62459961017057500000)⟩

theorem checked33 : input33.check 15 strip299Cell33 strip299Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip299Box3.domain 15)
  | 33 => some ⟨strip299Cell33, input33.certify checked33⟩
  | _ => none

theorem covers3 : strip299Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip299
