module

public import Step16.CountPlacement.Strip227

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip227

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input24 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (227/840), (19/70), 0, (138454089/5000000000), (17787865619/10000000000), (-1500000000/7782191207), 2⟩],
   [⟨4, (227/840), (19/70), (1/4), (2788130081/10000000000), (17787865619/10000000000), (-406250000/7782191207), 2⟩],
   (-9453134256807358642791056331203719887527534164719/44384385237175429821875000000000000000000000000000)⟩

theorem checked24 : input24.check 16 strip227Cell24 strip227Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip227Box4.domain 16)
  | 24 => some ⟨strip227Cell24, input24.certify checked24⟩
  | _ => none

theorem covers4 : strip227Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step16.Leaves.Strip227
