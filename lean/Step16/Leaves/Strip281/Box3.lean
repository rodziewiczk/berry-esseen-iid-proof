module

public import Step16.CountPlacement.Strip281

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip281

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input24 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨6, (281/840), (47/140), (-1/2), (-2268389959/5000000000), (18889582487/10000000000), (1500000000000000000000/22037846236005509461559), 2⟩],
   [⟨6, (281/840), (47/140), 0, (53701897/625000000), (18889582487/10000000000), (22000000000000000000000/66113538708016528384677), 3⟩],
   (128377679716240390401/123522665617520000000)⟩

theorem checked24 : input24.check 16 strip281Cell24 strip281Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip281Box3.domain 16)
  | 24 => some ⟨strip281Cell24, input24.certify checked24⟩
  | _ => none

theorem covers3 : strip281Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip281
