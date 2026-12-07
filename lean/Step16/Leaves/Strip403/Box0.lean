module

public import Step16.CountPlacement.Strip403

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip403

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨7, (403/840), (101/210), 0, (308903/312500000), (999274113/500000000), (-9125000000/26230945461), 3⟩],
   [⟨7, (403/840), (101/210), (1/2), (2604246613/5000000000), (999274113/500000000), (-2562500000/26230945461), 2⟩],
   (-53936532052728945897803325435362182255821/194307654178175886702575000000000000000000)⟩

theorem checked0 : input0.check 16 strip403Cell0 strip403Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨8, (403/840), (101/210), (-1/2), (-311226697/625000000), (999274113/500000000), (-2562500000/26230945461), 2⟩],
   [⟨8, (403/840), (101/210), 0, (154308227/10000000000), (999274113/500000000), (12800000000000000000000/83939025492020984756373), 2⟩],
   (89028696367094382927/199962133635290000000)⟩

theorem checked1 : input1.check 16 strip403Cell1 strip403Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip403Box0.domain 16)
  | 0 => some ⟨strip403Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip403Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip403Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip403
