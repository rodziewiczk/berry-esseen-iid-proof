module

public import Seventeen.CountPlacement.Strip403

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip403

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨8, (403/840), (101/210), (-1/2), (-1265242289/2500000000), (160941903/78125000), (-35500000000000000000000/108152958795501811474437), 3⟩],
   [⟨8, (403/840), (269/560), 0, 0, (20599613319/10000000000), (-11625000000000000000000/144197293209009112178029), 2⟩, ⟨8, (269/560), (101/210), 0, 0, (160941903/78125000), (-9250000000000000000000/108152958795501811474437), 2⟩],
   (-226076864854187419220500388466381/918622297855397558800000000000000)⟩

theorem checked0 : input0.check 17 strip403Cell0 strip403Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨8, (403/840), (269/560), 0, 0, (20599613319/10000000000), (-11625000000000000000000/144197293209009112178029), 2⟩, ⟨8, (269/560), (101/210), 0, 0, (160941903/78125000), (-9250000000000000000000/108152958795501811474437), 2⟩],
   [⟨8, (403/840), (101/210), (1/2), (4975691979/10000000000), (160941903/78125000), (6800000000000000000000/43261183526869738781757), 2⟩],
   (13412081664618399/30602900452009600)⟩

theorem checked1 : input1.check 17 strip403Cell1 strip403Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip403Box0.domain 17)
  | 0 => some ⟨strip403Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip403Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip403Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip403
