module

public import Step16.CountPlacement.Strip398

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip398

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨7, (199/420), (797/1680), 0, 0, (9986889081/5000000000), (-1550000000/5243116767), 2⟩, ⟨7, (797/1680), (19/40), 0, 0, (4993746089/2500000000), (-187500000/624218261), 2⟩],
   [⟨7, (199/420), (19/40), (1/2), (5122117617/10000000000), (4993746089/2500000000), (-31250000/624218261), 2⟩],
   (-6931358942549145217193650017210187/54468349553319463125000000000000000)⟩

theorem checked0 : input0.check 16 strip398Cell0 strip398Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨8, (199/420), (19/40), (-1/2), (-988732111/2000000000), (4993746089/2500000000), (-31250000/624218261), 2⟩],
   [⟨8, (199/420), (19/40), 0, (45178557/2000000000), (4993746089/2500000000), (4000000000000000000000/19974984356004993746089), 3⟩],
   (4954694682934887219/10557361669931875000)⟩

theorem checked1 : input1.check 16 strip398Cell1 strip398Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip398Box0.domain 16)
  | 0 => some ⟨strip398Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip398Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip398Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip398
