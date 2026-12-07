module

public import Seventeen.CountPlacement.Strip402

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip402

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨8, (67/140), (403/840), (-1/2), (-1266645871/2500000000), (2059863377/1000000000), (-1812500000000000000000/5691727751892476465787), 2⟩],
   [⟨8, (67/140), (23/48), 0, 0, (20597624931/10000000000), (-1093750000000000000000/15448218695451936288609), 2⟩, ⟨8, (23/48), (403/840), 0, 0, (2059863377/1000000000), (-8187500000000000000000/108142827285957052849953), 2⟩],
   (-383377040329259717941447223208163449/1790811228282341612329296875000000000)⟩

theorem checked0 : input0.check 17 strip402Cell0 strip402Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨8, (67/140), (23/48), 0, 0, (20597624931/10000000000), (-1093750000000000000000/15448218695451936288609), 2⟩, ⟨8, (23/48), (403/840), 0, 0, (2059863377/1000000000), (-8187500000000000000000/108142827285957052849953), 2⟩],
   [⟨8, (67/140), (403/840), (1/2), (994264429/2000000000), (2059863377/1000000000), (36125000000000000000000/216285654615259171745313), 2⟩],
   (24465743613397261/55227240055000000)⟩

theorem checked1 : input1.check 17 strip402Cell1 strip402Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip402Box0.domain 17)
  | 0 => some ⟨strip402Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip402Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip402Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip402
