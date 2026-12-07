module

public import Seventeen.CountPlacement.Strip376

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip376

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨7, (47/105), (43/96), 0, 0, (2050337667/1000000000), (-737500000000000000000/2460405199897996683321), 2⟩, ⟨7, (43/96), (251/560), 0, 0, (4100931639/2000000000), (-43375000000000000000000/143532607351103395608029), 2⟩, ⟨7, (251/560), (377/840), 0, 0, (10253599487/5000000000), (-1653125000000000000000/5383139729696226524103), 2⟩],
   [⟨7, (47/105), (377/840), (1/2), (19707837/39062500), (10253599487/5000000000), (-340625000000000000000/5383139729696226524103), 2⟩],
   (-55914087925331336925391980521709241479/325718423083209458883200000000000000000)⟩

theorem checked0 : input0.check 17 strip376Cell0 strip376Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [(3/2)],
   [⟨8, (47/105), (377/840), (-1/2), (-5019200617/10000000000), (10253599487/5000000000), (-340625000000000000000/5383139729696226524103), 2⟩],
   [⟨8, (47/105), (377/840), 0, (28831779/2000000000), (10253599487/5000000000), (38875000000000000000000/215325589231193894159469), 2⟩],
   (2332642406295118701/4131047202265600000)⟩

theorem checked1 : input1.check 17 strip376Cell1 strip376Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip376Box0.domain 17)
  | 0 => some ⟨strip376Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip376Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip376Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip376
