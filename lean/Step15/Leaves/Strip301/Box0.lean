module

public import Step15.CountPlacement.Strip301

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip301

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (43/120), (151/420), (-1/2), (-4898573323/10000000000), (18584930989/10000000000), (-62500000000000000000000/130094516912482991618603), 3⟩],
   [⟨5, (43/120), (201/560), 0, 0, (1161135419/625000000), (-419921875000000000000/2031986983033539872081), 2⟩, ⟨5, (201/560), (151/420), 0, 0, (18584930989/10000000000), (-27500000000000000000000/130094516912482991618603), 2⟩],
   (-6554115050770971335280056017148829081/11014445134661963357000000000000000000)⟩

theorem checked0 : input0.check 15 strip301Cell0 strip301Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [(-1/4), (10983/8192)],
   [⟨5, (43/120), (201/560), 0, 0, (1161135419/625000000), (-419921875000000000000/2031986983033539872081), 2⟩, ⟨5, (201/560), (151/420), 0, 0, (18584930989/10000000000), (-27500000000000000000000/130094516912482991618603), 2⟩],
   [⟨5, (43/120), (151/420), (1/2), (2498089293/5000000000), (18584930989/10000000000), (19531250000000000000/338787804530279857557), 2⟩],
   (-4330382529011390609823/7009192358421249409000)⟩

theorem checked1 : input1.check 15 strip301Cell1 strip301Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip301Box0.domain 15)
  | 0 => some ⟨strip301Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip301Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip301Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip301
