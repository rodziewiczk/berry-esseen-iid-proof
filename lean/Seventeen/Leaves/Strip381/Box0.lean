module

public import Seventeen.CountPlacement.Strip381

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip381

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨7, (127/280), (109/240), 0, 0, (513218289/250000000), (-1081250000000000000000/3079309733932901080887), 2⟩, ⟨7, (109/240), (191/420), 0, 0, (20530975989/10000000000), (-76750000000000000000000/215575247880220210384479), 2⟩],
   [⟨7, (127/280), (191/420), (1/2), (320397277/625000000), (20530975989/10000000000), (-24250000000000000000000/215575247880220210384479), 2⟩],
   (-85438384010124532739761777186581/258545986195482189453125000000000)⟩

theorem checked0 : input0.check 17 strip381Cell0 strip381Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨8, (127/280), (191/420), (-1/2), (-252966131/500000000), (20530975989/10000000000), (-24250000000000000000000/215575247880220210384479), 2⟩],
   [⟨8, (127/280), (191/420), 0, (16205161/2500000000), (20530975989/10000000000), (5650000000000000000000/43115049584713020826191), 2⟩],
   (5026770000000/10748359574231)⟩

theorem checked1 : input1.check 17 strip381Cell1 strip381Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨8, (127/280), (191/420), 0, (16205161/2500000000), (20530975989/10000000000), (5650000000000000000000/43115049584713020826191), 2⟩],
   [⟨8, (127/280), (191/420), (1/2), (5022229459/10000000000), (20530975989/10000000000), (16150000000000000000000/43115049584713020826191), 3⟩],
   (21454696026143009/39645588593475000)⟩

theorem checked2 : input2.check 17 strip381Cell2 strip381Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip381Box0.domain 17)
  | 0 => some ⟨strip381Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip381Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip381Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip381Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip381
