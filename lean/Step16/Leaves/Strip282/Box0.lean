module

public import Step16.CountPlacement.Strip282

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip282

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (47/140), (283/840), (-1/2), (-968644973/2000000000), (18906081279/10000000000), (-2750000000/5838642747), 3⟩],
   [⟨5, (47/140), (113/336), 0, 0, (9448924341/5000000000), (-2000000000/9921370557), 2⟩, ⟨5, (113/336), (283/840), 0, 0, (18906081279/10000000000), (-20500000000/99256926699), 2⟩],
   (-7214570413938692308042360631377962849/11728476726237979418125000000000000000)⟩

theorem checked0 : input0.check 16 strip282Cell0 strip282Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (47/140), (113/336), 0, 0, (9448924341/5000000000), (-2000000000/9921370557), 2⟩, ⟨5, (113/336), (283/840), 0, 0, (18906081279/10000000000), (-20500000000/99256926699), 2⟩],
   [⟨5, (47/140), (283/840), (1/4), (124373153/500000000), (18906081279/10000000000), (-7375000000/99256926699), 2⟩],
   (-997580039075255026846/1584929287329456678125)⟩

theorem checked1 : input1.check 16 strip282Cell1 strip282Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip282Box0.domain 16)
  | 0 => some ⟨strip282Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip282Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip282Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip282
