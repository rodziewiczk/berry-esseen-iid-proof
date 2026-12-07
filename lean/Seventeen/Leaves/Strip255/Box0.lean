module

public import Seventeen.CountPlacement.Strip255

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip255

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(73/64),
   [0],
   [⟨4, (17/56), (32/105), (1/4), (3268714097/10000000000), (3795784749/2000000000), (-48875000000000000000000/99639349639360958103831), 3⟩],
   [⟨4, (17/56), (32/105), (1/2), (2943889507/5000000000), (3795784749/2000000000), (-3250000000000000000000/9058122694487359827621), 3⟩],
   (-1637582698259429687424818900449473303/1394489349450480111816406250000000000)⟩

theorem checked0 : input0.check 17 strip255Cell0 strip255Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (17/56), (32/105), (-1/2), (-1202380001/2500000000), (3795784749/2000000000), (-3250000000000000000000/9058122694487359827621), 3⟩],
   [⟨5, (17/56), (32/105), 0, (56890251/5000000000), (3795784749/2000000000), (-500000000000000000000/5244176296808471479149), 2⟩],
   (-861958927009405789916541/1373035667151241956250000)⟩

theorem checked1 : input1.check 17 strip255Cell1 strip255Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip255Box0.domain 17)
  | 0 => some ⟨strip255Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip255Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip255Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip255
