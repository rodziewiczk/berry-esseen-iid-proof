module

public import Seventeen.CountPlacement.Strip385

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip385

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨7, (11/24), (193/420), 0, (2155207/2000000000), (410957347/200000000), (-310000000000000000000/784554935040651645339), 3⟩],
   [⟨7, (11/24), (193/420), (1/2), (5203774583/10000000000), (410957347/200000000), (-1310000000000000000000/8630104285447168098729), 2⟩],
   (-27501451122696315633918448833486619/60083408973852550000000000000000000)⟩

theorem checked0 : input0.check 17 strip385Cell0 strip385Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨8, (11/24), (193/420), (-1/2), (-5080067667/10000000000), (410957347/200000000), (-1310000000000000000000/8630104285447168098729), 2⟩],
   [⟨8, (11/24), (193/420), 0, (210591/156250000), (410957347/200000000), (19750000000000000000000/215752607179524139230639), 2⟩],
   (119685000000/356256517903)⟩

theorem checked1 : input1.check 17 strip385Cell1 strip385Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨8, (11/24), (193/420), 0, (210591/156250000), (410957347/200000000), (19750000000000000000000/215752607179524139230639), 2⟩],
   [⟨8, (11/24), (193/420), (1/2), (4990646729/10000000000), (410957347/200000000), (72250000000000000000000/215752607179524139230639), 3⟩],
   (105297053932237293/201502555375000000)⟩

theorem checked2 : input2.check 17 strip385Cell2 strip385Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip385Box0.domain 17)
  | 0 => some ⟨strip385Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip385Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip385Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip385Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip385
