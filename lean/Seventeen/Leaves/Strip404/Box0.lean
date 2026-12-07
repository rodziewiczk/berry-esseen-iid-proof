module

public import Seventeen.CountPlacement.Strip404

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip404

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨8, (101/210), (27/56), (-1/2), (-5054797711/10000000000), (824095051/400000000), (-48750000000000000000000/144216633922355023909033), 3⟩],
   [⟨8, (101/210), (809/1680), 0, 0, (2575185571/1250000000), (-2445312500000000000000/27039448493459572351797), 2⟩, ⟨8, (809/1680), (27/56), 0, 0, (824095051/400000000), (-1250000000000000000000/13110603083850456719003), 2⟩],
   (-3656943253280825680037152670309548601/13146983327083998225625000000000000000)⟩

theorem checked0 : input0.check 17 strip404Cell0 strip404Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨8, (101/210), (809/1680), 0, 0, (2575185571/1250000000), (-2445312500000000000000/27039448493459572351797), 2⟩, ⟨8, (809/1680), (27/56), 0, 0, (824095051/400000000), (-1250000000000000000000/13110603083850456719003), 2⟩],
   [⟨8, (101/210), (27/56), (1/2), (2490346801/5000000000), (824095051/400000000), (332031250000000000000/2253384905488308452497), 2⟩],
   (147547662086160567/340377744672500000)⟩

theorem checked1 : input1.check 17 strip404Cell1 strip404Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip404Box0.domain 17)
  | 0 => some ⟨strip404Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip404Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip404Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip404
