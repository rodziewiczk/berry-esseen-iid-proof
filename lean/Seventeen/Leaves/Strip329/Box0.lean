module

public import Seventeen.CountPlacement.Strip329

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip329

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨6, (47/120), (659/1680), 0, 0, (10065625351/5000000000), (-140375000000000000000000/422756264675029003542747), 2⟩, ⟨6, (659/1680), (11/28), 0, 0, (20136650513/10000000000), (-1250000000000000000000/3709382989001822144859), 2⟩],
   [⟨6, (47/120), (11/28), (1/2), (5033995557/10000000000), (20136650513/10000000000), (-6250000000000000000000/70478276791034620752321), 2⟩],
   (-107523635823263513201832294284931288629/428669179539609631938750000000000000000)⟩

theorem checked0 : input0.check 17 strip329Cell0 strip329Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (47/120), (11/28), (-1/2), (-1004885211/2000000000), (20136650513/10000000000), (-6250000000000000000000/70478276791034620752321), 2⟩],
   [⟨7, (47/120), (11/28), 0, (149001643/10000000000), (20136650513/10000000000), (11250000000000000000000/70478276805482583934897), 2⟩],
   (1962834000000/3349498801133)⟩

theorem checked1 : input1.check 17 strip329Cell1 strip329Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (47/120), (11/28), 0, (149001643/10000000000), (20136650513/10000000000), (11250000000000000000000/70478276805482583934897), 2⟩],
   [⟨7, (47/120), (11/28), (1/2), (5114410381/10000000000), (20136650513/10000000000), (28750000000000000000000/70478276805482583934897), 3⟩],
   (2104968238374703149/2616795938385156250)⟩

theorem checked2 : input2.check 17 strip329Cell2 strip329Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip329Box0.domain 17)
  | 0 => some ⟨strip329Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip329Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip329Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip329Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip329
