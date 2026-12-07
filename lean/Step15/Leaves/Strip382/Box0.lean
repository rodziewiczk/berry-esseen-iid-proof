module

public import Step15.CountPlacement.Strip382

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip382

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨6, (191/420), (383/840), 0, (39257039/5000000000), (19289627029/10000000000), (-29375000000000000000000/67513694594381138426309), 3⟩],
   [⟨6, (191/420), (383/840), (1/2), (331258313/625000000), (19289627029/10000000000), (-11875000000000000000000/67513694594381138426309), 2⟩],
   (-120651934596528351147992360809862867937/241481400197628882008510000000000000000)⟩

theorem checked0 : input0.check 15 strip382Cell0 strip382Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (191/420), (383/840), (-1/2), (-1264381441/2500000000), (19289627029/10000000000), (-11875000000000000000000/67513694594381138426309), 2⟩],
   [⟨7, (191/420), (383/840), 0, (18770773/5000000000), (19289627029/10000000000), (39062500000000000000/468845101444125084021), 2⟩],
   (31417312500000/108899024219233)⟩

theorem checked1 : input1.check 15 strip382Cell1 strip382Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (191/420), (383/840), 0, (18770773/5000000000), (19289627029/10000000000), (39062500000000000000/468845101444125084021), 2⟩],
   [⟨7, (191/420), (383/840), (1/2), (5020326837/10000000000), (19289627029/10000000000), (1445312500000000000000/4219605912997125756189), 3⟩],
   (6530599433180591811/11403039185260000000)⟩

theorem checked2 : input2.check 15 strip382Cell2 strip382Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip382Box0.domain 15)
  | 0 => some ⟨strip382Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip382Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip382Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip382Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip382
