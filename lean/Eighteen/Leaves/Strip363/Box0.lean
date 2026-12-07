module

public import Eighteen.CountPlacement.Strip363

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip363

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨7, (121/280), (727/1680), 0, 0, (21020383087/10000000000), (-55250000000000000000000/147142681579720141518231), 2⟩, ⟨7, (727/1680), (13/30), 0, 0, (10511898021/5000000000), (-8000000000000000000000/21023796041176790456631), 2⟩],
   [⟨7, (121/280), (13/30), (1/2), (25548411/50000000), (10511898021/5000000000), (-1000000000000000000000/7007932013725596818877), 2⟩],
   (-301391555358743321857562140554252987/687451266372971870000000000000000000)⟩

theorem checked0 : input0.check 18 strip363Cell0 strip363Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨8, (121/280), (13/30), (-1/2), (-1279204403/2500000000), (10511898021/5000000000), (-1000000000000000000000/7007932013725596818877), 2⟩],
   [⟨8, (121/280), (727/1680), 0, 0, (21020383087/10000000000), (360107421875000000/3592350625230793657), 2⟩, ⟨8, (727/1680), (13/30), 0, 0, (10511898021/5000000000), (4000000000000000/42047592090848773), 2⟩],
   (34628860000000/95305005456837)⟩

theorem checked1 : input1.check 18 strip363Cell1 strip363Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨8, (121/280), (727/1680), 0, 0, (21020383087/10000000000), (360107421875000000/3592350625230793657), 2⟩, ⟨8, (727/1680), (13/30), 0, 0, (10511898021/5000000000), (4000000000000000/42047592090848773), 2⟩],
   [⟨8, (121/280), (13/30), (1/2), (310265213/625000000), (10511898021/5000000000), (14000000000000000/42047592090848773), 3⟩],
   (3055106854428481377/4963802367543593750)⟩

theorem checked2 : input2.check 18 strip363Cell2 strip363Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip363Box0.domain 18)
  | 0 => some ⟨strip363Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip363Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip363Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip363Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip363
