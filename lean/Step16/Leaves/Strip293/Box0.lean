module

public import Step16.CountPlacement.Strip293

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip293

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨5, (293/840), (7/20), (-1/2), (-1181176421/2500000000), (19078784029/10000000000), (-2750000000/4769696007), 3⟩],
   [⟨5, (293/840), (587/1680), 0, 0, (4767819987/2500000000), (-15500000000/50062109853), 2⟩, ⟨5, (587/1680), (7/20), 0, 0, (19078784029/10000000000), (-500000000/1589898669), 2⟩],
   (-18863399217446502844771234034017765219/19918487012509730037695312500000000000)⟩

theorem checked0 : input0.check 16 strip293Cell0 strip293Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨1,
   [(-1/4), (10753/8192)],
   [⟨5, (293/840), (587/1680), 0, 0, (4767819987/2500000000), (-15500000000/50062109853), 2⟩, ⟨5, (587/1680), (7/20), 0, 0, (19078784029/10000000000), (-500000000/1589898669), 2⟩],
   [⟨5, (293/840), (7/20), (1/2), (6339327/12500000), (19078784029/10000000000), (-250000000/4769696007), 2⟩],
   (-137619665900696589242529/227639851571539771859375)⟩

theorem checked1 : input1.check 16 strip293Cell1 strip293Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip293Box0.domain 16)
  | 0 => some ⟨strip293Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip293Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip293Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip293
