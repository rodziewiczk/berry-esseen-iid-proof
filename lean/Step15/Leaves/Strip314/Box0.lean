module

public import Step15.CountPlacement.Strip314

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip314

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨5, (157/420), (3/8), (-1/2), (-4749880413/10000000000), (18750000001/10000000000), (-5625000000000000000000/9374999998528668706337), 3⟩],
   [⟨5, (157/420), (629/1680), 0, 0, (9372016249/5000000000), (-718750000000000000000/2186803791266679080377), 2⟩, ⟨5, (629/1680), (3/8), 0, 0, (18750000001/10000000000), (-3125000000000000000000/9374999998528668706337), 2⟩],
   (-15355957546959720737281235229444160149/15914284002791552522375000000000000000)⟩

theorem checked0 : input0.check 15 strip314Cell0 strip314Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨1,
   [],
   [⟨5, (157/420), (629/1680), 0, 0, (9372016249/5000000000), (-718750000000000000000/2186803791266679080377), 2⟩, ⟨5, (629/1680), (3/8), 0, 0, (18750000001/10000000000), (-3125000000000000000000/9374999998528668706337), 2⟩],
   [⟨5, (157/420), (3/8), (1/2), (5067836349/10000000000), (18750000001/10000000000), (-625000000000000000000/9374999998528668706337), 2⟩],
   (-3449813946666662551487103/5820081006735196351040000)⟩

theorem checked1 : input1.check 15 strip314Cell1 strip314Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip314Box0.domain 15)
  | 0 => some ⟨strip314Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip314Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip314Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip314
