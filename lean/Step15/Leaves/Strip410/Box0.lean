module

public import Step15.CountPlacement.Strip410

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip410

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨7, (41/84), (821/1680), 0, 0, (9679981173/5000000000), (-23125000000000000000000/135519736414284705840567), 2⟩, ⟨7, (821/1680), (137/280), 0, 0, (9680235097/5000000000), (-23750000000000000000000/135523291355984489014141), 2⟩],
   [⟨7, (41/84), (137/280), (1/2), (2536318519/5000000000), (9680235097/5000000000), (3906250000000000000/47056698396920265417), 2⟩],
   (502677000000/1762500212419)⟩

theorem checked0 : input0.check 15 strip410Cell0 strip410Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨8, (41/84), (137/280), (-1/2), (-4679917253/10000000000), (9680235097/5000000000), (3906250000000000000/47056698396920265417), 2⟩],
   [⟨8, (41/84), (137/280), 0, (115997923/2000000000), (9680235097/5000000000), (144531250000000000000/423510285572282388753), 3⟩],
   (230865406752614994297/550781316380937500000)⟩

theorem checked1 : input1.check 15 strip410Cell1 strip410Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip410Box0.domain 15)
  | 0 => some ⟨strip410Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip410Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip410Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip410
