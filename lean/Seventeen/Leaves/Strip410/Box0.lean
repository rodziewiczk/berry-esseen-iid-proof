module

public import Seventeen.CountPlacement.Strip410

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip410

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨8, (41/84), (821/1680), 0, 0, (10305126891/5000000000), (-5875000000000000000000/39346848127890383369121), 2⟩, ⟨8, (821/1680), (137/280), 0, 0, (5152698607/2500000000), (-22250000000000000000000/144275560993369258269971), 2⟩],
   [⟨8, (41/84), (137/280), (1/2), (1255986457/2500000000), (5152698607/2500000000), (212500000000000000000/2404592683704433160211), 2⟩],
   (569700600000/1762500212419)⟩

theorem checked0 : input0.check 17 strip410Cell0 strip410Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨9, (41/84), (137/280), (-1/2), (-1182745911/2500000000), (5152698607/2500000000), (212500000000000000000/2404592683704433160211), 2⟩],
   [⟨9, (41/84), (137/280), 0, (101591867/2000000000), (5152698607/2500000000), (2387500000000000000000/7213778051113299480633), 3⟩],
   (44454911062595742261/110156263276187500000)⟩

theorem checked1 : input1.check 17 strip410Cell1 strip410Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip410Box0.domain 17)
  | 0 => some ⟨strip410Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip410Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip410Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip410
