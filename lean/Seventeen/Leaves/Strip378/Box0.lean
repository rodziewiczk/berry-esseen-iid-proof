module

public import Seventeen.CountPlacement.Strip378

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip378

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨7, (9/20), (757/1680), 0, 0, (10257321631/5000000000), (-5545000000000000000000/17232300336798891759261), 2⟩, ⟨7, (757/1680), (379/840), 0, 0, (20517065377/10000000000), (-70375000000000000000000/215429186409891109341609), 2⟩],
   [⟨7, (9/20), (379/840), (1/2), (5075605299/10000000000), (20517065377/10000000000), (-1625000000000000000000/19584471491808282667419), 2⟩],
   (-377553072864847347752569619152119399/1605558495991688616640625000000000000)⟩

theorem checked0 : input0.check 17 strip378Cell0 strip378Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [(3/2)],
   [⟨8, (9/20), (379/840), (-1/2), (-503718593/1000000000), (20517065377/10000000000), (-1625000000000000000000/19584471491808282667419), 2⟩],
   [⟨8, (9/20), (379/840), 0, (55179447/5000000000), (20517065377/10000000000), (1385000000000000000000/8617167458129438706519), 2⟩],
   (546897786270490661/985037562630000000)⟩

theorem checked1 : input1.check 17 strip378Cell1 strip378Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨8, (1531457853581841/3400000000000000), (379/840), 0, (22557101/1250000000), (20517065377/10000000000), (1385000000000000000000/8617167458129438706519), 2⟩],
   [⟨8, (1531457853581841/3400000000000000), (379/840), (1/2), (1280830519/2500000000), (20517065377/10000000000), (3485000000000000000000/8617167458129438706519), 3⟩],
   (7902673011608590051450000000000000000000/14237475970171934752722541617014786290221)⟩

theorem checked2 : input2.check 17 strip378Cell2 strip378Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip378Box0.domain 17)
  | 0 => some ⟨strip378Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip378Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip378Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip378Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip378
