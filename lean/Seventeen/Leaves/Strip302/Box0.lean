module

public import Seventeen.CountPlacement.Strip302

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip302

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(73/64),
   [0],
   [⟨5, (151/420), (101/280), (1/4), (36581809/125000000), (247493413/125000000), (-3250000000000000000000/7294542698723776441869), 3⟩],
   [⟨5, (151/420), (101/280), (1/2), (2784389757/5000000000), (247493413/125000000), (-14750000000000000000000/46198770425250584131837), 2⟩],
   (-9393360644924618285411903963932362601/9570630992780447814814453125000000000)⟩

theorem checked0 : input0.check 17 strip302Cell0 strip302Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (151/420), (101/280), (-1/2), (-5042907519/10000000000), (247493413/125000000), (-14750000000000000000000/46198770425250584131837), 2⟩],
   [⟨6, (151/420), (121/336), 0, 0, (19792337977/10000000000), (-12812500000000000000000/207819548750585497816167), 2⟩, ⟨6, (121/336), (101/280), 0, 0, (247493413/125000000), (-9250000000000000000000/138596311275751752395511), 2⟩],
   (-179179264049734375000/980032613660717856237)⟩

theorem checked1 : input1.check 17 strip302Cell1 strip302Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (151/420), (121/336), 0, 0, (19792337977/10000000000), (-12812500000000000000000/207819548750585497816167), 2⟩, ⟨6, (121/336), (101/280), 0, 0, (247493413/125000000), (-9250000000000000000000/138596311275751752395511), 2⟩],
   [⟨6, (151/420), (101/280), (1/4), (153300799/625000000), (247493413/125000000), (412500000000000000000/6929815565232355315891), 2⟩],
   (48592110000000/194914680570593)⟩

theorem checked2 : input2.check 17 strip302Cell2 strip302Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨6, (151/420), (101/280), (1/4), (153300799/625000000), (247493413/125000000), (412500000000000000000/6929815565232355315891), 2⟩],
   [⟨6, (151/420), (101/280), (1/2), (4965660859/10000000000), (247493413/125000000), (1287500000000000000000/6929815565232355315891), 2⟩],
   (136560585000000/194914680570593)⟩

theorem checked3 : input3.check 17 strip302Cell3 strip302Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨7, (151/420), (101/280), (-1/2), (-4370656593/10000000000), (247493413/125000000), (1287500000000000000000/6929815565232355315891), 2⟩],
   [⟨7, (151/420), (101/280), 0, (135315437/1250000000), (247493413/125000000), (3037500000000000000000/6929815565232355315891), 3⟩],
   (241378743355868955753/243643350713241250000)⟩

theorem checked4 : input4.check 17 strip302Cell4 strip302Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip302Box0.domain 17)
  | 0 => some ⟨strip302Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip302Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip302Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip302Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip302Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip302Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip302
