module

public import Step15.CountPlacement.Strip314

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip314

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨1,
   [],
   [⟨5, (157/420), (629/1680), 0, 0, (9372016249/5000000000), (-718750000000000000000/2186803791266679080377), 2⟩, ⟨5, (629/1680), (3/8), 0, 0, (18750000001/10000000000), (-3125000000000000000000/9374999998528668706337), 2⟩],
   [⟨5, (157/420), (3/8), (1/4), (247484663/1000000000), (18750000001/10000000000), (-1875000000000000000000/9374999998528668706337), 2⟩],
   (-32281060796935655873543533302307431/55253119973517017568800000000000000)⟩

theorem checked2 : input2.check 15 strip314Cell2 strip314Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨1,
   [0],
   [⟨5, (157/420), (3/8), (1/4), (247484663/1000000000), (18750000001/10000000000), (-1875000000000000000000/9374999998528668706337), 2⟩],
   [⟨5, (157/420), (3/8), (1/2), (5067836349/10000000000), (18750000001/10000000000), (-625000000000000000000/9374999998528668706337), 2⟩],
   (-12107068520625000000/69066399966896271961)⟩

theorem checked3 : input3.check 15 strip314Cell3 strip314Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (157/420), (3/8), (-1/2), (-4906340281/10000000000), (18750000001/10000000000), (-625000000000000000000/9374999998528668706337), 2⟩],
   [⟨6, (157/420), (3/8), 0, (164328743/5000000000), (18750000001/10000000000), (39062500000000000000/195312500009741270709), 3⟩],
   (70476820838980734213/199771628954033000000)⟩

theorem checked4 : input4.check 15 strip314Cell4 strip314Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip314Box1.domain 15)
  | 2 => some ⟨strip314Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip314Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip314Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip314Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip314
