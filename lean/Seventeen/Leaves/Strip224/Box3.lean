module

public import Seventeen.CountPlacement.Strip224

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip224

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input13 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (4/15), (15/56), (-1/2), (-1083620997/2500000000), (4564718499/2500000000), (-3750000000000000000000/127812117969684822389023), 2⟩],
   [⟨5, (4/15), (15/56), 0, (1027321669/10000000000), (4564718499/2500000000), (7812500000000000000000/31953029499644390190067), 3⟩],
   (52362187500/48643830257)⟩

theorem checked13 : input13.check 17 strip224Cell13 strip224Box3.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (4/15), (15/56), 0, (1027321669/10000000000), (4564718499/2500000000), (7812500000000000000000/31953029499644390190067), 3⟩],
   [⟨5, (4/15), (15/56), (1/2), (60327423/100000000), (4564718499/2500000000), (16562500000000000000000/31953029499644390190067), 4⟩],
   (47622353631313086171/31132051364480000000)⟩

theorem checked14 : input14.check 17 strip224Cell14 strip224Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip224Box3.domain 17)
  | 13 => some ⟨strip224Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip224Cell14, input14.certify checked14⟩
  | _ => none

theorem covers3 : strip224Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip224
