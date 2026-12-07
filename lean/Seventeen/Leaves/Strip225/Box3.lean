module

public import Seventeen.CountPlacement.Strip225

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip225

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (15/56), (113/420), (-1/2), (-4366651687/10000000000), (18284520671/10000000000), (-15500000000000000000000/383974934053643167713093), 2⟩],
   [⟨5, (15/56), (113/420), 0, (979167041/10000000000), (18284520671/10000000000), (895000000000000000000/3839749341403215134517), 3⟩],
   (558530000000/544696572291)⟩

theorem checked11 : input11.check 17 strip225Cell11 strip225Box3.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (15/56), (113/420), 0, (979167041/10000000000), (18284520671/10000000000), (895000000000000000000/3839749341403215134517), 3⟩],
   [⟨5, (15/56), (113/420), (1/2), (1496510233/2500000000), (18284520671/10000000000), (1945000000000000000000/3839749341403215134517), 4⟩],
   (3162237424933292797/2075825351718750000)⟩

theorem checked12 : input12.check 17 strip225Cell12 strip225Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip225Box3.domain 17)
  | 11 => some ⟨strip225Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip225Cell12, input12.certify checked12⟩
  | _ => none

theorem covers3 : strip225Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip225
