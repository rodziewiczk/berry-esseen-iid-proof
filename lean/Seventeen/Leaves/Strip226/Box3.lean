module

public import Seventeen.CountPlacement.Strip226

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip226

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input15 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (113/420), (227/840), (-1/2), (-1099365059/2500000000), (114437499/62500000), (-3950000000000000000000/76901999317431959123607), 2⟩],
   [⟨5, (113/420), (227/840), 0, (466238507/5000000000), (114437499/62500000), (171875000000000000000/775221767487577159533), 3⟩],
   (49988435000000/51280787197153)⟩

theorem checked15 : input15.check 17 strip226Cell15 strip226Box3.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (113/420), (227/840), 0, (466238507/5000000000), (114437499/62500000), (171875000000000000000/775221767487577159533), 3⟩],
   [⟨5, (113/420), (227/840), (1/2), (2970388183/5000000000), (114437499/62500000), (11890625000000000000000/24031874792114891945523), 3⟩],
   (12175755030199233711/8012622999555156250)⟩

theorem checked16 : input16.check 17 strip226Cell16 strip226Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip226Box3.domain 17)
  | 15 => some ⟨strip226Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip226Cell16, input16.certify checked16⟩
  | _ => none

theorem covers3 : strip226Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip226
