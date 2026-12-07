module

public import Eighteen.CountPlacement.Strip399

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip399

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨8, (19/40), (799/1680), 0, 0, (21187919523/10000000000), (-9812500000000000000000/37078859160426108918123), 2⟩, ⟨8, (799/1680), (10/21), 0, 0, (4237827707/2000000000), (-5000000000000000000000/18540496216144242016173), 2⟩],
   [⟨8, (19/40), (10/21), (1/2), (5056767257/10000000000), (4237827707/2000000000), (-625000000000000000000/18540496216144242016173), 2⟩],
   (-16523786820230880149979505208444897/209421650299007995200000000000000000)⟩

theorem checked0 : input0.check 18 strip399Cell0 strip399Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨9, (19/40), (10/21), (-1/2), (-1242461827/2500000000), (4237827707/2000000000), (-625000000000000000000/18540496216144242016173), 2⟩],
   [⟨9, (19/40), (10/21), 0, (95376039/5000000000), (4237827707/2000000000), (375000000000000000000/1854049621986092265427), 3⟩],
   (2247932276197617097/4981261722780000000)⟩

theorem checked1 : input1.check 18 strip399Cell1 strip399Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip399Box0.domain 18)
  | 0 => some ⟨strip399Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip399Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip399Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip399
