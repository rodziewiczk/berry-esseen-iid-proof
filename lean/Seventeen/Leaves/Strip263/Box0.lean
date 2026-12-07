module

public import Seventeen.CountPlacement.Strip263

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip263

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (263/840), (11/35), (-1/2), (-599019707/1250000000), (4785181207/2500000000), (-59000000000000000000000/133985073772674499904221), 3⟩],
   [⟨5, (263/840), (11/35), 0, (39273339/10000000000), (4785181207/2500000000), (-24000000000000000000000/133985073772674499904221), 2⟩],
   (-27244877275622455941885737528651930086103533712701/44476230875605742887000000000000000000000000000000)⟩

theorem checked0 : input0.check 17 strip263Cell0 strip263Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip263Box0.domain 17)
  | 0 => some ⟨strip263Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip263Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip263
