module

public import Seventeen.CountPlacement.Strip400

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip400

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨8, (10/21), (401/840), (-1/2), (-5076137909/10000000000), (10297211319/5000000000), (-5875000000000000000000/19658312515058318591721), 3⟩],
   [⟨8, (10/21), (267/560), 0, 0, (20593296599/10000000000), (-3687500000000000000000/72076538093644776734889), 2⟩, ⟨8, (267/560), (401/840), 0, 0, (10297211319/5000000000), (-12125000000000000000000/216241437665641504508931), 2⟩],
   (-41988750772359310918686064433/279711767763452148437500000000)⟩

theorem checked0 : input0.check 17 strip400Cell0 strip400Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨8, (10/21), (267/560), 0, 0, (20593296599/10000000000), (-3687500000000000000000/72076538093644776734889), 2⟩, ⟨8, (267/560), (401/840), 0, 0, (10297211319/5000000000), (-12125000000000000000000/216241437665641504508931), 2⟩],
   [⟨8, (10/21), (401/840), (1/2), (198579269/400000000), (10297211319/5000000000), (40375000000000000000000/216241437708986559830163), 2⟩],
   (31071199002450327/68672007910000000)⟩

theorem checked1 : input1.check 17 strip400Cell1 strip400Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip400Box0.domain 17)
  | 0 => some ⟨strip400Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip400Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip400Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip400
