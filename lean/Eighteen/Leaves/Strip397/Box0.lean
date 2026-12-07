module

public import Eighteen.CountPlacement.Strip397

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip397

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨8, (397/840), (227/480), 0, 0, (661939391/312500000), (-2562500000000000000000/10591030254911055919749), 2⟩, ⟨8, (227/480), (53/112), 0, 0, (211827417/100000000), (-362500000000000000000/1482791918980788800433), 2⟩, ⟨8, (53/112), (199/420), 0, 0, (21184081433/10000000000), (-37000000000000000000000/148288569996516674678541), 2⟩],
   [⟨8, (397/840), (199/420), (1/2), (5028625651/10000000000), (21184081433/10000000000), (-2000000000000000000000/148288569996516674678541), 2⟩],
   (-50544473420806392789334615064955737/4486942856248970881375000000000000000)⟩

theorem checked0 : input0.check 18 strip397Cell0 strip397Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨9, (397/840), (199/420), (-1/2), (-618730149/1250000000), (21184081433/10000000000), (-2000000000000000000000/148288569996516674678541), 2⟩],
   [⟨9, (397/840), (199/420), 0, (7040669/312500000), (21184081433/10000000000), (6250000000000000000/28084956444365551409), 3⟩],
   (8423845031205858051/18292405748761562500)⟩

theorem checked1 : input1.check 18 strip397Cell1 strip397Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip397Box0.domain 18)
  | 0 => some ⟨strip397Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip397Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip397Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip397
