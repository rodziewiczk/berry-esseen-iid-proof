module

public import Step16.CountPlacement.Strip409

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip409

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨8, (409/840), (41/84), (-1/2), (-312744161/625000000), (19994330263/10000000000), (-3250000000/20994046773), 2⟩],
   [⟨8, (409/840), (41/84), 0, (88575657/10000000000), (19994330263/10000000000), (20000000000000000000000/209940467772052485116943), 2⟩],
   (98301280000000/293697551867329)⟩

theorem checked0 : input0.check 16 strip409Cell0 strip409Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [0],
   [⟨8, (409/840), (41/84), 0, (88575657/10000000000), (19994330263/10000000000), (20000000000000000000000/209940467772052485116943), 2⟩],
   [⟨8, (409/840), (41/84), (1/2), (2528567293/5000000000), (19994330263/10000000000), (72500000000000000000000/209940467772052485116943), 3⟩],
   (305359455714035295699/734243879668322500000)⟩

theorem checked1 : input1.check 16 strip409Cell1 strip409Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip409Box0.domain 16)
  | 0 => some ⟨strip409Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip409Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip409Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip409
