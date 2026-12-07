module

public import Eighteen.CountPlacement.Strip405

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip405

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨8, (27/56), (811/1680), 0, 0, (662517429/312500000), (-24125000000000000000000/74201952045987072971937), 2⟩, ⟨8, (811/1680), (29/60), 0, 0, (2650176881/1250000000), (-140000000000000000000/424028300926276110051), 2⟩],
   [⟨8, (27/56), (29/60), (1/2), (103156993/200000000), (2650176881/1250000000), (-40000000000000000000/424028300926276110051), 2⟩],
   (-181305255280926705655056914597647631/642022094178826948125000000000000000)⟩

theorem checked0 : input0.check 18 strip405Cell0 strip405Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨9, (27/56), (29/60), (-1/2), (-313379917/625000000), (2650176881/1250000000), (-40000000000000000000/424028300926276110051), 2⟩],
   [⟨9, (27/56), (29/60), 0, (10380167/1000000000), (2650176881/1250000000), (37500000000000000000/265017688132018042639), 3⟩],
   (51739376594465824033/122265699752531250000)⟩

theorem checked1 : input1.check 18 strip405Cell1 strip405Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip405Box0.domain 18)
  | 0 => some ⟨strip405Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip405Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip405Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip405
