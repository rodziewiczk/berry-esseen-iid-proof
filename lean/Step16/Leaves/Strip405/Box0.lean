module

public import Step16.CountPlacement.Strip405

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip405

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨7, (27/56), (29/60), 0, (19109933/5000000000), (19988885801/10000000000), (-110000000/299833287), 3⟩],
   [⟨7, (27/56), (29/60), (1/2), (524758091/1000000000), (19988885801/10000000000), (-35000000/299833287), 2⟩],
   (-394461762678078109919186029247931/1167307906103732750000000000000000)⟩

theorem checked0 : input0.check 16 strip405Cell0 strip405Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨8, (27/56), (29/60), (-1/2), (-997992781/2000000000), (19988885801/10000000000), (-35000000/299833287), 2⟩],
   [⟨8, (27/56), (29/60), 0, (129997321/10000000000), (19988885801/10000000000), (8000000000000000000000/59966657412014991664353), 2⟩],
   (986079133058608449/2264179625046875000)⟩

theorem checked1 : input1.check 16 strip405Cell1 strip405Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [0],
   [⟨8, (1931902528339487/4000000000000000), (29/60), 0, (129320583/5000000000), (19988885801/10000000000), (8000000000000000000000/59966657412014991664353), 2⟩],
   [⟨8, (1931902528339487/4000000000000000), (29/60), (1/2), (5205074477/10000000000), (19988885801/10000000000), (23000000000000000000000/59966657412014991664353), 3⟩],
   (2173398905516932908000000000000000000000/4991307646953114142664889283469964697327)⟩

theorem checked2 : input2.check 16 strip405Cell2 strip405Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip405Box0.domain 16)
  | 0 => some ⟨strip405Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip405Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip405Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip405Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip405
