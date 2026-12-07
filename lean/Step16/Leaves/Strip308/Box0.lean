module

public import Step16.CountPlacement.Strip308

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip308

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [(-1/4), (10477/8192)],
   [⟨5, (11/30), (103/280), 0, (69748193/5000000000), (4822222157/2500000000), (-3875000000/8438888773), 3⟩],
   [⟨5, (11/30), (103/280), (1/4), (2650900473/10000000000), (4822222157/2500000000), (-2781250000/8438888773), 2⟩],
   (-1660154661172318834095792438170179669/1725960069785536928750000000000000000)⟩

theorem checked0 : input0.check 16 strip308Cell0 strip308Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(69/64),
   [0],
   [⟨5, (11/30), (103/280), (1/4), (2650900473/10000000000), (4822222157/2500000000), (-2781250000/8438888773), 2⟩],
   [⟨5, (11/30), (103/280), (1/2), (1054349699/2000000000), (4822222157/2500000000), (-1687500000/8438888773), 2⟩],
   (-515114236937500000/878670580981727891)⟩

theorem checked1 : input1.check 16 strip308Cell1 strip308Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (11/30), (103/280), (-1/2), (-5033228691/10000000000), (4822222157/2500000000), (-1687500000/8438888773), 2⟩],
   [⟨6, (11/30), (103/280), 0, (57853771/10000000000), (4822222157/2500000000), (8000000000000000000000/135022220396033755555099), 2⟩],
   (119685000000/503579658241)⟩

theorem checked2 : input2.check 16 strip308Cell2 strip308Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (11/30), (103/280), 0, (57853771/10000000000), (4822222157/2500000000), (8000000000000000000000/135022220396033755555099), 2⟩],
   [⟨6, (11/30), (103/280), (1/4), (1296930049/5000000000), (4822222157/2500000000), (25500000000000000000000/135022220396033755555099), 2⟩],
   (6614623963190474217/20143186329640000000)⟩

theorem checked3 : input3.check 16 strip308Cell3 strip308Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip308Box0.domain 16)
  | 0 => some ⟨strip308Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip308Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip308Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip308Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip308Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip308
