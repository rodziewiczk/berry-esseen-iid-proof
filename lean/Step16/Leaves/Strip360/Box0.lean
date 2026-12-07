module

public import Step16.CountPlacement.Strip360

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip360

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨6, (3/7), (361/840), 0, (56967627/10000000000), (990084057/500000000), (-11500000000/25989706491), 3⟩],
   [⟨6, (3/7), (361/840), (1/2), (1311667901/2500000000), (990084057/500000000), (-4937500000/25989706491), 2⟩],
   (-810639244593918269159890439753600859/1454963265307771810000000000000000000)⟩

theorem checked0 : input0.check 16 strip360Cell0 strip360Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (3/7), (361/840), (-1/2), (-5103106503/10000000000), (990084057/500000000), (-4937500000/25989706491), 2⟩],
   [⟨7, (3/7), (103/240), 0, 0, (9899144183/5000000000), (1000000000000000000000/14848716276003712179069), 2⟩, ⟨7, (103/240), (361/840), 0, 0, (990084057/500000000), (5200000000000000000000/83167060788020791765197), 2⟩],
   (3490812500/14846149779)⟩

theorem checked1 : input1.check 16 strip360Cell1 strip360Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (3/7), (103/240), 0, 0, (9899144183/5000000000), (1000000000000000000000/14848716276003712179069), 2⟩, ⟨7, (103/240), (361/840), 0, 0, (990084057/500000000), (5200000000000000000000/83167060788020791765197), 2⟩],
   [⟨7, (3/7), (361/840), (1/2), (1243852249/2500000000), (990084057/500000000), (26200000000000000000000/83167060788020791765197), 3⟩],
   (25958347097234329197/39589732744000000000)⟩

theorem checked2 : input2.check 16 strip360Cell2 strip360Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip360Box0.domain 16)
  | 0 => some ⟨strip360Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip360Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip360Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip360Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip360
