module

public import Step15.CountPlacement.Strip391

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip391

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (391/840), (7/15), (-1/2), (-5067126467/10000000000), (9660917831/5000000000), (-1000000000000000000000/3864367131775643325721), 2⟩],
   [⟨7, (391/840), (261/560), 0, 0, (9660140761/5000000000), (19531250000000000000/4226311583291431493937), 2⟩, ⟨7, (261/560), (7/15), 0, 0, (9660917831/5000000000), 0, 2⟩],
   (143622000000/5004000135601)⟩

theorem checked0 : input0.check 15 strip391Cell0 strip391Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (391/840), (261/560), 0, 0, (9660140761/5000000000), (19531250000000000000/4226311583291431493937), 2⟩, ⟨7, (261/560), (7/15), 0, 0, (9660917831/5000000000), 0, 2⟩],
   [⟨7, (391/840), (7/15), (1/2), (4989671909/10000000000), (9660917831/5000000000), (39062500000000000000/150951841115282725401), 3⟩],
   (16052882082242475897/31275000847506250000)⟩

theorem checked1 : input1.check 15 strip391Cell1 strip391Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip391Box0.domain 15)
  | 0 => some ⟨strip391Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip391Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip391Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip391
