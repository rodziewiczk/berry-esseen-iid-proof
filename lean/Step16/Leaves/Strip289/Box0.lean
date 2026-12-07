module

public import Step16.CountPlacement.Strip289

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip289

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (289/840), (29/84), (-1/2), (-955347387/2000000000), (3803566771/2000000000), (-53750000000/99843627723), 3⟩],
   [⟨5, (289/840), (193/560), 0, 0, (19010067151/10000000000), (-9000000000/33267617509), 2⟩, ⟨5, (193/560), (29/84), 0, 0, (3803566771/2000000000), (-27500000000/99843627723), 2⟩],
   (-8132601174600861694859281233929721/9821502331318369472656250000000000)⟩

theorem checked0 : input0.check 16 strip289Cell0 strip289Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (289/840), (193/560), 0, 0, (19010067151/10000000000), (-9000000000/33267617509), 2⟩, ⟨5, (193/560), (29/84), 0, 0, (3803566771/2000000000), (-27500000000/99843627723), 2⟩],
   [⟨5, (289/840), (29/84), (1/4), (620491281/2500000000), (3803566771/2000000000), (-14375000000/99843627723), 2⟩],
   (-32830273665736962705927/53428972682371929931250)⟩

theorem checked1 : input1.check 16 strip289Cell1 strip289Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip289Box0.domain 16)
  | 0 => some ⟨strip289Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip289Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip289Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip289
