module

public import Step16.CountPlacement.Strip302

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip302

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input1 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨6, (151/420), (101/280), (-3/4), (-7503895587/10000000000), (19208310277/10000000000), (-9125000000/33614542983), 2⟩],
   [⟨6, (151/420), (101/280), (-1/2), (-62189867/125000000), (19208310277/10000000000), (-4750000000/33614542983), 2⟩],
   (-1966930604419781771893416695933982963989/4661779099602652346645000000000000000000)⟩

theorem checked1 : input1.check 16 strip302Cell1 strip302Box1.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (151/420), (101/280), (-1/2), (-62189867/125000000), (19208310277/10000000000), (-4750000000/33614542983), 2⟩],
   [⟨6, (151/420), (101/280), 0, (44869903/2500000000), (19208310277/10000000000), (1600000000000000000000/13445817196003361454299), 2⟩],
   (642808878116926564827/1949146805705930000000)⟩

theorem checked2 : input2.check 16 strip302Cell2 strip302Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip302Box1.domain 16)
  | 1 => some ⟨strip302Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip302Cell2, input2.certify checked2⟩
  | _ => none

theorem covers1 : strip302Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip302
