module

public import Step16.CountPlacement.Strip266

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip266

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨5, (19/60), (89/280), (-3/4), (-1807661951/2500000000), (18625744747/10000000000), (-7312500000/16297526651), 3⟩],
   [⟨5, (19/60), (89/280), (-1/2), (-38057963/78125000), (18625744747/10000000000), (-5125000000/16297526651), 2⟩],
   (-1975881111263349862738701831421727/2064840263512564925000000000000000)⟩

theorem checked0 : input0.check 16 strip266Cell0 strip266Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (19/60), (89/280), (-1/2), (-38057963/78125000), (18625744747/10000000000), (-5125000000/16297526651), 2⟩],
   [⟨5, (19/60), (89/280), 0, (27567089/2500000000), (18625744747/10000000000), (-750000000/16297526651), 2⟩],
   (-315206455637788518573/503619576466479250000)⟩

theorem checked1 : input1.check 16 strip266Cell1 strip266Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip266Box0.domain 16)
  | 0 => some ⟨strip266Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip266Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip266Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip266
