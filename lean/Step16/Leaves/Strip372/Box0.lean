module

public import Step16.CountPlacement.Strip372

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip372

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨7, (31/70), (373/840), (-1/2), (-1277810167/2500000000), (9937189363/5000000000), (-31750000000/104340488301), 2⟩],
   [⟨7, (31/70), (1489/3360), 0, 0, (9935162181/5000000000), (-475000000/10431920289), 2⟩, ⟨7, (1489/3360), (149/336), 0, 0, (19871683041/10000000000), (-125000000/2608158399), 2⟩, ⟨7, (149/336), (71/160), 0, 0, (3974606899/2000000000), (-250000000/4968258623), 2⟩, ⟨7, (71/160), (373/840), 0, 0, (9937189363/5000000000), (-5500000000/104340488301), 2⟩],
   (-39468258979999280846643291457460453793/295002774135609715045000000000000000000)⟩

theorem checked0 : input0.check 16 strip372Cell0 strip372Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨7, (31/70), (1489/3360), 0, 0, (9935162181/5000000000), (-475000000/10431920289), 2⟩, ⟨7, (1489/3360), (149/336), 0, 0, (19871683041/10000000000), (-125000000/2608158399), 2⟩, ⟨7, (149/336), (71/160), 0, 0, (3974606899/2000000000), (-250000000/4968258623), 2⟩, ⟨7, (71/160), (373/840), 0, 0, (9937189363/5000000000), (-5500000000/104340488301), 2⟩],
   [⟨7, (31/70), (373/840), (1/2), (4925545591/10000000000), (9937189363/5000000000), (41500000000000000000000/208680976644052170244161), 3⟩],
   (47642301813182212843/80071902577680000000)⟩

theorem checked1 : input1.check 16 strip372Cell1 strip372Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip372Box0.domain 16)
  | 0 => some ⟨strip372Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip372Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip372Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip372
