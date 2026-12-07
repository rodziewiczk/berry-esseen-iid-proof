module

public import Step16.CountPlacement.Strip264

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip264

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨5, (11/35), (53/168), (-3/4), (-28287221/39062500), (18588209757/10000000000), (-41875000000/97588101219), 3⟩],
   [⟨5, (11/35), (53/168), (-1/2), (-151934963/312500000), (18588209757/10000000000), (-28750000000/97588101219), 2⟩],
   (-580099271871740781163047163656957/648927344737283072000000000000000)⟩

theorem checked0 : input0.check 16 strip264Cell0 strip264Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (11/35), (53/168), (-1/2), (-151934963/312500000), (18588209757/10000000000), (-28750000000/97588101219), 2⟩],
   [⟨5, (11/35), (53/168), 0, (143140277/10000000000), (18588209757/10000000000), (-2500000000/97588101219), 2⟩],
   (-153553584522207143624273/243347754276481152000000)⟩

theorem checked1 : input1.check 16 strip264Cell1 strip264Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip264Box0.domain 16)
  | 0 => some ⟨strip264Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip264Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip264Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip264
