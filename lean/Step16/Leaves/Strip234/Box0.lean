module

public import Step16.CountPlacement.Strip234

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip234

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (39/140), (47/168), (-1/2), (-222884479/500000000), (17955285859/10000000000), (-6406250000/11783156343), 3⟩],
   [⟨4, (39/140), (47/168), 0, (24119789/1000000000), (17955285859/10000000000), (-3125000000/11783156343), 2⟩],
   (-1515967381278817588007362645659/1804935293180753112792968750000)⟩

theorem checked0 : input0.check 16 strip234Cell0 strip234Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (39/140), (47/168), 0, (24119789/1000000000), (17955285859/10000000000), (-3125000000/11783156343), 2⟩],
   [⟨4, (39/140), (47/168), (1/8), (1482506783/10000000000), (17955285859/10000000000), (-2304687500/11783156343), 2⟩],
   (-29071198370124711431113/41143735434397856000000)⟩

theorem checked1 : input1.check 16 strip234Cell1 strip234Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip234Box0.domain 16)
  | 0 => some ⟨strip234Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip234Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip234Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip234
