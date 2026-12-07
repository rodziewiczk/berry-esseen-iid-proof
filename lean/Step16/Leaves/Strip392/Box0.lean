module

public import Step16.CountPlacement.Strip392

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip392

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨7, (7/15), (523/1120), 0, 0, (19956297917/10000000000), (-8250000000/34923521353), 2⟩, ⟨7, (523/1120), (157/336), 0, 0, (9978541319/5000000000), (-25000000000/104774683839), 2⟩, ⟨7, (157/336), (1571/3360), 0, 0, (19957860227/10000000000), (-789062500/3274336443), 2⟩, ⟨7, (1571/3360), (131/280), 0, 0, (4989657671/2500000000), (-850000000/3492760369), 2⟩],
   [⟨7, (7/15), (131/280), (1/2), (1007886551/2000000000), (4989657671/2500000000), (1000000000000000000000/139710414788034927603697), 2⟩],
   (374015625/6984427121)⟩

theorem checked0 : input0.check 16 strip392Cell0 strip392Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨8, (7/15), (131/280), (-1/2), (-4880576249/10000000000), (4989657671/2500000000), (1000000000000000000000/139710414788034927603697), 2⟩],
   [⟨8, (7/15), (131/280), 0, (33299159/1000000000), (4989657671/2500000000), (36000000000000000000000/139710414788034927603697), 3⟩],
   (347836446513209979/698442712100000000)⟩

theorem checked1 : input1.check 16 strip392Cell1 strip392Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip392Box0.domain 16)
  | 0 => some ⟨strip392Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip392Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip392Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip392
