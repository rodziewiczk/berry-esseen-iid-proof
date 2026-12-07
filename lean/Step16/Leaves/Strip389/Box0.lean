module

public import Step16.CountPlacement.Strip389

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip389

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨7, (389/840), (519/1120), 0, 0, (9973162329/5000000000), (-1812500000/8726517037), 2⟩, ⟨7, (519/1120), (779/1680), 0, 0, (19947195031/10000000000), (-22000000000/104722773897), 2⟩, ⟨7, (779/1680), (1559/3360), 0, 0, (19948058261/10000000000), (-4450000000/20945461173), 2⟩, ⟨7, (1559/3360), (13/28), 0, 0, (19948914349/10000000000), (-2500000000/11636866703), 2⟩],
   [⟨7, (389/840), (13/28), (1/2), (2503266437/5000000000), (19948914349/10000000000), (1250000000000000000000/34910600116008727650029), 2⟩],
   (8489656000000/58320155013241)⟩

theorem checked0 : input0.check 16 strip389Cell0 strip389Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨8, (389/840), (13/28), (-1/2), (-2420226991/5000000000), (19948914349/10000000000), (1250000000000000000000/34910600116008727650029), 2⟩],
   [⟨8, (389/840), (13/28), 0, (197815571/5000000000), (19948914349/10000000000), (10000000000000000000000/34910600116008727650029), 3⟩],
   (3396131408263825791/6627290342413750000)⟩

theorem checked1 : input1.check 16 strip389Cell1 strip389Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip389Box0.domain 16)
  | 0 => some ⟨strip389Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip389Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip389Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip389
