module

public import Seventeen.CountPlacement.Strip341

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip341

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨6, (341/840), (57/140), 0, (9313731/1250000000), (2025689603/1000000000), (-64500000000000000000000/141798272183076351922541), 3⟩],
   [⟨6, (341/840), (57/140), (1/2), (5238737707/10000000000), (2025689603/1000000000), (-29500000000000000000000/141798272183076351922541), 2⟩],
   (-851093134002032730422337637723331691281/1345570067735973375446562500000000000000)⟩

theorem checked0 : input0.check 17 strip341Cell0 strip341Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (341/840), (57/140), (-1/2), (-16004973/31250000), (2025689603/1000000000), (-29500000000000000000000/141798272183076351922541), 2⟩],
   [⟨7, (341/840), (683/1680), 0, 0, (126576513/62500000), (582031250000000000000/13290533867003582528493), 2⟩, ⟨7, (683/1680), (57/140), 0, 0, (2025689603/1000000000), (137500000000000000000/3544956805299312060861), 2⟩],
   (8692123125000/52225561527557)⟩

theorem checked1 : input1.check 17 strip341Cell1 strip341Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (341/840), (683/1680), 0, 0, (126576513/62500000), (582031250000000000000/13290533867003582528493), 2⟩, ⟨7, (683/1680), (57/140), 0, 0, (2025689603/1000000000), (137500000000000000000/3544956805299312060861), 2⟩],
   [⟨7, (341/840), (57/140), (1/2), (4950471543/10000000000), (2025689603/1000000000), (337500000000000000000/1181652268433104020287), 3⟩],
   (77073035800520461023/104451123055114000000)⟩

theorem checked2 : input2.check 17 strip341Cell2 strip341Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip341Box0.domain 17)
  | 0 => some ⟨strip341Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip341Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip341Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip341Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip341
