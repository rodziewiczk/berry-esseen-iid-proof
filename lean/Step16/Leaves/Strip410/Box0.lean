module

public import Step16.CountPlacement.Strip410

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip410

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨8, (41/84), (137/280), (-1/2), (-1251503523/2500000000), (19995407637/10000000000), (-5750000000/34991963363), 2⟩],
   [⟨8, (41/84), (137/280), 0, (15939213/2000000000), (19995407637/10000000000), (400000000000000000000/4665595116001166398779), 2⟩],
   (536188800000/1762500212419)⟩

theorem checked0 : input0.check 16 strip410Cell0 strip410Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [0],
   [⟨8, (41/84), (137/280), 0, (15939213/2000000000), (19995407637/10000000000), (400000000000000000000/4665595116001166398779), 2⟩],
   [⟨8, (41/84), (137/280), (1/2), (5053869089/10000000000), (19995407637/10000000000), (4700000000000000000000/13996785348003499196337), 3⟩],
   (1414436403151317168/3442383227380859375)⟩

theorem checked1 : input1.check 16 strip410Cell1 strip410Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip410Box0.domain 16)
  | 0 => some ⟨strip410Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip410Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip410Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip410
