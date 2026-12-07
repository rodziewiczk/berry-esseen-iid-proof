module

public import Eighteen.CountPlacement.Strip309

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip309

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨6, (103/280), (31/84), (-1/2), (-1204757401/2500000000), (10236364749/5000000000), (-40000000000000000000000/71654553225999419660397), 3⟩],
   [⟨6, (103/280), (619/1680), 0, 0, (20465859451/10000000000), (-14750000000000000000000/47753672047007849630463), 2⟩, ⟨6, (619/1680), (31/84), 0, 0, (10236364749/5000000000), (-2500000000000000000000/7961617025111046628933), 2⟩],
   (-582052385483737438600541230903502157/577479449800502248600000000000000000)⟩

theorem checked0 : input0.check 18 strip309Cell0 strip309Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨6, (103/280), (619/1680), 0, 0, (20465859451/10000000000), (-14750000000000000000000/47753672047007849630463), 2⟩, ⟨6, (619/1680), (31/84), 0, 0, (10236364749/5000000000), (-2500000000000000000000/7961617025111046628933), 2⟩],
   [⟨6, (103/280), (31/84), (1/2), (5012111273/10000000000), (10236364749/5000000000), (-5000000000000000000000/71654553225999419660397), 2⟩],
   (-571367685875000000/2887397249002511243)⟩

theorem checked1 : input1.check 18 strip309Cell1 strip309Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (103/280), (31/84), (-1/2), (-4975723409/10000000000), (10236364749/5000000000), (-5000000000000000000000/71654553225999419660397), 2⟩],
   [⟨7, (103/280), (31/84), 0, (109264991/5000000000), (10236364749/5000000000), (312500000000000000000/1791363831021638780137), 3⟩],
   (14801045000000/21978483031509)⟩

theorem checked2 : input2.check 18 strip309Cell2 strip309Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (103/280), (31/84), 0, (109264991/5000000000), (10236364749/5000000000), (312500000000000000000/1791363831021638780137), 3⟩],
   [⟨7, (103/280), (31/84), (1/2), (648526907/1250000000), (10236364749/5000000000), (750000000000000000000/1791363831021638780137), 3⟩],
   (32802863121905128791/36630805052515000000)⟩

theorem checked3 : input3.check 18 strip309Cell3 strip309Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip309Box0.domain 18)
  | 0 => some ⟨strip309Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip309Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip309Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip309Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip309Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip309
