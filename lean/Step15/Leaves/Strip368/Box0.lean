module

public import Step15.CountPlacement.Strip368

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip368

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨6, (46/105), (491/1120), 0, 0, (19217357777/10000000000), (-40312500000000000000000/134521504414711182841009), 2⟩, ⟨6, (491/1120), (737/1680), 0, 0, (19218785431/10000000000), (-2031250000000000000000/6726574900072392559397), 2⟩, ⟨6, (737/1680), (295/672), 0, 0, (9610103033/5000000000), (-20468750000000000000000/67270721218076436410917), 2⟩, ⟨6, (295/672), (123/280), 0, 0, (4805404921/2500000000), (-41250000000000000000000/134551337773048014589589), 2⟩],
   [⟨6, (46/105), (123/280), (1/2), (5058704091/10000000000), (4805404921/2500000000), (-6250000000000000000000/134551337773048014589589), 2⟩],
   (-1468434118036181013498129032491982097/13248451341107107856480000000000000000)⟩

theorem checked0 : input0.check 15 strip368Cell0 strip368Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [(3/2)],
   [⟨7, (46/105), (123/280), (-1/2), (-4953515001/10000000000), (4805404921/2500000000), (-6250000000000000000000/134551337773048014589589), 2⟩],
   [⟨7, (46/105), (123/280), 0, (630633/25000000), (4805404921/2500000000), (449218750000000000000/2102364653128025609673), 2⟩],
   (149024332761259397211/430898958308480000000)⟩

theorem checked1 : input1.check 15 strip368Cell1 strip368Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip368Box0.domain 15)
  | 0 => some ⟨strip368Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip368Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip368Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip368
