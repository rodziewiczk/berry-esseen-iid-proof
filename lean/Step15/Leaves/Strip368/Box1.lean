module

public import Step15.CountPlacement.Strip368

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip368

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨7, (46/105), (123/280), (-1/2), (-4953515001/10000000000), (4805404921/2500000000), (-6250000000000000000000/134551337773048014589589), 2⟩],
   [⟨7, (46/105), (123/280), 0, (630633/25000000), (4805404921/2500000000), (449218750000000000000/2102364653128025609673), 2⟩],
   (62596655511165219087/107724739577120000000)⟩

theorem checked2 : input2.check 15 strip368Cell2 strip368Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip368Box1.domain 15)
  | 2 => some ⟨strip368Cell2, input2.certify checked2⟩
  | _ => none

theorem covers1 : strip368Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip368
