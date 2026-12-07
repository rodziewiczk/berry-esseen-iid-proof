module

public import Step15.CountPlacement.Strip274

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip274

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨5, (137/420), (55/168), (-1/2), (-1952687/4000000), (1817426743/1000000000), (-3593750000000000000000/15902483999913106466591), 2⟩],
   [⟨5, (137/420), (55/168), (-3/8), (-452839531/1250000000), (1817426743/1000000000), (-2500000000000000000000/15902483999913106466591), 2⟩],
   (-47687976867130626591776545468516228833/103466366247557121125680000000000000000)⟩

theorem checked10 : input10.check 15 strip274Cell10 strip274Box1.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (137/420), (55/168), (-3/8), (-452839531/1250000000), (1817426743/1000000000), (-2500000000000000000000/15902483999913106466591), 2⟩],
   [⟨5, (137/420), (55/168), (-1/4), (-1175016773/5000000000), (1817426743/1000000000), (-1406250000000000000000/15902483999913106466591), 2⟩],
   (-29162912940000000000/117575416190405819461)⟩

theorem checked11 : input11.check 15 strip274Cell11 strip274Box1.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (137/420), (55/168), (-1/4), (-1175016773/5000000000), (1817426743/1000000000), (-1406250000000000000000/15902483999913106466591), 2⟩],
   [⟨5, (137/420), (55/168), 0, (212472103/10000000000), (1817426743/1000000000), (195312500000000000000/3975621000826518224559), 2⟩],
   (6283462500000/30294233131223)⟩

theorem checked12 : input12.check 15 strip274Cell12 strip274Box1.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (137/420), (55/168), 0, (212472103/10000000000), (1817426743/1000000000), (195312500000000000000/3975621000826518224559), 2⟩],
   [⟨5, (137/420), (55/168), (1/8), (744822309/5000000000), (1817426743/1000000000), (156250000000000000000/1325207000275506074853), 2⟩],
   (22759714458704038473/60588466262446000000)⟩

theorem checked13 : input13.check 15 strip274Cell13 strip274Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip274Box1.domain 15)
  | 10 => some ⟨strip274Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip274Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip274Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip274Cell13, input13.certify checked13⟩
  | _ => none

theorem covers1 : strip274Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip274
