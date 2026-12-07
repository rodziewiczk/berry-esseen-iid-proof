module

public import Step16.CountPlacement.Strip231

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip231

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (11/40), (29/105), 0, (62746293/2500000000), (17884487001/10000000000), (-88000000/375574227), 2⟩],
   [⟨4, (11/40), (29/105), (1/4), (172210761/625000000), (17884487001/10000000000), (-35500000/375574227), 2⟩],
   (-643750169603707843600176816130104831/2108854476955948864140625000000000000)⟩

theorem checked5 : input5.check 16 strip231Cell5 strip231Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(59/64),
   [0],
   [⟨4, (11/40), (29/105), (1/4), (172210761/625000000), (17884487001/10000000000), (-35500000/375574227), 2⟩],
   [⟨4, (11/40), (29/105), (1/2), (661626781/1250000000), (17884487001/10000000000), (17000000000000000000000/375574227084093893556771), 2⟩],
   (159580000000/712190272453)⟩

theorem checked6 : input6.check 16 strip231Cell6 strip231Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨5, (11/40), (29/105), (-1/2), (-2092852023/5000000000), (17884487001/10000000000), (17000000000000000000000/375574227084093893556771), 2⟩],
   [⟨5, (11/40), (29/105), 0, (1279179307/10000000000), (17884487001/10000000000), (122000000000000000000000/375574227084093893556771), 3⟩],
   (7072544147092271/20232678194687500)⟩

theorem checked7 : input7.check 16 strip231Cell7 strip231Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip231Box1.domain 16)
  | 5 => some ⟨strip231Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip231Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip231Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip231Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip231
