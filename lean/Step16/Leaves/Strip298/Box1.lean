module

public import Step16.CountPlacement.Strip298

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip298

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨6, (149/420), (299/840), (-3/4), (-3745628847/5000000000), (598501101/312500000), (-23375000000/100548184947), 2⟩],
   [⟨6, (149/420), (299/840), (-1/2), (-4921344643/10000000000), (598501101/312500000), (-10250000000/100548184947), 2⟩],
   (-163787404331242875124926527152483934823/555435869256862801064500000000000000000)⟩

theorem checked6 : input6.check 16 strip298Cell6 strip298Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (149/420), (299/840), (-1/2), (-4921344643/10000000000), (598501101/312500000), (-10250000000/100548184947), 2⟩],
   [⟨6, (149/420), (299/840), 0, (69273413/2500000000), (598501101/312500000), (8000000000000000000000/50274092484012568523121), 2⟩],
   (7559408685781392111/22728204207826000000)⟩

theorem checked7 : input7.check 16 strip298Cell7 strip298Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip298Box1.domain 16)
  | 6 => some ⟨strip298Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip298Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip298Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip298
