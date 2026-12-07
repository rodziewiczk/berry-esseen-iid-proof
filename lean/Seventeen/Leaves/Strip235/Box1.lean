module

public import Seventeen.CountPlacement.Strip235

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip235

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨5, (47/168), (59/210), (-3/4), (-3580215539/5000000000), (18531887087/10000000000), (-110500000000000000000000/389169628762146545104869), 2⟩],
   [⟨5, (47/168), (59/210), (-1/2), (-2309046009/5000000000), (18531887087/10000000000), (-58000000000000000000000/389169628762146545104869), 2⟩],
   (-4411962938823897258089117856697577571/8751600252142108949500000000000000000)⟩

theorem checked5 : input5.check 17 strip235Cell5 strip235Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (47/168), (59/210), (-1/2), (-2309046009/5000000000), (18531887087/10000000000), (-58000000000000000000000/389169628762146545104869), 2⟩],
   [⟨5, (47/168), (59/210), (-1/4), (-2024200351/10000000000), (18531887087/10000000000), (-500000000000000000000/35379057160195140464079), 2⟩],
   (-25029157997025000000/2117887261018390365779)⟩

theorem checked6 : input6.check 17 strip235Cell6 strip235Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (47/168), (59/210), (-1/4), (-2024200351/10000000000), (18531887087/10000000000), (-500000000000000000000/35379057160195140464079), 2⟩],
   [⟨5, (47/168), (59/210), 0, (286920613/5000000000), (18531887087/10000000000), (11750000000000000000000/97292407212206537685501), 2⟩],
   (2286900554417668287/6592956525250000000)⟩

theorem checked7 : input7.check 17 strip235Cell7 strip235Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip235Box1.domain 17)
  | 5 => some ⟨strip235Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip235Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip235Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip235Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip235
