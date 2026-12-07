module

public import Step16.CountPlacement.Strip235

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip235

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (47/168), (59/210), 0, (119865639/5000000000), (17978571271/10000000000), (-26000000000/94387499157), 2⟩],
   [⟨4, (47/168), (59/210), (1/4), (342230707/1250000000), (17978571271/10000000000), (-12875000000/94387499157), 2⟩],
   (-5538369519678262234851168377588122631067/12147093515358953066265625000000000000000)⟩

theorem checked7 : input7.check 16 strip235Cell7 strip235Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(61/64),
   [0],
   [⟨4, (47/168), (59/210), (1/4), (342230707/1250000000), (17978571271/10000000000), (-12875000000/94387499157), 2⟩],
   [⟨4, (47/168), (59/210), (1/2), (5283718313/10000000000), (17978571271/10000000000), (500000000000000000000/188774998356047193749589), 2⟩],
   (167559000000/3190990958221)⟩

theorem checked8 : input8.check 16 strip235Cell8 strip235Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨5, (47/168), (59/210), (-1/2), (-4332181597/10000000000), (17978571271/10000000000), (500000000000000000000/188774998356047193749589), 2⟩],
   [⟨5, (47/168), (59/210), 0, (267815991/2500000000), (17978571271/10000000000), (53000000000000000000000/188774998356047193749589), 3⟩],
   (25032179053793552697/72522521777750000000)⟩

theorem checked9 : input9.check 16 strip235Cell9 strip235Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip235Box1.domain 16)
  | 7 => some ⟨strip235Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip235Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip235Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip235Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip235
