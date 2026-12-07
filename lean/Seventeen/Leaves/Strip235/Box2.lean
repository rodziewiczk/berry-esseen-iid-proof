module

public import Seventeen.CountPlacement.Strip235

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip235

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (47/168), (59/210), (-1/2), (-2309046009/5000000000), (18531887087/10000000000), (-58000000000000000000000/389169628762146545104869), 2⟩],
   [⟨5, (47/168), (59/210), 0, (286920613/5000000000), (18531887087/10000000000), (11750000000000000000000/97292407212206537685501), 2⟩],
   (1717479750000/3190990958221)⟩

theorem checked8 : input8.check 17 strip235Cell8 strip235Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (47/168), (59/210), 0, (286920613/5000000000), (18531887087/10000000000), (11750000000000000000000/97292407212206537685501), 2⟩],
   [⟨5, (47/168), (59/210), (1/2), (699268633/1250000000), (18531887087/10000000000), (38000000000000000000000/97292407212206537685501), 3⟩],
   (35597988132704363961/24929616861101562500)⟩

theorem checked9 : input9.check 17 strip235Cell9 strip235Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip235Box2.domain 17)
  | 8 => some ⟨strip235Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip235Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip235Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip235
