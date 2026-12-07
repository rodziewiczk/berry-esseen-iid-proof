module

public import Step16.CountPlacement.Strip261

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip261

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (87/280), (131/420), 0, (199099777/10000000000), (18530846993/10000000000), (2000000000000000000000/389147786916097286946729), 2⟩],
   [⟨5, (87/280), (131/420), (1/4), (2739816199/10000000000), (18530846993/10000000000), (54500000000000000000000/389147786916097286946729), 2⟩],
   (2904356000000/5180426926163)⟩

theorem checked7 : input7.check 16 strip261Cell7 strip261Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(27/32),
   [0],
   [⟨5, (87/280), (131/420), (1/4), (2739816199/10000000000), (18530846993/10000000000), (54500000000000000000000/389147786916097286946729), 2⟩],
   [⟨5, (87/280), (131/420), (1/2), (5233050081/10000000000), (18530846993/10000000000), (107000000000000000000000/389147786916097286946729), 3⟩],
   (16532488000000/15541280778489)⟩

theorem checked8 : input8.check 16 strip261Cell8 strip261Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(21/32),
   [1],
   [⟨6, (87/280), (131/420), (-1/2), (-1833587739/5000000000), (18530846993/10000000000), (107000000000000000000000/389147786916097286946729), 3⟩],
   [⟨6, (87/280), (131/420), 0, (1980411659/10000000000), (18530846993/10000000000), (212000000000000000000000/389147786916097286946729), 4⟩],
   (596102967363214913/485665024327781250)⟩

theorem checked9 : input9.check 16 strip261Cell9 strip261Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip261Box2.domain 16)
  | 7 => some ⟨strip261Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip261Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip261Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip261Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip261
