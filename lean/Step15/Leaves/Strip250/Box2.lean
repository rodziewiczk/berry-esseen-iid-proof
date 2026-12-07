module

public import Step15.CountPlacement.Strip250

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip250

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (25/84), (251/840), 0, (15518323/1000000000), (4432011313/2500000000), (-33750000000000000000000/124096316751682875581849), 2⟩],
   [⟨4, (25/84), (251/840), (1/8), (699607599/5000000000), (4432011313/2500000000), (-25000000000000000000000/124096316751682875581849), 2⟩],
   (-123040462443019676563145025138157825461/191938831950249217250000000000000000000)⟩

theorem checked8 : input8.check 15 strip250Cell8 strip250Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (25/84), (167/560), (1/8), (1495368883/10000000000), (8858947289/5000000000), (-6093750000000000000000/31006315506773635515473), 2⟩],
   [⟨4, (25/84), (167/560), (3/16), (2125355317/10000000000), (8858947289/5000000000), (-5000000000000000000000/31006315506773635515473), 2⟩],
   (-111805225788281250/212916873854591701)⟩

theorem checked9 : input9.check 15 strip250Cell9 strip250Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (167/560), (251/840), (1/8), (93400327/625000000), (4432011313/2500000000), (-25000000000000000000000/124096316751682875581849), 2⟩],
   [⟨4, (167/560), (251/840), (3/16), (2124307597/10000000000), (4432011313/2500000000), (-20625000000000000000000/124096316751682875581849), 2⟩],
   (-153905466840000000000/284681072988176415307)⟩

theorem checked10 : input10.check 15 strip250Cell10 strip250Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(23/32),
   [1],
   [⟨5, (25/84), (251/840), (-13/16), (-3912105517/5000000000), (4432011313/2500000000), (-20625000000000000000000/124096316751682875581849), 2⟩],
   [⟨5, (25/84), (251/840), (-3/4), (-7145433169/10000000000), (4432011313/2500000000), (-16250000000000000000000/124096316751682875581849), 2⟩],
   (-313356947692500000/767755327800996869)⟩

theorem checked11 : input11.check 15 strip250Cell11 strip250Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(23/32),
   [1],
   [⟨5, (25/84), (251/840), (-3/4), (-7145433169/10000000000), (4432011313/2500000000), (-16250000000000000000000/124096316751682875581849), 2⟩],
   [⟨5, (25/84), (251/840), (-1/2), (-881463943/2000000000), (4432011313/2500000000), (19531250000000000000/1939004949669153133383), 2⟩],
   (718110000/9634090117)⟩

theorem checked12 : input12.check 15 strip250Cell12 strip250Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨5, (25/84), (251/840), (-1/2), (-881463943/2000000000), (4432011313/2500000000), (19531250000000000000/1939004949669153133383), 2⟩],
   [⟨5, (25/84), (251/840), 0, (1000596453/10000000000), (4432011313/2500000000), (566406250000000000000/1939004949669153133383), 3⟩],
   (18441484245998713431/48170450585000000000)⟩

theorem checked13 : input13.check 15 strip250Cell13 strip250Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip250Box2.domain 15)
  | 8 => some ⟨strip250Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip250Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip250Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip250Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip250Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip250Cell13, input13.certify checked13⟩
  | _ => none

theorem covers2 : strip250Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip250
