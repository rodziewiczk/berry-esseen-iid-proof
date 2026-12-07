module

public import Step15.CountPlacement.Strip325

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip325

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(53/64),
   [(3/2)],
   [⟨6, (65/168), (163/420), (-3/4), (-1507385011/2000000000), (754947401/400000000), (-20000000000000000000000/66057897575393017991291), 2⟩],
   [⟨6, (65/168), (163/420), (-1/2), (-629741837/1250000000), (754947401/400000000), (-11250000000000000000000/66057897575393017991291), 2⟩],
   (-5471604988490889263822450991374455329321/11820384905031612901062500000000000000000)⟩

theorem checked4 : input4.check 15 strip325Cell4 strip325Box2.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(53/64),
   [2],
   [⟨6, (65/168), (163/420), (-1/2), (-629741837/1250000000), (754947401/400000000), (-11250000000000000000000/66057897575393017991291), 2⟩],
   [⟨6, (65/168), (163/420), 0, (17330137/2000000000), (754947401/400000000), (390625000000000000000/4128618599310344736177), 2⟩],
   (442355760000/1304297258849)⟩

theorem checked5 : input5.check 15 strip325Cell5 strip325Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(53/64),
   [2],
   [⟨6, (65/168), (31/80), 0, (182981781/10000000000), (9434188161/5000000000), (9765625000000000000/98272793350380667407), 2⟩],
   [⟨6, (65/168), (31/80), (1/16), (821433649/10000000000), (9434188161/5000000000), (39062500000000000000/294818380051142002221), 2⟩],
   (725488533468124212717/2037964466951562500000)⟩

theorem checked6 : input6.check 15 strip325Cell6 strip325Box2.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(53/64),
   [2],
   [⟨6, (31/80), (163/420), 0, (174010793/10000000000), (754947401/400000000), (390625000000000000000/4128618599310344736177), 2⟩],
   [⟨6, (31/80), (163/420), (1/16), (203083847/2500000000), (754947401/400000000), (19531250000000000000/152911799974457212451), 2⟩],
   (53067700495071627/149198685645625000)⟩

theorem checked7 : input7.check 15 strip325Cell7 strip325Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip325Box2.domain 15)
  | 4 => some ⟨strip325Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip325Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip325Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip325Cell7, input7.certify checked7⟩
  | _ => none

theorem covers2 : strip325Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip325
