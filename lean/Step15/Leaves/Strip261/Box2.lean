module

public import Step15.CountPlacement.Strip261

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip261

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input16 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (87/280), (131/420), (-1/2), (-4394119563/10000000000), (17942415449/10000000000), (-20625000000000000000000/31399227033617660244713), 4⟩],
   [⟨4, (87/280), (131/420), 0, (9570221/500000000), (17942415449/10000000000), (-11875000000000000000000/31399227033617660244713), 3⟩],
   (-31381091141754766227722038492350669/28182482106845587374400000000000000)⟩

theorem checked16 : input16.check 15 strip261Cell16 strip261Box2.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (87/280), (131/420), 0, (9570221/500000000), (17942415449/10000000000), (-11875000000000000000000/31399227033617660244713), 3⟩],
   [⟨4, (87/280), (131/420), (1/4), (671516771/2500000000), (17942415449/10000000000), (-7500000000000000000000/31399227033617660244713), 2⟩],
   (-12514819276750000000/17614051316778492109)⟩

theorem checked17 : input17.check 15 strip261Cell17 strip261Box2.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨1,
   [0],
   [⟨4, (87/280), (131/420), (1/4), (671516771/2500000000), (17942415449/10000000000), (-7500000000000000000000/31399227033617660244713), 2⟩],
   [⟨4, (87/280), (131/420), (1/2), (329063367/625000000), (17942415449/10000000000), (-3125000000000000000000/31399227033617660244713), 2⟩],
   (-2700322221138922862181/4144482662771409908000)⟩

theorem checked18 : input18.check 15 strip261Cell18 strip261Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip261Box2.domain 15)
  | 16 => some ⟨strip261Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip261Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip261Cell18, input18.certify checked18⟩
  | _ => none

theorem covers2 : strip261Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip261
