module

public import Step15.CountPlacement.Strip261

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip261

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input19 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (87/280), (131/420), (-3/4), (-1458295771/2000000000), (17942415449/10000000000), (-7500000000000000000000/31399227033617660244713), 2⟩],
   [⟨5, (87/280), (131/420), (-5/8), (-2999443059/5000000000), (17942415449/10000000000), (-5312500000000000000000/31399227033617660244713), 2⟩],
   (-56008013418989040561841014705824697/109653963025404537644287109375000000)⟩

theorem checked19 : input19.check 15 strip261Cell19 strip261Box3.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (87/280), (131/420), (-5/8), (-2999443059/5000000000), (17942415449/10000000000), (-5312500000000000000000/31399227033617660244713), 2⟩],
   [⟨5, (87/280), (131/420), (-1/2), (-146592921/312500000), (17942415449/10000000000), (-3125000000000000000000/31399227033617660244713), 2⟩],
   (-129987181209375000000/449142632552056986191)⟩

theorem checked20 : input20.check 15 strip261Cell20 strip261Box3.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (87/280), (131/420), (-1/2), (-146592921/312500000), (17942415449/10000000000), (-3125000000000000000000/31399227033617660244713), 2⟩],
   [⟨5, (87/280), (131/420), (-1/4), (-513553541/2500000000), (17942415449/10000000000), (156250000000000000000/3924903380050436043267), 2⟩],
   (2792650000000/15541280778489)⟩

theorem checked21 : input21.check 15 strip261Cell21 strip261Box3.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (87/280), (131/420), (-1/4), (-513553541/2500000000), (17942415449/10000000000), (156250000000000000000/3924903380050436043267), 2⟩],
   [⟨5, (87/280), (131/420), 0, (141735591/2500000000), (17942415449/10000000000), (78125000000000000000/436100375561159560363), 2⟩],
   (4951266835520989501/12951067315407500000)⟩

theorem checked22 : input22.check 15 strip261Cell22 strip261Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip261Box3.domain 15)
  | 19 => some ⟨strip261Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip261Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip261Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip261Cell22, input22.certify checked22⟩
  | _ => none

theorem covers3 : strip261Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip261
