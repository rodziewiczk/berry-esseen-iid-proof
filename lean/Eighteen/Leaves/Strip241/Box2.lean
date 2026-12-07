module

public import Eighteen.CountPlacement.Strip241

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip241

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨5, (241/840), (121/420), (1/4), (169343123/625000000), (1921388741/1000000000), (28125000000000000000/840607574276376356681), 2⟩],
   [⟨5, (241/840), (121/420), (1/2), (2611665653/5000000000), (1921388741/1000000000), (12500000000000000000/76418870388761486971), 2⟩],
   (10053540000000/13892763842759)⟩

theorem checked7 : input7.check 18 strip241Cell7 strip241Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨6, (241/840), (121/420), (-1/2), (-200404521/500000000), (1921388741/1000000000), (12500000000000000000/76418870388761486971), 2⟩],
   [⟨6, (241/840), (121/420), 0, (762536343/5000000000), (1921388741/1000000000), (356250000000000000000/840607574276376356681), 3⟩],
   (75697003798859611476/51012492235130703125)⟩

theorem checked8 : input8.check 18 strip241Cell8 strip241Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip241Box2.domain 18)
  | 7 => some ⟨strip241Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip241Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip241Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip241
