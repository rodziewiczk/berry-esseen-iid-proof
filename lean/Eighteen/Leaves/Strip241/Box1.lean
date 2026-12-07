module

public import Eighteen.CountPlacement.Strip241

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip241

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (241/840), (121/420), (-1/2), (-4734291583/10000000000), (1921388741/1000000000), (-16000000000000000000000/44832403951496676987423), 3⟩],
   [⟨5, (241/840), (121/420), 0, (1477573/80000000), (1921388741/1000000000), (-13000000000000000000000/134497211854490030962269), 2⟩],
   (-854653174694244009000584737420006401039/2634786664542912776966875000000000000000)⟩

theorem checked4 : input4.check 18 strip241Cell4 strip241Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (241/840), (121/420), 0, (1477573/80000000), (1921388741/1000000000), (-13000000000000000000000/134497211854490030962269), 2⟩],
   [⟨5, (241/840), (121/420), (1/4), (169343123/625000000), (1921388741/1000000000), (28125000000000000000/840607574276376356681), 2⟩],
   (120642480000000/652959900609673)⟩

theorem checked5 : input5.check 18 strip241Cell5 strip241Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨5, (241/840), (121/420), (1/4), (169343123/625000000), (1921388741/1000000000), (28125000000000000000/840607574276376356681), 2⟩],
   [⟨5, (241/840), (121/420), (1/2), (2611665653/5000000000), (1921388741/1000000000), (12500000000000000000/76418870388761486971), 2⟩],
   (52684659049000127751/163239975152418250000)⟩

theorem checked6 : input6.check 18 strip241Cell6 strip241Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip241Box1.domain 18)
  | 4 => some ⟨strip241Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip241Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip241Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip241Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip241
