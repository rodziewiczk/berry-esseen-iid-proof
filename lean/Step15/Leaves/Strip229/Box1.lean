module

public import Step15.CountPlacement.Strip229

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip229

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(27/32),
   [(5/4)],
   [⟨4, (229/840), (23/84), (-3/4), (-1730234539/2500000000), (17270112991/10000000000), (-15000000000000000000/30222697733675899669), 3⟩],
   [⟨4, (229/840), (23/84), (-1/2), (-2299809377/5000000000), (17270112991/10000000000), (-10625000000000000000/30222697733675899669), 3⟩],
   (-117857475625722352143004949451373322091/110756263625265282856000000000000000000)⟩

theorem checked3 : input3.check 15 strip229Cell3 strip229Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨4, (229/840), (23/84), (-1/2), (-2299809377/5000000000), (17270112991/10000000000), (-10625000000000000000/30222697733675899669), 3⟩],
   [⟨4, (229/840), (23/84), (-3/8), (-847700871/2500000000), (17270112991/10000000000), (-8437500000000000000/30222697733675899669), 2⟩],
   (-10308468724312500000/11714604806518443379)⟩

theorem checked4 : input4.check 15 strip229Cell4 strip229Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (229/840), (23/84), (-3/8), (-847700871/2500000000), (17270112991/10000000000), (-8437500000000000000/30222697733675899669), 2⟩],
   [⟨4, (229/840), (23/84), (-1/4), (-2157324473/10000000000), (17270112991/10000000000), (-6250000000000000000/30222697733675899669), 2⟩],
   (-53168277412730012690238039/76144931242369881963500000)⟩

theorem checked5 : input5.check 15 strip229Cell5 strip229Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip229Box1.domain 15)
  | 3 => some ⟨strip229Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip229Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip229Cell5, input5.certify checked5⟩
  | _ => none

theorem covers1 : strip229Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip229
