module

public import Seventeen.CountPlacement.Strip241

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip241

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨5, (241/840), (121/420), (-1/2), (-4714231233/10000000000), (93362711/50000000), (-83500000000000000000000/392123386157137761096201), 2⟩],
   [⟨5, (241/840), (121/420), (-1/4), (-67970801/312500000), (93362711/50000000), (-31000000000000000000000/392123386157137761096201), 2⟩],
   (-29039739501932498235377066872941/117622230328848998272000000000000)⟩

theorem checked5 : input5.check 17 strip241Cell5 strip241Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (241/840), (121/420), (-1/4), (-67970801/312500000), (93362711/50000000), (-31000000000000000000000/392123386157137761096201), 2⟩],
   [⟨5, (241/840), (121/420), 0, (195411331/5000000000), (93362711/50000000), (5375000000000000000000/98030846560954520781183), 2⟩],
   (172585770000000/652959900609673)⟩

theorem checked6 : input6.check 17 strip241Cell6 strip241Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (241/840), (121/420), 0, (195411331/5000000000), (93362711/50000000), (5375000000000000000000/98030846560954520781183), 2⟩],
   [⟨5, (241/840), (121/420), (1/4), (2936560497/10000000000), (93362711/50000000), (18500000000000000000000/98030846560954520781183), 2⟩],
   (2290459016764850841/6529599006096730000)⟩

theorem checked7 : input7.check 17 strip241Cell7 strip241Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip241Box1.domain 17)
  | 5 => some ⟨strip241Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip241Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip241Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip241Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip241
