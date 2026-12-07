module

public import Seventeen.CountPlacement.Strip242

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip242

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (121/420), (81/280), (-1/2), (-4726673889/10000000000), (18695430797/10000000000), (-29250000000000000000000/130868015559529000596767), 2⟩],
   [⟨5, (121/420), (81/280), (-1/4), (-2196343733/10000000000), (18695430797/10000000000), (-11750000000000000000000/130868015559529000596767), 2⟩],
   (-11152005987358564728723109560683903/39083463837359084755040000000000000)⟩

theorem checked4 : input4.check 17 strip242Cell4 strip242Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (121/420), (81/280), (-1/4), (-2196343733/10000000000), (18695430797/10000000000), (-11750000000000000000000/130868015559529000596767), 2⟩],
   [⟨5, (121/420), (81/280), 0, (364308701/10000000000), (18695430797/10000000000), (1437500000000000000000/32717003897105620033011), 2⟩],
   (36025185000000/163845888396047)⟩

theorem checked5 : input5.check 17 strip242Cell5 strip242Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (121/420), (81/280), 0, (364308701/10000000000), (18695430797/10000000000), (1437500000000000000000/32717003897105620033011), 2⟩],
   [⟨5, (121/420), (81/280), (1/4), (22725117/78125000), (18695430797/10000000000), (62500000000000000000/351795740829092688527), 2⟩],
   (22925458087716157029/65538355358418800000)⟩

theorem checked6 : input6.check 17 strip242Cell6 strip242Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip242Box1.domain 17)
  | 4 => some ⟨strip242Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip242Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip242Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip242Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip242
