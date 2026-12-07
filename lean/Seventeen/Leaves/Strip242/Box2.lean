module

public import Seventeen.CountPlacement.Strip242

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip242

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (121/420), (81/280), 0, (364308701/10000000000), (18695430797/10000000000), (1437500000000000000000/32717003897105620033011), 2⟩],
   [⟨5, (121/420), (81/280), (1/2), (337104463/625000000), (18695430797/10000000000), (10187500000000000000000/32717003897105620033011), 3⟩],
   (837795000000/647612207099)⟩

theorem checked7 : input7.check 17 strip242Cell7 strip242Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨6, (121/420), (81/280), (-1/2), (-1666176409/5000000000), (18695430797/10000000000), (10187500000000000000000/32717003897105620033011), 3⟩],
   [⟨6, (121/420), (81/280), 0, (2375888553/10000000000), (18695430797/10000000000), (6312500000000000000000/10905667965701873344337), 4⟩],
   (216470289434909547303/163845888396047000000)⟩

theorem checked8 : input8.check 17 strip242Cell8 strip242Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip242Box2.domain 17)
  | 7 => some ⟨strip242Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip242Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip242Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip242
