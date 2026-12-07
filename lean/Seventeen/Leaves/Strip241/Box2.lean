module

public import Seventeen.CountPlacement.Strip241

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip241

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (241/840), (121/420), 0, (195411331/5000000000), (93362711/50000000), (5375000000000000000000/98030846560954520781183), 2⟩],
   [⟨5, (241/840), (121/420), (1/2), (2709437903/5000000000), (93362711/50000000), (2875000000000000000000/8911895141904956434653), 3⟩],
   (543721188908304153117/408099937881045625000)⟩

theorem checked8 : input8.check 17 strip241Cell8 strip241Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨6, (1220478397542897/4250000000000000), (121/420), (-1/2), (-3215485807/10000000000), (93362711/50000000), (2875000000000000000000/8911895141904956434653), 3⟩],
   [⟨6, (1220478397542897/4250000000000000), (121/420), 0, (2501728357/10000000000), (93362711/50000000), (57875000000000000000000/98030846560954520781183), 4⟩],
   (3181394225674196231187500000000000000000/2389842364537261468954622771601429282069)⟩

theorem checked9 : input9.check 17 strip241Cell9 strip241Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip241Box2.domain 17)
  | 8 => some ⟨strip241Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip241Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip241Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip241
