module

public import Seventeen.CountPlacement.Strip240

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip240

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (2/7), (241/840), 0, (83689387/2000000000), (745979853/400000000), (804687500000000000000/12238731963832426079517), 2⟩],
   [⟨5, (2/7), (241/840), (1/2), (1361299753/2500000000), (745979853/400000000), (4085937500000000000000/12238731963832426079517), 3⟩],
   (240771581851736397/178912456000000000)⟩

theorem checked8 : input8.check 17 strip240Cell8 strip240Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip240Box2.domain 17)
  | 8 => some ⟨strip240Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip240Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip240
