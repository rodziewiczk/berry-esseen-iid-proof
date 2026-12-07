module

public import Seventeen.CountPlacement.Strip271

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip271

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(49/64),
   [(3/2)],
   [⟨6, (271/840), (34/105), (-1/2), (-4662795211/10000000000), (9646589519/5000000000), (-250000000000000000000/101289189929586331347213), 2⟩],
   [⟨6, (271/840), (34/105), 0, (655138493/10000000000), (9646589519/5000000000), (52000000000000000000000/202578379902514404237393), 3⟩],
   (34549070000000/34326044019867)⟩

theorem checked12 : input12.check 17 strip271Cell12 strip271Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (271/840), (34/105), 0, (655138493/10000000000), (9646589519/5000000000), (52000000000000000000000/202578379902514404237393), 3⟩],
   [⟨6, (271/840), (34/105), (1/2), (224827031/400000000), (9646589519/5000000000), (104500000000000000000000/202578379902514404237393), 4⟩],
   (31981470952351691547/28605036683222500000)⟩

theorem checked13 : input13.check 17 strip271Cell13 strip271Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip271Box2.domain 17)
  | 12 => some ⟨strip271Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip271Cell13, input13.certify checked13⟩
  | _ => none

theorem covers2 : strip271Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip271
