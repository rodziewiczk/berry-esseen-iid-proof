module

public import Seventeen.CountPlacement.Strip261

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip261

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (87/280), (131/420), 0, (1643407/312500000), (19101159871/10000000000), (-15875000000000000000000/100281089317714019654709), 2⟩],
   [⟨5, (87/280), (131/420), (1/2), (255118019/500000000), (19101159871/10000000000), (20750000000000000000000/200562178678769291851761), 2⟩],
   (6814066000000/15541280778489)⟩

theorem checked12 : input12.check 17 strip261Cell12 strip261Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨6, (87/280), (131/420), (-1/2), (-173619413/400000000), (19101159871/10000000000), (20750000000000000000000/200562178678769291851761), 2⟩],
   [⟨6, (87/280), (131/420), 0, (1107522853/10000000000), (19101159871/10000000000), (73250000000000000000000/200562178678769291851761), 3⟩],
   (219525262688676117173/194266009731112500000)⟩

theorem checked13 : input13.check 17 strip261Cell13 strip261Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip261Box2.domain 17)
  | 12 => some ⟨strip261Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip261Cell13, input13.certify checked13⟩
  | _ => none

theorem covers2 : strip261Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip261
