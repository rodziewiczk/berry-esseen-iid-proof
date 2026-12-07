module

public import Seventeen.CountPlacement.Strip266

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip266

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input16 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨6, (19/60), (89/280), (-1/2), (-4516657729/10000000000), (4799744559/2500000000), (3375000000000000000000/67196423832828253034981), 2⟩],
   [⟨6, (19/60), (89/280), 0, (54096189/625000000), (4799744559/2500000000), (20875000000000000000000/67196423832828253034981), 3⟩],
   (184514375000/150988438727)⟩

theorem checked16 : input16.check 17 strip266Cell16 strip266Box2.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨6, (19/60), (89/280), 0, (54096189/625000000), (4799744559/2500000000), (20875000000000000000000/67196423832828253034981), 3⟩],
   [⟨6, (19/60), (89/280), (1/2), (1454459121/2500000000), (4799744559/2500000000), (38375000000000000000000/67196423832828253034981), 4⟩],
   (16708100120696665113/12079075098160000000)⟩

theorem checked17 : input17.check 17 strip266Cell17 strip266Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip266Box2.domain 17)
  | 16 => some ⟨strip266Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip266Cell17, input17.certify checked17⟩
  | _ => none

theorem covers2 : strip266Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip266
