module

public import Step15.CountPlacement.Strip333

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip333

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (111/280), (667/1680), 0, 0, (18949771933/10000000000), (48828125000000000000/2072631305145705073371), 2⟩, ⟨6, (667/1680), (167/420), 0, 0, (9477304613/5000000000), (39062500000000000000/2073160384202295101007), 2⟩],
   [⟨6, (111/280), (167/420), (1/2), (2494031851/5000000000), (9477304613/5000000000), (195312500000000000000/691053461400765033669), 3⟩],
   (1144141411870140369/1529344210529200000)⟩

theorem checked4 : input4.check 15 strip333Cell4 strip333Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip333Box2.domain 15)
  | 4 => some ⟨strip333Cell4, input4.certify checked4⟩
  | _ => none

theorem covers2 : strip333Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip333
