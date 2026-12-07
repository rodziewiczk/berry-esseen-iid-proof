module

public import Step15.CountPlacement.Strip338

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip338

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (169/420), (677/1680), 0, 0, (18996830541/10000000000), (-1562500000000000000000/66488906888054911815373), 2⟩, ⟨6, (677/1680), (113/280), 0, 0, (19001376159/10000000000), (-3750000000000000000000/133009633087990073288923), 2⟩],
   [⟨6, (169/420), (113/280), (1/2), (2475714691/5000000000), (19001376159/10000000000), (244140625000000000000/1039137758711994528531), 3⟩],
   (289226280594425769/400025802434050000)⟩

theorem checked4 : input4.check 15 strip338Cell4 strip338Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip338Box2.domain 15)
  | 4 => some ⟨strip338Cell4, input4.certify checked4⟩
  | _ => none

theorem covers2 : strip338Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip338
