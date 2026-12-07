module

public import Step15.CountPlacement.Strip279

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip279

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(27/32),
   [(-3/8), (4675/4096)],
   [⟨5, (93/280), (1/3), 0, (115654123/10000000000), (2282177323/1250000000), 0, 2⟩],
   [⟨5, (93/280), (1/3), (1/2), (2575345331/5000000000), (2282177323/1250000000), (19531250000000000000/71318041343186044419), 3⟩],
   (5061678125000/5119279228437)⟩

theorem checked11 : input11.check 15 strip279Cell11 strip279Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(21/32),
   [1],
   [⟨6, (93/280), (1/3), (-1/2), (-473205419/1250000000), (2282177323/1250000000), (19531250000000000000/71318041343186044419), 3⟩],
   [⟨6, (93/280), (1/3), 0, (921434593/5000000000), (2282177323/1250000000), (39062500000000000000/71318041343186044419), 4⟩],
   (7030142072226341859/6205186943560000000)⟩

theorem checked12 : input12.check 15 strip279Cell12 strip279Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip279Box2.domain 15)
  | 11 => some ⟨strip279Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip279Cell12, input12.certify checked12⟩
  | _ => none

theorem covers2 : strip279Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip279
