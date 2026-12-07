module

public import Seventeen.CountPlacement.Strip279

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip279

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (93/280), (1/3), (-1/2), (-2420482537/5000000000), (19436506317/10000000000), (-5000000000000000000000/58309518937183665803157), 2⟩],
   [⟨6, (93/280), (1/3), 0, (377726647/10000000000), (19436506317/10000000000), (625000000000000000000/3644344934347945300977), 2⟩],
   (104724375000/155129673589)⟩

theorem checked12 : input12.check 17 strip279Cell12 strip279Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (93/280), (1/3), 0, (377726647/10000000000), (19436506317/10000000000), (625000000000000000000/3644344934347945300977), 2⟩],
   [⟨6, (93/280), (1/3), (1/2), (2681937309/5000000000), (19436506317/10000000000), (1562500000000000000000/3644344934347945300977), 3⟩],
   (11805638756469593/11282158079200000)⟩

theorem checked13 : input13.check 17 strip279Cell13 strip279Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip279Box2.domain 17)
  | 12 => some ⟨strip279Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip279Cell13, input13.certify checked13⟩
  | _ => none

theorem covers2 : strip279Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip279
