module

public import Eighteen.CountPlacement.Strip235

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip235

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input17 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (47/168), (59/210), (-1/2), (-470915901/1000000000), (19069154493/10000000000), (-13000000000000000000000/44494693808766501473187), 2⟩],
   [⟨5, (47/168), (59/210), 0, (144472831/5000000000), (19069154493/10000000000), (-4000000000000000000000/133484081426299504419561), 2⟩],
   (-62724783546730069295369204501589096837/873244482862688236300000000000000000000)⟩

theorem checked17 : input17.check 18 strip235Cell17 strip235Box1.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (47/168), (59/210), 0, (144472831/5000000000), (19069154493/10000000000), (-4000000000000000000000/133484081426299504419561), 2⟩],
   [⟨5, (47/168), (59/210), (1/4), (705904229/2500000000), (19069154493/10000000000), (84375000000000000000/834275509100184073307), 2⟩],
   (520033801588449172479/1595495479110500000000)⟩

theorem checked18 : input18.check 18 strip235Cell18 strip235Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip235Box1.domain 18)
  | 17 => some ⟨strip235Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip235Cell18, input18.certify checked18⟩
  | _ => none

theorem covers1 : strip235Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip235
