module

public import Eighteen.CountPlacement.Strip235

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip235

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input19 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (47/168), (59/210), 0, (144472831/5000000000), (19069154493/10000000000), (-4000000000000000000000/133484081426299504419561), 2⟩],
   [⟨5, (47/168), (59/210), (1/4), (705904229/2500000000), (19069154493/10000000000), (84375000000000000000/834275509100184073307), 2⟩],
   (1508031000000/3190990958221)⟩

theorem checked19 : input19.check 18 strip235Cell19 strip235Box2.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(55/64),
   [0],
   [⟨5, (47/168), (59/210), (1/4), (705904229/2500000000), (19069154493/10000000000), (84375000000000000000/834275509100184073307), 2⟩],
   [⟨5, (47/168), (59/210), (1/2), (2662475051/5000000000), (19069154493/10000000000), (6250000000000000000/26912113196780131397), 3⟩],
   (3267400500000/3190990958221)⟩

theorem checked20 : input20.check 18 strip235Cell20 strip235Box2.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(43/64),
   [(3/2)],
   [⟨6, (47/168), (59/210), (-1/2), (-45910111/125000000), (19069154493/10000000000), (6250000000000000000/26912113196780131397), 3⟩],
   [⟨6, (47/168), (59/210), 0, (77940483/400000000), (19069154493/10000000000), (37500000000000000000/75843228100016733937), 3⟩],
   (2270239208155850164443/1595495479110500000000)⟩

theorem checked21 : input21.check 18 strip235Cell21 strip235Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip235Box2.domain 18)
  | 19 => some ⟨strip235Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip235Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip235Cell21, input21.certify checked21⟩
  | _ => none

theorem covers2 : strip235Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip235
