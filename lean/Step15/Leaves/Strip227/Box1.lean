module

public import Step15.CountPlacement.Strip227

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip227

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(53/64),
   [(5/4)],
   [⟨4, (227/840), (19/70), (-3/4), (-3465632801/5000000000), (17223026827/10000000000), (-14375000000000000000000/30140296941709552201849), 3⟩],
   [⟨4, (227/840), (19/70), (-1/2), (-4587207117/10000000000), (17223026827/10000000000), (-10000000000000000000000/30140296941709552201849), 2⟩],
   (-134585417162899307163941274583230013383/133389722537413093079600000000000000000)⟩

theorem checked4 : input4.check 15 strip227Cell4 strip227Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(53/64),
   [(5/4)],
   [⟨4, (227/840), (19/70), (-1/2), (-4587207117/10000000000), (17223026827/10000000000), (-10000000000000000000000/30140296941709552201849), 2⟩],
   [⟨4, (227/840), (19/70), (-1/4), (-531926249/2500000000), (17223026827/10000000000), (-5625000000000000000000/30140296941709552201849), 2⟩],
   (-9217203949441264423854543/13338972253741309307960000)⟩

theorem checked5 : input5.check 15 strip227Cell5 strip227Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip227Box1.domain 15)
  | 4 => some ⟨strip227Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip227Cell5, input5.certify checked5⟩
  | _ => none

theorem covers1 : strip227Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip227
