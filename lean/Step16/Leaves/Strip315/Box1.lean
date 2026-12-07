module

public import Step16.CountPlacement.Strip315

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip315

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (3/8), (631/1680), 0, 0, (4842762179/2500000000), (-250000000/50849002869), 2⟩, ⟨6, (631/1680), (79/210), 0, 0, (3875429901/2000000000), (-62500000/6358127181), 2⟩],
   [⟨6, (3/8), (79/210), (1/2), (2491972801/5000000000), (3875429901/2000000000), (101000000000000000000000/406920139668101730034917), 3⟩],
   (321910769264283229/378221029843750000)⟩

theorem checked3 : input3.check 16 strip315Cell3 strip315Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨7, (1503965746610747/4000000000000000), (79/210), (-1/2), (-2012648257/5000000000), (3875429901/2000000000), (101000000000000000000000/406920139668101730034917), 3⟩],
   [⟨7, (1503965746610747/4000000000000000), (79/210), 0, (1459684477/10000000000), (3875429901/2000000000), (206000000000000000000000/406920139668101730034917), 4⟩],
   (2575286154114265832000000000000000000000/3030550235137023815309206598240036378643)⟩

theorem checked4 : input4.check 16 strip315Cell4 strip315Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip315Box1.domain 16)
  | 3 => some ⟨strip315Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip315Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip315Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip315
