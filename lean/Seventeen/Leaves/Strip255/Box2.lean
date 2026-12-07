module

public import Seventeen.CountPlacement.Strip255

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip255

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (17/56), (32/105), 0, (56890251/5000000000), (3795784749/2000000000), (-500000000000000000000/5244176296808471479149), 2⟩],
   [⟨5, (17/56), (32/105), (1/2), (2578422401/5000000000), (3795784749/2000000000), (33500000000000000000000/199278699322062857460537), 2⟩],
   (2122414000000/3048472386921)⟩

theorem checked10 : input10.check 17 strip255Cell10 strip255Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(45/64),
   [1],
   [⟨6, (17/56), (32/105), (-1/2), (-1021198917/2500000000), (3795784749/2000000000), (33500000000000000000000/199278699322062857460537), 3⟩],
   [⟨6, (17/56), (32/105), 0, (180494989/1250000000), (3795784749/2000000000), (86000000000000000000000/199278699322062857460537), 3⟩],
   (176630775312976523/149434920927500000)⟩

theorem checked11 : input11.check 17 strip255Cell11 strip255Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip255Box2.domain 17)
  | 10 => some ⟨strip255Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip255Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip255Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip255
