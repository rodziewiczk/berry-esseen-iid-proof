module

public import Seventeen.CountPlacement.Strip250

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip250

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (25/84), (251/840), 0, (95114327/5000000000), (18872945369/10000000000), (-16750000000000000000000/396331852718893092389157), 2⟩],
   [⟨5, (25/84), (251/840), (1/2), (1045716501/2000000000), (18872945369/10000000000), (22062500000000000000000/99082963201393608780189), 3⟩],
   (8856690000/9634090117)⟩

theorem checked6 : input6.check 17 strip250Cell6 strip250Box2.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨6, (25/84), (251/840), (-1/2), (-957568161/2500000000), (18872945369/10000000000), (22062500000000000000000/99082963201393608780189), 3⟩],
   [⟨6, (25/84), (251/840), 0, (88348279/500000000), (18872945369/10000000000), (48312500000000000000000/99082963201393608780189), 4⟩],
   (3698380321984609569/3010653161562500000)⟩

theorem checked7 : input7.check 17 strip250Cell7 strip250Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip250Box2.domain 17)
  | 6 => some ⟨strip250Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip250Cell7, input7.certify checked7⟩
  | _ => none

theorem covers2 : strip250Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip250
