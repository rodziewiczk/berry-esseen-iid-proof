module

public import Seventeen.CountPlacement.Strip250

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip250

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (25/84), (251/840), (-1/2), (-4794251701/10000000000), (18872945369/10000000000), (-121750000000000000000000/396331852718893092389157), 2⟩],
   [⟨5, (25/84), (251/840), 0, (95114327/5000000000), (18872945369/10000000000), (-16750000000000000000000/396331852718893092389157), 2⟩],
   (-20149671362939389386302563538115848433/178996853814462813355468750000000000000)⟩

theorem checked2 : input2.check 17 strip250Cell2 strip250Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (25/84), (251/840), 0, (95114327/5000000000), (18872945369/10000000000), (-16750000000000000000000/396331852718893092389157), 2⟩],
   [⟨5, (25/84), (251/840), (1/8), (729168321/5000000000), (18872945369/10000000000), (2375000000000000000000/99082963201393608780189), 2⟩],
   (1316535000/9634090117)⟩

theorem checked3 : input3.check 17 strip250Cell3 strip250Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (25/84), (251/840), (1/8), (729168321/5000000000), (18872945369/10000000000), (2375000000000000000000/99082963201393608780189), 2⟩],
   [⟨5, (25/84), (251/840), (3/16), (522995879/2500000000), (18872945369/10000000000), (5656250000000000000000/99082963201393608780189), 2⟩],
   (2573227500/9634090117)⟩

theorem checked4 : input4.check 17 strip250Cell4 strip250Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(43/64),
   [(5/4)],
   [⟨6, (25/84), (251/840), (-13/16), (-7531459451/10000000000), (18872945369/10000000000), (5656250000000000000000/99082963201393608780189), 2⟩],
   [⟨6, (25/84), (251/840), (-3/4), (-678516819/1000000000), (18872945369/10000000000), (812500000000000000000/9007542109217600798199), 2⟩],
   (41788472419562307831/120426126462500000000)⟩

theorem checked5 : input5.check 17 strip250Cell5 strip250Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip250Box1.domain 17)
  | 2 => some ⟨strip250Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip250Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip250Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip250Cell5, input5.certify checked5⟩
  | _ => none

theorem covers1 : strip250Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip250
