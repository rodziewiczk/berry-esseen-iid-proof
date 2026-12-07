module

public import Step15.CountPlacement.Strip318

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip318

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (53/140), (319/840), (-1/2), (-992795803/2000000000), (2349581747/1250000000), (-13750000000000000000000/131576577816674645659963), 2⟩],
   [⟨6, (53/140), (319/840), 0, (57507829/2500000000), (2349581747/1250000000), (166015625000000000000/1027942014404839859451), 2⟩],
   (52362187500/93186587023)⟩

theorem checked3 : input3.check 15 strip318Cell3 strip318Box2.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (53/140), (319/840), 0, (57507829/2500000000), (2349581747/1250000000), (166015625000000000000/1027942014404839859451), 2⟩],
   [⟨6, (53/140), (319/840), (1/2), (5199375641/10000000000), (2349581747/1250000000), (48828125000000000000/114215779378315539939), 3⟩],
   (1448746018319283341/1747248506681250000)⟩

theorem checked4 : input4.check 15 strip318Cell4 strip318Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip318Box2.domain 15)
  | 3 => some ⟨strip318Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip318Cell4, input4.certify checked4⟩
  | _ => none

theorem covers2 : strip318Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip318
