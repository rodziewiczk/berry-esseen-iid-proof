module

public import Eighteen.CountPlacement.Strip392

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip392

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨8, (7/15), (523/1120), 0, 0, (21166850377/10000000000), (-28375000000000000000000/148167952629706988552007), 2⟩, ⟨8, (523/1120), (157/336), 0, 0, (21167682699/10000000000), (-28750000000000000000000/148173778878456981589947), 2⟩, ⟨8, (157/336), (1571/3360), 0, 0, (330757929/156250000), (-910156250000000000000/4630611005462767459239), 2⟩, ⟨8, (1571/3360), (131/280), 0, 0, (423386493/200000000), (-2950000000000000000000/14818527251876171986911), 2⟩],
   [⟨8, (7/15), (131/280), (1/2), (248511807/500000000), (423386493/200000000), (6250000000000000000/168392355168744468503), 2⟩],
   (1122046875/6984427121)⟩

theorem checked0 : input0.check 18 strip392Cell0 strip392Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨9, (7/15), (131/280), (-1/2), (-4887757113/10000000000), (423386493/200000000), (6250000000000000000/168392355168744468503), 2⟩],
   [⟨9, (7/15), (131/280), 0, (324391647/10000000000), (423386493/200000000), (506250000000000000000/1852315906856189153533), 3⟩],
   (4321564598085384393/8940066714880000000)⟩

theorem checked1 : input1.check 18 strip392Cell1 strip392Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip392Box0.domain 18)
  | 0 => some ⟨strip392Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip392Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip392Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip392
