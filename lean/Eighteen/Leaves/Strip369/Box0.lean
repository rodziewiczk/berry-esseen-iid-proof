module

public import Eighteen.CountPlacement.Strip369

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip369

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨7, (123/280), (37/84), 0, (12481417/2500000000), (2632793339/1250000000), (-65000000000000000000000/147436426976492384554257), 3⟩],
   [⟨7, (123/280), (37/84), (1/2), (523528827/1000000000), (2632793339/1250000000), (-10000000000000000000000/49145475658830794851419), 2⟩],
   (-1126482433687703023597709565213440568561/1759583783038650793442500000000000000000)⟩

theorem checked0 : input0.check 18 strip369Cell0 strip369Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨8, (123/280), (37/84), (-1/2), (-2570021409/5000000000), (2632793339/1250000000), (-10000000000000000000000/49145475658830794851419), 2⟩],
   [⟨8, (123/280), (739/1680), 0, 0, (21059303413/10000000000), (71875000000000000000/1842689048712390246291), 2⟩, ⟨8, (739/1680), (37/84), 0, 0, (2632793339/1250000000), (6250000000000000000/184295533757782025579), 2⟩],
   (159580000000/1053192413481)⟩

theorem checked1 : input1.check 18 strip369Cell1 strip369Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨8, (123/280), (739/1680), 0, 0, (21059303413/10000000000), (71875000000000000000/1842689048712390246291), 2⟩, ⟨8, (739/1680), (37/84), 0, 0, (2632793339/1250000000), (6250000000000000000/184295533757782025579), 2⟩],
   [⟨8, (123/280), (37/84), (1/2), (2459537009/5000000000), (2632793339/1250000000), (50000000000000000000/184295533757782025579), 3⟩],
   (10062899656354708807/17114376719066250000)⟩

theorem checked2 : input2.check 18 strip369Cell2 strip369Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip369Box0.domain 18)
  | 0 => some ⟨strip369Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip369Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip369Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip369Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip369
