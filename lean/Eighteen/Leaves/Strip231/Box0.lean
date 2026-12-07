module

public import Eighteen.CountPlacement.Strip231

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip231

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨4, (11/40), (29/105), 0, (78348513/1250000000), (3793872611/2000000000), (-272000000000000000000/531142165501155760671), 3⟩],
   [⟨4, (11/40), (29/105), (1/4), (3078824769/10000000000), (3793872611/2000000000), (-202000000000000000000/531142165501155760671), 3⟩],
   (-24094308983830068770632997800329737/17766037635278801550000000000000000)⟩

theorem checked0 : input0.check 18 strip231Cell0 strip231Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(69/64),
   [0],
   [⟨4, (11/40), (29/105), (1/4), (3078824769/10000000000), (3793872611/2000000000), (-202000000000000000000/531142165501155760671), 3⟩],
   [⟨4, (11/40), (29/105), (1/2), (226268299/400000000), (3793872611/2000000000), (-44000000000000000000/177047388500385253557), 2⟩],
   (-104105786640000000/118440250901858677)⟩

theorem checked1 : input1.check 18 strip231Cell1 strip231Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (11/40), (29/105), (-1/2), (-186955173/400000000), (3793872611/2000000000), (-44000000000000000000/177047388500385253557), 2⟩],
   [⟨5, (11/40), (29/105), 0, (38070187/1000000000), (3793872611/2000000000), (25000000000000000000/1659819267562734035373), 2⟩],
   (-937675936069105632723/1345911942066575875000)⟩

theorem checked2 : input2.check 18 strip231Cell2 strip231Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip231Box0.domain 18)
  | 0 => some ⟨strip231Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip231Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip231Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip231Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip231
