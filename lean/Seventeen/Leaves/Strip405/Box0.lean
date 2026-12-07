module

public import Seventeen.CountPlacement.Strip405

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip405

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨8, (27/56), (29/60), (-1/2), (-5048069571/10000000000), (10302035937/5000000000), (-430000000000000000000/1236244312376936513079), 3⟩],
   [⟨8, (27/56), (811/1680), 0, 0, (20603238709/10000000000), (-21687500000000000000000/216334006441864103165373), 2⟩, ⟨8, (811/1680), (29/60), 0, 0, (10302035937/5000000000), (-10000000000000000000/95095716336687424083), 2⟩],
   (-259587158551526762967550171055830769/836724000088258100000000000000000000)⟩

theorem checked0 : input0.check 17 strip405Cell0 strip405Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨8, (27/56), (811/1680), 0, 0, (20603238709/10000000000), (-21687500000000000000000/216334006441864103165373), 2⟩, ⟨8, (811/1680), (29/60), 0, 0, (10302035937/5000000000), (-10000000000000000000/95095716336687424083), 2⟩],
   [⟨8, (27/56), (29/60), (1/2), (4986326313/10000000000), (10302035937/5000000000), (250000000000000000000/1818006342095033358681), 2⟩],
   (6551710236028467377/15283212469066406250)⟩

theorem checked1 : input1.check 17 strip405Cell1 strip405Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip405Box0.domain 17)
  | 0 => some ⟨strip405Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip405Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip405Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip405
