module

public import Seventeen.CountPlacement.Strip375

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip375

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨7, (25/56), (1501/3360), 0, 0, (20498176311/10000000000), (-124812500000000000000000/430461702470898122279871), 2⟩, ⟨7, (1501/3360), (751/1680), 0, 0, (20499487543/10000000000), (-828125000000000000000/2832166042029970878309), 2⟩, ⟨7, (751/1680), (501/1120), 0, 0, (10250395673/5000000000), (-21156250000000000000000/71752769698844120331599), 2⟩, ⟨7, (501/1120), (47/105), 0, 0, (20502087721/10000000000), (-128000000000000000000000/430543842057596004015663), 2⟩],
   [⟨7, (25/56), (47/105), (1/2), (2515514821/5000000000), (20502087721/10000000000), (-23000000000000000000000/430543842057596004015663), 2⟩],
   (-674639763395634969538736384951697/4821057705049902087500000000000000)⟩

theorem checked0 : input0.check 17 strip375Cell0 strip375Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [(3/2)],
   [⟨8, (25/56), (47/105), (-1/2), (-1001843719/2000000000), (20502087721/10000000000), (-23000000000000000000000/430543842057596004015663), 2⟩],
   [⟨8, (25/56), (47/105), 0, (40527947/2500000000), (20502087721/10000000000), (2050000000000000000000/10763596053607141109337), 3⟩],
   (1827620611067372177/3210578408562500000)⟩

theorem checked1 : input1.check 17 strip375Cell1 strip375Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip375Box0.domain 17)
  | 0 => some ⟨strip375Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip375Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip375Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip375
