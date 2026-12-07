module

public import Seventeen.CountPlacement.Strip281

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip281

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input66 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (281/840), (47/140), (-1/2), (-97514761/200000000), (3894187191/2000000000), (-14500000000000000000000/136296551659339303562099), 2⟩],
   [⟨6, (281/840), (47/140), 0, (63775047/2000000000), (3894187191/2000000000), (5125000000000000000000/34074137922058524927693), 2⟩],
   (918083687500/1544033320219)⟩

theorem checked66 : input66.check 17 strip281Cell66 strip281Box1.domain := by decide +kernel

def input67 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (281/840), (47/140), 0, (63775047/2000000000), (3894187191/2000000000), (5125000000000000000000/34074137922058524927693), 2⟩],
   [⟨6, (281/840), (47/140), (1/2), (5310148593/10000000000), (3894187191/2000000000), (4625000000000000000000/11358045974019508309231), 3⟩],
   (626780357851384022769/617613328087600000000)⟩

theorem checked67 : input67.check 17 strip281Cell67 strip281Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip281Box1.domain 17)
  | 66 => some ⟨strip281Cell66, input66.certify checked66⟩
  | 67 => some ⟨strip281Cell67, input67.certify checked67⟩
  | _ => none

theorem covers1 : strip281Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip281
