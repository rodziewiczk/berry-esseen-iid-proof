module

public import Seventeen.CountPlacement.Strip389

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip389

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨8, (389/840), (13/28), (-1/2), (-2545555311/5000000000), (5140717561/2500000000), (-2500000000000000000000/13085462882098486672023), 2⟩],
   [⟨8, (389/840), (779/1680), 0, 0, (20561098011/10000000000), (6156250000000000000000/107945764567906940757831), 2⟩, ⟨8, (779/1680), (13/28), 0, 0, (5140717561/2500000000), (937500000000000000000/17992511466497500421461), 2⟩],
   (11952542000000/58320155013241)⟩

theorem checked0 : input0.check 17 strip389Cell0 strip389Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨8, (389/840), (779/1680), 0, 0, (20561098011/10000000000), (6156250000000000000000/107945764567906940757831), 2⟩, ⟨8, (779/1680), (13/28), 0, 0, (5140717561/2500000000), (937500000000000000000/17992511466497500421461), 2⟩],
   [⟨8, (389/840), (13/28), (1/2), (310619757/625000000), (5140717561/2500000000), (5312500000000000000000/17992511466497500421461), 3⟩],
   (14694632078470108527/29160077506620500000)⟩

theorem checked1 : input1.check 17 strip389Cell1 strip389Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip389Box0.domain 17)
  | 0 => some ⟨strip389Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip389Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip389Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip389
