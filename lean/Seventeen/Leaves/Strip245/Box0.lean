module

public import Seventeen.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip245

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨5, (7/24), (41/140), (-13/16), (-1941619117/2500000000), (2345394831/1250000000), (-5537500000000000000000/13134211052591901566679), 3⟩],
   [⟨5, (7/24), (41/140), (-3/4), (-1794739533/2500000000), (2345394831/1250000000), (-1700000000000000000000/4378070350863967188893), 3⟩],
   (-26993430623039134070667002181878513/21006179290846651500000000000000000)⟩

theorem checked0 : input0.check 17 strip245Cell0 strip245Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨5, (7/24), (41/140), (-3/4), (-1794739533/2500000000), (2345394831/1250000000), (-1700000000000000000000/4378070350863967188893), 3⟩],
   [⟨5, (7/24), (41/140), (-1/2), (-951641659/2000000000), (2345394831/1250000000), (-3350000000000000000000/13134211052591901566679), 2⟩],
   (-246403462525000000/294086510071853121)⟩

theorem checked1 : input1.check 17 strip245Cell1 strip245Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (7/24), (41/140), (-1/2), (-951641659/2000000000), (2345394831/1250000000), (-3350000000000000000000/13134211052591901566679), 2⟩],
   [⟨5, (7/24), (41/140), 0, (72816647/2500000000), (2345394831/1250000000), (750000000000000000000/65671055277406305093493), 2⟩],
   (-393981900822596805477583/595175079907321792500000)⟩

theorem checked2 : input2.check 17 strip245Cell2 strip245Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip245Box0.domain 17)
  | 0 => some ⟨strip245Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip245Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip245Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip245Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip245
