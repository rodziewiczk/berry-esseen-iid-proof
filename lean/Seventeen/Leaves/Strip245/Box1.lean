module

public import Seventeen.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip245

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (7/24), (41/140), (-1/2), (-951641659/2000000000), (2345394831/1250000000), (-3350000000000000000000/13134211052591901566679), 2⟩],
   [⟨5, (7/24), (41/140), 0, (72816647/2500000000), (2345394831/1250000000), (750000000000000000000/65671055277406305093493), 2⟩],
   (23937000000/270445154483)⟩

theorem checked3 : input3.check 17 strip245Cell3 strip245Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (7/24), (41/140), 0, (72816647/2500000000), (2345394831/1250000000), (750000000000000000000/65671055277406305093493), 2⟩],
   [⟨5, (7/24), (41/140), (1/4), (2832163897/10000000000), (2345394831/1250000000), (9500000000000000000000/65671055277406305093493), 2⟩],
   (23587062559423479/67611288620750000)⟩

theorem checked4 : input4.check 17 strip245Cell4 strip245Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip245Box1.domain 17)
  | 3 => some ⟨strip245Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip245Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip245Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip245
