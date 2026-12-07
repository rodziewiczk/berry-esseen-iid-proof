module

public import Seventeen.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip245

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (7/24), (41/140), 0, (72816647/2500000000), (2345394831/1250000000), (750000000000000000000/65671055277406305093493), 2⟩],
   [⟨5, (7/24), (41/140), (1/2), (5324626609/10000000000), (2345394831/1250000000), (18250000000000000000000/65671055277406305093493), 3⟩],
   (311181000000/270445154483)⟩

theorem checked5 : input5.check 17 strip245Cell5 strip245Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(21/32),
   [1],
   [⟨6, (7/24), (41/140), (-1/2), (-3533207759/10000000000), (2345394831/1250000000), (18250000000000000000000/65671055277406305093493), 3⟩],
   [⟨6, (7/24), (41/140), 0, (1066637211/5000000000), (2345394831/1250000000), (35750000000000000000000/65671055277406305093493), 4⟩],
   (21700355837716339281/16902822155187500000)⟩

theorem checked6 : input6.check 17 strip245Cell6 strip245Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip245Box2.domain 17)
  | 5 => some ⟨strip245Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip245Cell6, input6.certify checked6⟩
  | _ => none

theorem covers2 : strip245Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip245
