module

public import Step16.CountPlacement.Strip314

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip314

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (157/420), (629/1680), 0, 0, (19358753521/10000000000), (2000000000000000000000/406533824004101633456001), 2⟩, ⟨6, (629/1680), (3/8), 0, 0, (4841229183/2500000000), 0, 2⟩],
   [⟨6, (157/420), (3/8), (1/2), (4993961433/10000000000), (4841229183/2500000000), (5000000000000000000000/19364916732004841229183), 3⟩],
   (1754911202892679037367/1997716289540330000000)⟩

theorem checked3 : input3.check 16 strip314Cell3 strip314Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip314Box1.domain 16)
  | 3 => some ⟨strip314Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip314Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip314
