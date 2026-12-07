module

public import Step15.CountPlacement.Strip242

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip242

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (121/420), (81/280), (-1/2), (-4603023247/10000000000), (8780649673/5000000000), (-58750000000000000000000/122929095404236004327857), 3⟩],
   [⟨4, (121/420), (81/280), 0, (470699/25000000), (8780649673/5000000000), (-23750000000000000000000/122929095404236004327857), 2⟩],
   (-19265391350315895400554778343974507069646107656955499/29957324715884887127950000000000000000000000000000000)⟩

theorem checked2 : input2.check 15 strip242Cell2 strip242Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip242Box1.domain 15)
  | 2 => some ⟨strip242Cell2, input2.certify checked2⟩
  | _ => none

theorem covers1 : strip242Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip242
