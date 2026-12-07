module

public import Step15.CountPlacement.Strip242

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip242

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [(5/4)],
   [⟨4, (121/420), (81/280), (-1/2), (-4603023247/10000000000), (8780649673/5000000000), (-58750000000000000000000/122929095404236004327857), 3⟩],
   [⟨4, (121/420), (81/280), (-1/4), (-2264308059/10000000000), (8780649673/5000000000), (-41250000000000000000000/122929095404236004327857), 2⟩],
   (-58433412304289555148546615228721737/58916164290303358695312500000000000)⟩

theorem checked0 : input0.check 15 strip242Cell0 strip242Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (121/420), (81/280), (-1/4), (-2264308059/10000000000), (8780649673/5000000000), (-41250000000000000000000/122929095404236004327857), 2⟩],
   [⟨4, (121/420), (81/280), 0, (470699/25000000), (8780649673/5000000000), (-23750000000000000000000/122929095404236004327857), 2⟩],
   (-159157552965906607934493/241320608933082557216000)⟩

theorem checked1 : input1.check 15 strip242Cell1 strip242Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip242Box0.domain 15)
  | 0 => some ⟨strip242Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip242Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip242Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip242
