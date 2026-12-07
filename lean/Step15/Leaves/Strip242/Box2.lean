module

public import Step15.CountPlacement.Strip242

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip242

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(29/32),
   [(3/2)],
   [⟨4, (121/420), (81/280), (-1/2), (-4603023247/10000000000), (8780649673/5000000000), (-58750000000000000000000/122929095404236004327857), 3⟩],
   [⟨4, (121/420), (81/280), (-1/4), (-2264308059/10000000000), (8780649673/5000000000), (-41250000000000000000000/122929095404236004327857), 2⟩],
   (-193594433176629165722282920876293/195885174136750938125000000000000)⟩

theorem checked3 : input3.check 15 strip242Cell3 strip242Box2.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (121/420), (81/280), (-1/4), (-2264308059/10000000000), (8780649673/5000000000), (-41250000000000000000000/122929095404236004327857), 2⟩],
   [⟨4, (121/420), (81/280), 0, (470699/25000000), (8780649673/5000000000), (-23750000000000000000000/122929095404236004327857), 2⟩],
   (-68210379842531403400497/103608687146711240000000)⟩

theorem checked4 : input4.check 15 strip242Cell4 strip242Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip242Box2.domain 15)
  | 3 => some ⟨strip242Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip242Cell4, input4.certify checked4⟩
  | _ => none

theorem covers2 : strip242Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip242
