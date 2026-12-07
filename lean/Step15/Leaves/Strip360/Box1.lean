module

public import Step15.CountPlacement.Strip360

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip360

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨7, (3/7), (361/840), (-1/2), (-4840061151/10000000000), (19172895321/10000000000), (7812500000000000000/279604723424472556677), 2⟩],
   [⟨7, (3/7), (361/840), 0, (432794463/10000000000), (19172895321/10000000000), (242187500000000000000/838814170273417670031), 3⟩],
   (4892899749606053661/7917946548800000000)⟩

theorem checked3 : input3.check 15 strip360Cell3 strip360Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip360Box1.domain 15)
  | 3 => some ⟨strip360Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip360Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip360
