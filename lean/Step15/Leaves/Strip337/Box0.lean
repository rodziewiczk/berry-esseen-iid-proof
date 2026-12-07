module

public import Step15.CountPlacement.Strip337

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip337

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(9/8),
   [],
   [⟨5, (337/840), (169/420), 0, (56281423/2000000000), (4748063963/2500000000), (-36250000000000000000000/66472895471413857070463), 3⟩],
   [⟨5, (337/840), (169/420), (1/2), (548022777/1000000000), (4748063963/2500000000), (-18750000000000000000000/66472895471413857070463), 2⟩],
   (-30798018144589220457711781030524234711/37385881105449834340550000000000000000)⟩

theorem checked0 : input0.check 15 strip337Cell0 strip337Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (337/840), (169/420), (-1/2), (-5092863301/10000000000), (4748063963/2500000000), (-18750000000000000000000/66472895471413857070463), 2⟩],
   [⟨6, (337/840), (45/112), 0, 0, (1898765207/1000000000), (-1875000000000000000000/132913564479700211125667), 2⟩, ⟨6, (45/112), (169/420), 0, 0, (4748063963/2500000000), (-1250000000000000000000/66472895471413857070463), 2⟩],
   (-20043207902082196619109/33699949165475907011200)⟩

theorem checked1 : input1.check 15 strip337Cell1 strip337Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip337Box0.domain 15)
  | 0 => some ⟨strip337Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip337Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip337Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip337
