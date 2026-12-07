module

public import Step15.CountPlacement.Strip379

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip379

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨6, (379/840), (19/42), 0, (15406723/5000000000), (19276893927/10000000000), (-55000000000000000000000/134938257469324856008441), 3⟩],
   [⟨6, (379/840), (19/42), (1/2), (5237864841/10000000000), (19276893927/10000000000), (-20000000000000000000000/134938257469324856008441), 2⟩],
   (-250913081589861708495376695209643452019/601922161500960565910562500000000000000)⟩

theorem checked0 : input0.check 15 strip379Cell0 strip379Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (379/840), (19/42), (-1/2), (-2522340979/5000000000), (19276893927/10000000000), (-20000000000000000000000/134938257469324856008441), 2⟩],
   [⟨7, (379/840), (19/42), 0, (73373949/10000000000), (19276893927/10000000000), (15625000000000000000/140560684892156854521), 2⟩],
   (53652059192718968751/155254032756072500000)⟩

theorem checked1 : input1.check 15 strip379Cell1 strip379Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip379Box0.domain 15)
  | 0 => some ⟨strip379Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip379Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip379Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip379
