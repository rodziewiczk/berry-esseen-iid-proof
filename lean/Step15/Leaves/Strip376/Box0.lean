module

public import Step15.CountPlacement.Strip376

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip376

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨6, (47/105), (251/560), 0, 0, (19260772563/10000000000), (-50625000000000000000000/134825407929078847923859), 2⟩, ⟨6, (251/560), (377/840), 0, 0, (1926315921/1000000000), (-640625000000000000000/1685526430520749955971), 2⟩],
   [⟨6, (47/105), (377/840), (1/2), (647676931/1250000000), (1926315921/1000000000), (-203125000000000000000/1685526430520749955971), 2⟩],
   (-15632216736543307157890959404379/46919286747515090810000000000000)⟩

theorem checked0 : input0.check 15 strip376Cell0 strip376Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (47/105), (377/840), (-1/2), (-5026821107/10000000000), (1926315921/1000000000), (-203125000000000000000/1685526430520749955971), 2⟩],
   [⟨7, (47/105), (377/840), 0, (114625007/10000000000), (1926315921/1000000000), (195312500000000000000/1404605359050059333181), 2⟩],
   (111745559293237569/322738062677000000)⟩

theorem checked1 : input1.check 15 strip376Cell1 strip376Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip376Box0.domain 15)
  | 0 => some ⟨strip376Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip376Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip376Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip376
