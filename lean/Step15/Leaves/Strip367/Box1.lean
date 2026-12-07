module

public import Step15.CountPlacement.Strip367

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip367

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨7, (367/840), (46/105), (-1/2), (-2470804597/5000000000), (19215923103/10000000000), (-500000000000000000000/13451146170305375120449), 2⟩],
   [⟨7, (367/840), (46/105), 0, (34049507/1250000000), (19215923103/10000000000), (312500000000000000000/1401161059689576722271), 3⟩],
   (19696833162082576773/33633460694087890625)⟩

theorem checked2 : input2.check 15 strip367Cell2 strip367Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip367Box1.domain 15)
  | 2 => some ⟨strip367Cell2, input2.certify checked2⟩
  | _ => none

theorem covers1 : strip367Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip367
