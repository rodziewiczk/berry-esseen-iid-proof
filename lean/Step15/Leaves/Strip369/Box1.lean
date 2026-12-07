module

public import Step15.CountPlacement.Strip369

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip369

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨7, (123/280), (37/84), (-1/2), (-1241198711/2500000000), (19227204013/10000000000), (-2500000000000000000000/44863476029436005384107), 2⟩],
   [⟨7, (123/280), (37/84), 0, (232779619/10000000000), (19227204013/10000000000), (85937500000000000000/420595087860792658359), 2⟩],
   (3948497166658189481/6845750687626500000)⟩

theorem checked2 : input2.check 15 strip369Cell2 strip369Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip369Box1.domain 15)
  | 2 => some ⟨strip369Cell2, input2.certify checked2⟩
  | _ => none

theorem covers1 : strip369Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip369
