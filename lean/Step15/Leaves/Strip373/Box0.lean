module

public import Step15.CountPlacement.Strip373

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip373

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨6, (373/840), (249/560), 0, 0, (4811466643/2500000000), (-46875000000000000000000/134721066000938185523069), 2⟩, ⟨6, (249/560), (187/420), 0, 0, (19248420733/10000000000), (-23750000000000000000000/67369472556724582546519), 2⟩],
   [⟨6, (373/840), (187/420), (1/2), (1026139131/2000000000), (19248420733/10000000000), (-6250000000000000000000/67369472556724582546519), 2⟩],
   (-478618475242902054132889184288643031113/1916905568494213973608400000000000000000)⟩

theorem checked0 : input0.check 15 strip373Cell0 strip373Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [(3/2)],
   [⟨7, (373/840), (187/420), (-1/2), (-312737487/625000000), (19248420733/10000000000), (-6250000000000000000000/67369472556724582546519), 2⟩],
   [⟨7, (373/840), (187/420), 0, (161436687/10000000000), (19248420733/10000000000), (78125000000000000000/467843559515954298481), 2⟩],
   (25022735548448049321/72123706339839250000)⟩

theorem checked1 : input1.check 15 strip373Cell1 strip373Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip373Box0.domain 15)
  | 0 => some ⟨strip373Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip373Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip373Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip373
