module

public import Step15.CountPlacement.Strip369

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip369

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨6, (123/280), (739/1680), 0, 0, (9612212937/5000000000), (-5234375000000000000000/16821372637398361459973), 2⟩, ⟨6, (739/1680), (37/84), 0, 0, (19227204013/10000000000), (-42500000000000000000000/134590428088308016152321), 2⟩],
   [⟨6, (123/280), (37/84), (1/2), (101437163/200000000), (19227204013/10000000000), (-2500000000000000000000/44863476029436005384107), 2⟩],
   (-453778503672224935612382035690668977/3274523724636446717500000000000000000)⟩

theorem checked0 : input0.check 15 strip369Cell0 strip369Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [(3/2)],
   [⟨7, (123/280), (37/84), (-1/2), (-1241198711/2500000000), (19227204013/10000000000), (-2500000000000000000000/44863476029436005384107), 2⟩],
   [⟨7, (123/280), (37/84), 0, (232779619/10000000000), (19227204013/10000000000), (85937500000000000000/420595087860792658359), 2⟩],
   (30330685908341973/87766034456750000)⟩

theorem checked1 : input1.check 15 strip369Cell1 strip369Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip369Box0.domain 15)
  | 0 => some ⟨strip369Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip369Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip369Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip369
