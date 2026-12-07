module

public import Eighteen.CountPlacement.Strip398

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip398

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨8, (199/420), (797/1680), 0, 0, (21185390977/10000000000), (-1887500000000000000000/7414886840996676608091), 2⟩, ⟨8, (797/1680), (19/40), 0, 0, (10593335169/5000000000), (-687500000000000000000/2648333791761267280059), 2⟩],
   [⟨8, (199/420), (19/40), (1/2), (5042352653/10000000000), (10593335169/5000000000), (-62500000000000000000/2648333791761267280059), 2⟩],
   (-7968704940456291208766172476010189/176795599227172138281250000000000000)⟩

theorem checked0 : input0.check 18 strip398Cell0 strip398Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨9, (199/420), (19/40), (-1/2), (-620022649/1250000000), (10593335169/5000000000), (-62500000000000000000/2648333791761267280059), 2⟩],
   [⟨9, (199/420), (19/40), 0, (207671033/10000000000), (10593335169/5000000000), (56250000000000000000/264833379229222158421), 3⟩],
   (2944337219835715053/6458621256899500000)⟩

theorem checked1 : input1.check 18 strip398Cell1 strip398Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip398Box0.domain 18)
  | 0 => some ⟨strip398Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip398Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip398Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip398
