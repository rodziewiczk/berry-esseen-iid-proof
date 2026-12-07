module

public import Seventeen.CountPlacement.Strip396

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip396

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨8, (33/70), (397/840), (-1/2), (-1017703353/2000000000), (20584593313/10000000000), (-22450000000000000000000/86455291909613125382037), 2⟩],
   [⟨8, (33/70), (793/1680), 0, 0, (4116646527/2000000000), (-640625000000000000000/54030985662559033163343), 2⟩, ⟨8, (793/1680), (397/840), 0, 0, (20584593313/10000000000), (-1450000000000000000000/86455291909613125382037), 2⟩],
   (-171559710154240443548289945004273446177/7630041315953579105330000000000000000000)⟩

theorem checked0 : input0.check 17 strip396Cell0 strip396Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨8, (33/70), (793/1680), 0, 0, (4116646527/2000000000), (-640625000000000000000/54030985662559033163343), 2⟩, ⟨8, (793/1680), (397/840), 0, 0, (20584593313/10000000000), (-1450000000000000000000/86455291909613125382037), 2⟩],
   [⟨8, (33/70), (397/840), (1/2), (4958436513/10000000000), (20584593313/10000000000), (24437500000000000000000/108069114908688921872367), 3⟩],
   (28724998523610729557/60950245020390000000)⟩

theorem checked1 : input1.check 17 strip396Cell1 strip396Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip396Box0.domain 17)
  | 0 => some ⟨strip396Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip396Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip396Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip396
