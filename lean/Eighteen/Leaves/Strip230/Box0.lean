module

public import Eighteen.CountPlacement.Strip230

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip230

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (23/84), (11/40), 0, (121214927/2000000000), (18943996411/10000000000), (-4750000000000000000000/9471998203383898864053), 3⟩],
   [⟨4, (23/84), (11/40), (1/4), (61183661/200000000), (18943996411/10000000000), (-3500000000000000000000/9471998203383898864053), 3⟩],
   (-309126663362881428921449980080291/234195072351832812500000000000000)⟩

theorem checked0 : input0.check 18 strip230Cell0 strip230Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(17/16),
   [0],
   [⟨4, (23/84), (11/40), (1/4), (61183661/200000000), (18943996411/10000000000), (-3500000000000000000000/9471998203383898864053), 3⟩],
   [⟨4, (23/84), (11/40), (1/2), (5634696033/10000000000), (18943996411/10000000000), (-250000000000000000000/1052444244820433207117), 2⟩],
   (-2403989550000000/2847812079798287)⟩

theorem checked1 : input1.check 18 strip230Cell1 strip230Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (23/84), (11/40), (-1/2), (-58284849/125000000), (18943996411/10000000000), (-250000000000000000000/1052444244820433207117), 2⟩],
   [⟨5, (23/84), (11/40), 0, (203273987/5000000000), (18943996411/10000000000), (250000000000000000/9471998205507451779), 2⟩],
   (-2279759709872208681/3254642376912328000)⟩

theorem checked2 : input2.check 18 strip230Cell2 strip230Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip230Box0.domain 18)
  | 0 => some ⟨strip230Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip230Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip230Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip230Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip230
