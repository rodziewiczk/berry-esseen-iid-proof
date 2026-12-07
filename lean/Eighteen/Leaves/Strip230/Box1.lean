module

public import Eighteen.CountPlacement.Strip230

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip230

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (23/84), (11/40), (-1/2), (-58284849/125000000), (18943996411/10000000000), (-250000000000000000000/1052444244820433207117), 2⟩],
   [⟨5, (23/84), (11/40), (-3/8), (-852838423/2500000000), (18943996411/10000000000), (-1625000000000000000000/9471998203383898864053), 2⟩],
   (-22452259754568486705302014760728467/37057826880235311718750000000000000)⟩

theorem checked3 : input3.check 18 strip230Cell3 strip230Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(53/64),
   [(5/4)],
   [⟨5, (23/84), (11/40), (-3/8), (-852838423/2500000000), (18943996411/10000000000), (-1625000000000000000000/9471998203383898864053), 2⟩],
   [⟨5, (23/84), (11/40), (-5/16), (-694990539/2500000000), (18943996411/10000000000), (-437500000000000000000/3157332734461299621351), 2⟩],
   (-1204372167187500/2496527284563221)⟩

theorem checked4 : input4.check 18 strip230Cell4 strip230Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (23/84), (11/40), (-5/16), (-694990539/2500000000), (18943996411/10000000000), (-437500000000000000000/3157332734461299621351), 2⟩],
   [⟨5, (23/84), (11/40), (-1/4), (-2145677817/10000000000), (18943996411/10000000000), (-1000000000000000000000/9471998203383898864053), 2⟩],
   (-17038674773437500/47434018406701199)⟩

theorem checked5 : input5.check 18 strip230Cell5 strip230Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (23/84), (11/40), (-1/4), (-2145677817/10000000000), (18943996411/10000000000), (-1000000000000000000000/9471998203383898864053), 2⟩],
   [⟨5, (23/84), (11/40), 0, (203273987/5000000000), (18943996411/10000000000), (250000000000000000/9471998205507451779), 2⟩],
   (251338500/1564037743)⟩

theorem checked6 : input6.check 18 strip230Cell6 strip230Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (23/84), (11/40), 0, (203273987/5000000000), (18943996411/10000000000), (250000000000000000/9471998205507451779), 2⟩],
   [⟨5, (23/84), (11/40), (1/8), (1681715249/10000000000), (18943996411/10000000000), (875000000000000000/9471998205507451779), 2⟩],
   (259725096261154489959/782018871500000000000)⟩

theorem checked7 : input7.check 18 strip230Cell7 strip230Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip230Box1.domain 18)
  | 3 => some ⟨strip230Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip230Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip230Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip230Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip230Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip230Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip230
