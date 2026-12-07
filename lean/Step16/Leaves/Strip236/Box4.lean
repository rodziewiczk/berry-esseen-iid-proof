module

public import Step16.CountPlacement.Strip236

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip236

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input23 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨5, (59/210), (79/280), (-1/2), (-2182738507/5000000000), (90008503/50000000), (-250000000/31502976043), 2⟩],
   [⟨5, (59/210), (79/280), (-1/4), (-1645362317/10000000000), (90008503/50000000), (330000000000000000000/2520238084000630059521), 2⟩],
   (3201573750000/5720396122379)⟩

theorem checked23 : input23.check 16 strip236Cell23 strip236Box4.domain := by decide +kernel

def input24 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (59/210), (79/280), (-1/4), (-1645362317/10000000000), (90008503/50000000), (330000000000000000000/2520238084000630059521), 2⟩],
   [⟨5, (59/210), (79/280), 0, (15981691/156250000), (90008503/50000000), (680000000000000000000/2520238084000630059521), 3⟩],
   (6343305000000/5720396122379)⟩

theorem checked24 : input24.check 16 strip236Cell24 strip236Box4.domain := by decide +kernel

def input25 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (59/210), (79/280), 0, (15981691/156250000), (90008503/50000000), (680000000000000000000/2520238084000630059521), 3⟩],
   [⟨5, (59/210), (79/280), (1/2), (6012693511/10000000000), (90008503/50000000), (1380000000000000000000/2520238084000630059521), 4⟩],
   (21790975305750468741/14300990305947500000)⟩

theorem checked25 : input25.check 16 strip236Cell25 strip236Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip236Box4.domain 16)
  | 23 => some ⟨strip236Cell23, input23.certify checked23⟩
  | 24 => some ⟨strip236Cell24, input24.certify checked24⟩
  | 25 => some ⟨strip236Cell25, input25.certify checked25⟩
  | _ => none

theorem covers4 : strip236Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step16.Leaves.Strip236
