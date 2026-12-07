module

public import Eighteen.CountPlacement.Strip396

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip396

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨8, (33/70), (317/672), 0, 0, (10589630129/5000000000), (-8593750000000000000000/37063705449154922010207), 2⟩, ⟨8, (317/672), (793/1680), 0, 0, (330937057/156250000), (-4343750000000000000000/18532475189969832699867), 2⟩, ⟨8, (793/1680), (529/1120), 0, 0, (10590337743/5000000000), (-1097656250000000000000/4633272761862333551697), 2⟩, ⟨8, (529/1120), (397/840), 0, 0, (10590685887/5000000000), (-7100000000000000000000/29653920481165241803353), 2⟩],
   [⟨8, (33/70), (397/840), (1/2), (5015584051/10000000000), (10590685887/5000000000), (-100000000000000000000/29653920481165241803353), 2⟩],
   (139632500000/6095024502039)⟩

theorem checked0 : input0.check 18 strip396Cell0 strip396Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨9, (33/70), (397/840), (-1/2), (-493881973/1000000000), (10590685887/5000000000), (-100000000000000000000/29653920481165241803353), 2⟩],
   [⟨9, (33/70), (397/840), 0, (243650547/10000000000), (10590685887/5000000000), (215625000000000000000/926685015222247758169), 3⟩],
   (14173843377692005903/30475122510195000000)⟩

theorem checked1 : input1.check 18 strip396Cell1 strip396Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip396Box0.domain 18)
  | 0 => some ⟨strip396Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip396Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip396Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip396
