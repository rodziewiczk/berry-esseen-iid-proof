module

public import Step16.CountPlacement.Strip236

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip236

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (59/210), (1124266268643103/4000000000000000), 0, (209989707/5000000000), (561899891/312500000), (-41422089547701/149839970900000), 2⟩],
   [⟨4, (59/210), (1124266268643103/4000000000000000), (1/8), (207901013/1250000000), (561899891/312500000), (-93016268643103/449519912700000), 2⟩],
   (-721115246445969118628108345134552031218000000/988783854824723135308549110163592068331723053)⟩

theorem checked10 : input10.check 16 strip236Cell10 strip236Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (59/210), (473/1680), (1/8), (1580371179/10000000000), (17990155409/10000000000), (-4984375000/23612078973), 2⟩],
   [⟨4, (59/210), (473/1680), (3/16), (552067899/2500000000), (17990155409/10000000000), (-4164062500/23612078973), 2⟩],
   (-12587055033221682831101884731713555310183/20795071579941163407730000000000000000000)⟩

theorem checked11 : input11.check 16 strip236Cell11 strip236Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (473/1680), (79/280), (1/8), (789865159/5000000000), (90008503/50000000), (-6812500000/31502976043), 2⟩],
   [⟨4, (473/1680), (79/280), (3/16), (220751567/1000000000), (90008503/50000000), (-5718750000/31502976043), 2⟩],
   (-4331230083456563756594006809802272714589/6953243618946211145793437500000000000000)⟩

theorem checked12 : input12.check 16 strip236Cell12 strip236Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(23/32),
   [(5/4)],
   [⟨5, (59/210), (473/1680), (-13/16), (-7645134103/10000000000), (17990155409/10000000000), (-4164062500/23612078973), 2⟩],
   [⟨5, (59/210), (473/1680), (-3/4), (-871429563/1250000000), (17990155409/10000000000), (-3343750000/23612078973), 2⟩],
   (-1009058928192738281250/2079507157994116340773)⟩

theorem checked13 : input13.check 16 strip236Cell13 strip236Box2.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (473/1680), (79/280), (-13/16), (-3826430843/5000000000), (90008503/50000000), (-5718750000/31502976043), 2⟩],
   [⟨5, (473/1680), (79/280), (-3/4), (-6981149931/10000000000), (90008503/50000000), (-4625000000/31502976043), 2⟩],
   (-11185151840356375000000/22250379580627875666539)⟩

theorem checked14 : input14.check 16 strip236Cell14 strip236Box2.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨5, (59/210), (79/280), (-3/4), (-3541300187/5000000000), (90008503/50000000), (-4625000000/31502976043), 2⟩],
   [⟨5, (59/210), (79/280), (-1/2), (-2182738507/5000000000), (90008503/50000000), (-250000000/31502976043), 2⟩],
   (59842500000/5720396122379)⟩

theorem checked15 : input15.check 16 strip236Cell15 strip236Box2.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(47/64),
   [(7/4)],
   [⟨5, (59/210), (79/280), (-1/2), (-2182738507/5000000000), (90008503/50000000), (-250000000/31502976043), 2⟩],
   [⟨5, (59/210), (79/280), 0, (15981691/156250000), (90008503/50000000), (680000000000000000000/2520238084000630059521), 3⟩],
   (19839502185225244137/57203961223790000000)⟩

theorem checked16 : input16.check 16 strip236Cell16 strip236Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip236Box2.domain 16)
  | 10 => some ⟨strip236Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip236Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip236Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip236Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip236Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip236Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip236Cell16, input16.certify checked16⟩
  | _ => none

theorem covers2 : strip236Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip236
