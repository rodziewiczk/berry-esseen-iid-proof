module

public import Step16.CountPlacement.Strip236

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip236

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input17 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (59/210), (449692364619631/1600000000000000), 0, (421468249/10000000000), (3596124861/2000000000), (-49692364619631/179806243040000), 2⟩],
   [⟨4, (59/210), (449692364619631/1600000000000000), (1/8), (166473177/1000000000), (3596124861/2000000000), (-37192364619631/179806243040000), 2⟩],
   (-115380358489852986384780034196599878322000000/158020392059839310703015926577182893661312453)⟩

theorem checked17 : input17.check 16 strip236Cell17 strip236Box3.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (59/210), (79/280), (1/8), (295620051/2000000000), (90008503/50000000), (-6812500000/31502976043), 2⟩],
   [⟨4, (59/210), (79/280), (3/16), (2104962013/10000000000), (90008503/50000000), (-5718750000/31502976043), 2⟩],
   (-671320767483565848434917916008834340269/1109820155641147798192000000000000000000)⟩

theorem checked18 : input18.check 16 strip236Cell18 strip236Box3.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(23/32),
   [(5/4)],
   [⟨5, (59/210), (473/1680), (-13/16), (-7645134103/10000000000), (17990155409/10000000000), (-4164062500/23612078973), 2⟩],
   [⟨5, (59/210), (473/1680), (-3/4), (-871429563/1250000000), (17990155409/10000000000), (-3343750000/23612078973), 2⟩],
   (-216226913184158203125/445100103692077542092)⟩

theorem checked19 : input19.check 16 strip236Cell19 strip236Box3.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (473/1680), (79/280), (-13/16), (-3826430843/5000000000), (90008503/50000000), (-5718750000/31502976043), 2⟩],
   [⟨5, (473/1680), (79/280), (-3/4), (-6981149931/10000000000), (90008503/50000000), (-4625000000/31502976043), 2⟩],
   (-2237030368071275000000/4445003191135672708873)⟩

theorem checked20 : input20.check 16 strip236Cell20 strip236Box3.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨5, (59/210), (79/280), (-3/4), (-3541300187/5000000000), (90008503/50000000), (-4625000000/31502976043), 2⟩],
   [⟨5, (59/210), (79/280), (-1/2), (-2182738507/5000000000), (90008503/50000000), (-250000000/31502976043), 2⟩],
   (59842500000/5720396122379)⟩

theorem checked21 : input21.check 16 strip236Cell21 strip236Box3.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(47/64),
   [(7/4)],
   [⟨5, (59/210), (79/280), (-1/2), (-2182738507/5000000000), (90008503/50000000), (-250000000/31502976043), 2⟩],
   [⟨5, (59/210), (79/280), 0, (15981691/156250000), (90008503/50000000), (680000000000000000000/2520238084000630059521), 3⟩],
   (7932784338791853849/22881584489516000000)⟩

theorem checked22 : input22.check 16 strip236Cell22 strip236Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip236Box3.domain 16)
  | 17 => some ⟨strip236Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip236Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip236Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip236Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip236Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip236Cell22, input22.certify checked22⟩
  | _ => none

theorem covers3 : strip236Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip236
